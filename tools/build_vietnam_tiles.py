#!/usr/bin/env python3
"""
Build compact 0.1° x 0.1° HMR1 binary road tiles (.hroad.gz) for HudMapWearOS.

Supports:
  1. Full Vietnam from Geofabrik PBF (requires `pip install osmium`):
       python tools/build_vietnam_tiles.py --download --out road_tiles
       python tools/build_vietnam_tiles.py --pbf vietnam-latest.osm.pbf --out road_tiles

  2. Overpass `out body geom` JSON (zero dependencies):
       python tools/build_vietnam_tiles.py --overpass roads.json --out road_tiles

Deploy tiles to Wear OS watch:
  tools\\platform-tools\\adb.exe push road_tiles\\. /sdcard/Android/data/com.hudmap.wear/files/road_tiles/
"""

import argparse
import collections
import datetime
import gzip
import hashlib
import json
import math
import os
import re
import struct
import sys
import tarfile
import unicodedata
import urllib.request

MAGIC = 0x484D5231  # "HMR1"
TILE_DEG = 0.1
FLAG_ROUNDABOUT = 1
GEOFABRIK_VN_URL = "https://download.geofabrik.de/asia/vietnam-latest.osm.pbf"
DEFAULT_BASE_URL = "https://github.com/thanhtn95/hudmap-road-tiles/releases/download/tiles-latest/"
TILE_FILE_RE = re.compile(r"^t_(-?\d+)_(-?\d+)\.hroad(?:\.gz)?$")

DRIVEABLE_HIGHWAYS = {
    "motorway", "motorway_link",
    "trunk", "trunk_link",
    "primary", "primary_link",
    "secondary", "secondary_link",
    "tertiary", "tertiary_link",
    "unclassified", "residential", "living_street", "service", "road",
}

PREFIX_RE = re.compile(r"^(pho|duong|ngo|ngach|dai lo|cau)\s+")
WS_RE = re.compile(r"\s+")


def norm_name(s: str) -> str:
    if not s:
        return ""
    s = unicodedata.normalize("NFD", s.lower().replace("đ", "d"))
    s = "".join(c for c in s if not unicodedata.combining(c))
    s = WS_RE.sub(" ", s.strip())
    return PREFIX_RE.sub("", s).strip()


def tile_idx(deg: float) -> int:
    return math.floor(deg / TILE_DEG)


def write_java_utf(buf: bytearray, s: str) -> None:
    b = s.encode("utf-8")
    if len(b) > 65535:
        b = b[:65535]
    buf.extend(struct.pack(">H", len(b)))
    buf.extend(b)


class TileAccumulator:
    def __init__(self):
        # tile_key -> list of (latA_e6, lonA_e6, latB_e6, lonB_e6, name_norm, flags)
        self.tiles = collections.defaultdict(list)
        self.edge_count = 0

    def add_way(self, coords, tags):
        hw = tags.get("highway", "")
        if hw not in DRIVEABLE_HIGHWAYS:
            return
        if len(coords) < 2:
            return
        name = norm_name(tags.get("name", ""))
        rb = tags.get("junction") in ("roundabout", "circular")
        default_ow = "yes" if (rb or hw.startswith("motorway")) else "no"
        ow = tags.get("oneway:motorcycle") or tags.get("oneway") or default_ow
        allow_fwd = ow != "-1"
        allow_rev = ow in ("no", "-1")
        flags = FLAG_ROUNDABOUT if rb else 0

        for i in range(len(coords) - 1):
            la1, lo1 = coords[i]
            la2, lo2 = coords[i + 1]
            a_lat, a_lon = int(round(la1 * 1e6)), int(round(lo1 * 1e6))
            b_lat, b_lon = int(round(la2 * 1e6)), int(round(lo2 * 1e6))
            if a_lat == b_lat and a_lon == b_lon:
                continue
            t1 = (tile_idx(la1), tile_idx(lo1))
            t2 = (tile_idx(la2), tile_idx(lo2))
            targets = (t1,) if t1 == t2 else (t1, t2)
            for tk in targets:
                if allow_fwd:
                    self.tiles[tk].append((a_lat, a_lon, b_lat, b_lon, name, flags))
                    self.edge_count += 1
                if allow_rev:
                    self.tiles[tk].append((b_lat, b_lon, a_lat, a_lon, name, flags))
                    self.edge_count += 1

    def write_all(self, out_dir: str, compress: bool = True) -> tuple[int, int]:
        os.makedirs(out_dir, exist_ok=True)
        total_bytes = 0
        for (lat_i, lon_i), raw_edges in self.tiles.items():
            name_to_idx = {}
            names = []
            node_to_idx = {}
            nodes = []
            edges = []

            for a_lat, a_lon, b_lat, b_lon, name, flags in raw_edges:
                if name:
                    n_idx = name_to_idx.get(name)
                    if n_idx is None:
                        if len(names) < 32767:
                            n_idx = len(names)
                            name_to_idx[name] = n_idx
                            names.append(name)
                        else:
                            n_idx = -1
                else:
                    n_idx = -1

                ka = (a_lat, a_lon)
                u = node_to_idx.get(ka)
                if u is None:
                    u = len(nodes)
                    node_to_idx[ka] = u
                    nodes.append(ka)

                kb = (b_lat, b_lon)
                v = node_to_idx.get(kb)
                if v is None:
                    v = len(nodes)
                    node_to_idx[kb] = v
                    nodes.append(kb)

                edges.append((u, v, n_idx, flags))

            buf = bytearray()
            buf.extend(struct.pack(">Ii", MAGIC, len(names)))
            for n in names:
                write_java_utf(buf, n)
            buf.extend(struct.pack(">i", len(nodes)))
            for lat_e6, lon_e6 in nodes:
                buf.extend(struct.pack(">ii", lat_e6, lon_e6))
            buf.extend(struct.pack(">i", len(edges)))
            for u, v, n_idx, flags in edges:
                buf.extend(struct.pack(">iihb", u, v, n_idx, flags))

            ext = ".hroad.gz" if compress else ".hroad"
            path = os.path.join(out_dir, f"t_{lat_i}_{lon_i}{ext}")
            if compress:
                # mtime=0 makes gzip output deterministic so unchanged tiles keep the same pack SHA-256.
                with open(path, "wb") as raw_f:
                    with gzip.GzipFile(filename="", mode="wb", fileobj=raw_f, compresslevel=6, mtime=0) as f:
                        f.write(buf)
            else:
                with open(path, "wb") as f:
                    f.write(buf)
            total_bytes += os.path.getsize(path)

        return len(self.tiles), total_bytes


def pack_tiles_for_release(
    tiles_dir: str,
    pack_dir: str,
    base_url: str,
    version: str | None = None,
) -> tuple[int, int, str]:
    """Group 0.1° tiles into deterministic 1°×1° uncompressed .tar packs + manifest.json."""
    os.makedirs(pack_dir, exist_ok=True)
    groups: dict[tuple[int, int], list[str]] = collections.defaultdict(list)
    for name in sorted(os.listdir(tiles_dir)):
        m = TILE_FILE_RE.match(name)
        if not m:
            continue
        lat_i, lon_i = int(m.group(1)), int(m.group(2))
        groups[(lat_i // 10, lon_i // 10)].append(name)

    if not base_url.endswith("/"):
        base_url = base_url + "/"
    ver = version or datetime.date.today().isoformat()

    packs_meta: dict[str, dict] = {}
    total_bytes = 0
    for (p_lat, p_lon) in sorted(groups.keys()):
        tile_names = sorted(groups[(p_lat, p_lon)])
        pack_name = f"p_{p_lat}_{p_lon}.tar"
        pack_path = os.path.join(pack_dir, pack_name)
        with tarfile.open(pack_path, "w", format=tarfile.USTAR_FORMAT) as tf:
            for tname in tile_names:
                tpath = os.path.join(tiles_dir, tname)
                ti = tf.gettarinfo(tpath, arcname=tname)
                ti.uid = 0
                ti.gid = 0
                ti.uname = ""
                ti.gname = ""
                ti.mtime = 0
                ti.mode = 0o644
                with open(tpath, "rb") as f:
                    tf.addfile(ti, f)
        h = hashlib.sha256()
        with open(pack_path, "rb") as f:
            for chunk in iter(lambda: f.read(1 << 20), b""):
                h.update(chunk)
        sz = os.path.getsize(pack_path)
        total_bytes += sz
        packs_meta[pack_name] = {
            "sha256": h.hexdigest(),
            "bytes": sz,
            "tiles": tile_names,
        }

    manifest = {
        "schema": 1,
        "version": ver,
        "baseUrl": base_url,
        "packs": packs_meta,
    }
    manifest_path = os.path.join(pack_dir, "manifest.json")
    with open(manifest_path, "w", encoding="utf-8") as f:
        json.dump(manifest, f, separators=(",", ":"), sort_keys=False)
        f.write("\n")

    return len(packs_meta), total_bytes, manifest_path


def ingest_overpass(json_path: str, acc: TileAccumulator) -> None:
    with open(json_path, "r", encoding="utf-8") as f:
        data = json.load(f)
    for el in data.get("elements", []):
        tags = el.get("tags")
        geom = el.get("geometry")
        if not tags or not geom or "highway" not in tags:
            continue
        coords = [(p["lat"], p["lon"]) for p in geom]
        acc.add_way(coords, tags)


def ingest_pbf(pbf_path: str, acc: TileAccumulator) -> None:
    try:
        import osmium
    except ImportError:
        print("ERROR: `pyosmium` is required for .osm.pbf input. Install via:", file=sys.stderr)
        print("  pip install osmium", file=sys.stderr)
        sys.exit(2)

    class Handler(osmium.SimpleHandler):
        def __init__(self):
            super().__init__()
            self.ways = 0

        def way(self, w):
            hw = w.tags.get("highway")
            if hw not in DRIVEABLE_HIGHWAYS:
                return
            coords = []
            for n in w.nodes:
                if n.location.valid():
                    coords.append((n.location.lat, n.location.lon))
            if len(coords) < 2:
                return
            tags = {
                "highway": hw,
                "name": w.tags.get("name", ""),
                "junction": w.tags.get("junction", ""),
                "oneway": w.tags.get("oneway", ""),
                "oneway:motorcycle": w.tags.get("oneway:motorcycle", ""),
            }
            acc.add_way(coords, tags)
            self.ways += 1
            if self.ways % 50000 == 0:
                print(f"  parsed {self.ways:,} ways -> {len(acc.tiles):,} tiles...", flush=True)

    h = Handler()
    h.apply_file(pbf_path, locations=True, idx="flex_mem")
    print(f"Parsed {h.ways:,} driveable ways.")


def main() -> None:
    ap = argparse.ArgumentParser(description="Build HMR1 offline road tiles for HudMapWearOS.")
    ap.add_argument("--pbf", help="Input OSM .pbf file (e.g. vietnam-latest.osm.pbf)")
    ap.add_argument("--download", action="store_true", help="Download Geofabrik vietnam-latest.osm.pbf")
    ap.add_argument("--overpass", help="Input Overpass `out body geom` roads.json file")
    ap.add_argument("--out", default="road_tiles", help="Output directory for .hroad.gz tiles")
    ap.add_argument("--no-gzip", action="store_true", help="Write uncompressed .hroad files")
    ap.add_argument("--pack-only", action="store_true", help="Skip PBF/Overpass parsing; pack existing tiles in --out")
    ap.add_argument("--pack-dir", help="Emit 1°×1° .tar packs + manifest.json into this directory")
    ap.add_argument("--base-url", default=DEFAULT_BASE_URL, help="Base HTTPS URL stored in manifest.json")
    ap.add_argument("--version", help="Version string for manifest.json (defaults to YYYY-MM-DD)")
    args = ap.parse_args()

    if not args.pack_only:
        pbf_path = args.pbf
        if args.download:
            pbf_path = pbf_path or "vietnam-latest.osm.pbf"
            if not os.path.exists(pbf_path):
                print(f"Downloading {GEOFABRIK_VN_URL} -> {pbf_path} ...")
                urllib.request.urlretrieve(GEOFABRIK_VN_URL, pbf_path)

        if not pbf_path and not args.overpass:
            ap.error("Specify --download, --pbf <file>, --overpass <roads.json>, or --pack-only")

        acc = TileAccumulator()
        if pbf_path:
            ingest_pbf(pbf_path, acc)
        if args.overpass:
            ingest_overpass(args.overpass, acc)

        n_tiles, total_bytes = acc.write_all(args.out, compress=not args.no_gzip)
        print(f"Wrote {n_tiles:,} tiles ({total_bytes / (1024 * 1024):.1f} MB) to {args.out}")

    if args.pack_dir:
        n_packs, pack_bytes, manifest_path = pack_tiles_for_release(
            tiles_dir=args.out,
            pack_dir=args.pack_dir,
            base_url=args.base_url,
            version=args.version,
        )
        print(
            f"Packed {n_packs:,} 1°×1° packs ({pack_bytes / (1024 * 1024):.1f} MB) "
            f"+ manifest -> {manifest_path}"
        )
    elif not args.pack_only:
        print("Push to watch:")
        print(f"  tools\\platform-tools\\adb.exe push {args.out}\\. /sdcard/Android/data/com.hudmap.wear/files/road_tiles/")


if __name__ == "__main__":
    main()
