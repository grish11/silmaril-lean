#!/usr/bin/env python3
"""
Measure file-size distribution of an extracted SQLite source tree.
Usage: python3 -I scripts/hdd-bench/sqlite-source-sizes/measure-sqlite-src.py <src-dir>

Prints bucket counts and cumulative thresholds for the directory tree.
Excludes nothing by default; pass --exclude-fuzz to drop test/*.db files.
"""
import sys, os, argparse

def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("src_dir", help="Extracted SQLite source directory")
    ap.add_argument("--exclude-fuzz", action="store_true",
                    help="Exclude test/*.db binary fuzz database files")
    ap.add_argument("--buckets", default="0,512,4096,32768,131072,1048576",
                    help="Comma-separated bucket boundaries (default: %(default)s)")
    args = ap.parse_args()

    bounds = sorted(int(x) for x in args.buckets.split(","))
    bounds_ext = bounds + [float("inf")]

    files = []
    for root, dirs, fnames in os.walk(args.src_dir):
        dirs.sort()
        for fname in sorted(fnames):
            path = os.path.join(root, fname)
            if os.path.islink(path):
                continue
            if args.exclude_fuzz and fname.endswith(".db") and "/test/" in path:
                continue
            files.append(os.path.getsize(path))

    files.sort()
    N = len(files)
    total = sum(files)
    if N == 0:
        print("No files found.")
        return

    print(f"Files: {N:,}  Total bytes: {total:,}")
    print(f"min={files[0]:,}  p50={files[N//2]:,}  max={files[-1]:,}")
    print()
    print(f"{'Bucket':<20s}  {'Count':>7s}  {'%files':>7s}  {'Bytes':>14s}  {'%bytes':>7s}")
    print("-" * 65)
    for lo, hi in zip(bounds_ext, bounds_ext[1:]):
        label = (f"< {hi:,} B" if hi != float("inf") else f">= {bounds[-1]:,} B")
        subset = [s for s in files if lo <= s < hi]
        cnt = len(subset)
        bsum = sum(subset)
        pf = f"{100*cnt/N:.1f}%"
        pb = f"{100*bsum/total:.2f}%"
        print(f"{label:<20s}  {cnt:>7,}  {pf:>7s}  {bsum:>14,}  {pb:>7s}")
    print()
    # Cumulative strict thresholds
    print("Cumulative strict thresholds:")
    for threshold in bounds[1:]:
        c = [s for s in files if s < threshold]
        pf = f"{100*len(c)/N:.1f}%"
        pb = f"{100*sum(c)/total:.2f}%"
        print(f"  < {threshold:>7,} B : {len(c):>6,} files ({pf}), {sum(c):>12,} bytes ({pb})")

if __name__ == "__main__":
    main()
