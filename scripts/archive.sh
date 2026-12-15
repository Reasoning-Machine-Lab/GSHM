#!/usr/bin/env bash
# Builds release archives in dist/ for a GitHub release (picked up by Zenodo):
#   <name>-<ver>-src.tar.gz       git archive of HEAD (sources, lean-toolchain, lake-manifest.json)
#   <name>-<ver>-oleans.tar.zst   this project's compiled .lake/build + pins
#   SHA256SUMS
# Mathlib's oleans are not included: `lake exe cache get` restores them from the pinned rev.
set -euo pipefail
cd "$(dirname "$0")/.."
ver=${1:-dev}
name=gs_spectral_lean
mkdir -p dist
git rev-parse HEAD >/dev/null 2>&1 || { echo "no commit yet: commit before archiving"; exit 1; }
git archive --format=tar.gz --prefix="$name-$ver/" -o "dist/$name-$ver-src.tar.gz" HEAD
tar --zstd -cf "dist/$name-$ver-oleans.tar.zst" \
    lean-toolchain lake-manifest.json lakefile.toml docs/VERIFICATION.md .lake/build
(cd dist && shasum -a 256 "$name-$ver"-* > SHA256SUMS)
ls -lh dist
