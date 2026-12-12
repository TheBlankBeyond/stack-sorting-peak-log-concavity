#!/usr/bin/env bash
set -euo pipefail

if [[ "$#" -ne 1 ]]; then
  printf 'Usage: bash install-overlay.sh /path/to/LogNarayana\n' >&2
  exit 1
fi
overlay_dir="$(cd "$(dirname "$0")" && pwd)"
upstream_dir="$1"
expected_commit=1fe271f9c93ae4f14dff388e46bc66218cdd1ece

actual_commit="$(git -C "$upstream_dir" rev-parse HEAD)"
if [[ "$actual_commit" != "$expected_commit" ]]; then
  printf 'Expected LogNarayana %s. Found %s.\n' "$expected_commit" "$actual_commit" >&2
  exit 1
fi
for file in lean-toolchain lake-manifest.json; do
  cmp "$overlay_dir/$file" "$upstream_dir/$file"
done
for file in AxiomII AxiomII.lean AxiomIIAudit.lean; do
  if [[ -e "$upstream_dir/$file" ]]; then
    printf 'Use a fresh checkout without an existing AxiomII overlay.\n' >&2
    exit 1
  fi
done
if ! git -C "$upstream_dir" diff --quiet HEAD -- lakefile.toml; then
  printf 'The Lake configuration differs from the pinned upstream version.\n' >&2
  exit 1
fi
cp -R "$overlay_dir/AxiomII" "$upstream_dir/AxiomII"
cp "$overlay_dir/AxiomII.lean" "$upstream_dir/AxiomII.lean"
cp "$overlay_dir/Audit.lean" "$upstream_dir/AxiomIIAudit.lean"
cat "$overlay_dir/lake-axiomii.toml" >> "$upstream_dir/lakefile.toml"
