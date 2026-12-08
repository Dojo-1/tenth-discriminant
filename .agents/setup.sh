#!/usr/bin/env bash
# Idempotent dev-environment setup mirroring the pinned CI toolchains
# (.github/workflows/lean.yml, proof-transport.yml). Run from the repo root.
# Does not run the full `lake build` (tens of minutes on small machines).
set -euo pipefail
REPO="$(cd "$(dirname "$0")/.." && pwd)"

# PARI/GP: independent class-number checks (ENVIRONMENT.md)
if ! command -v gp >/dev/null 2>&1; then
  sudo DEBIAN_FRONTEND=noninteractive apt-get update -qq
  sudo DEBIAN_FRONTEND=noninteractive apt-get install -y -qq pari-gp
fi

# Python: python-flint (Arb) pinned, plus exploration-only libraries
python3 -m pip install --user -q --no-input -r "$REPO/requirements.txt"

# Rust toolchain pinned by the proof-transport workflow
rustup toolchain install 1.85.1 --profile minimal

# elan pinned as in lean.yml; Lean version comes from lean/lean-toolchain
if [ ! -x "$HOME/.elan/bin/elan" ]; then
  curl --fail --location --retry 3 -sS \
    https://github.com/leanprover/elan/releases/download/v4.1.2/elan-x86_64-unknown-linux-gnu.tar.gz \
    -o /tmp/elan.tar.gz
  mkdir -p /tmp/elan-install
  tar -xzf /tmp/elan.tar.gz -C /tmp/elan-install
  /tmp/elan-install/elan-init -y --default-toolchain none
fi

# Make tools visible to non-interactive shells
sed -i '/case \$- in/,/esac/d' "$HOME/.bashrc" 2>/dev/null || true
line='export PATH="$HOME/.elan/bin:$HOME/.local/bin:$PATH"'
grep -qxF "$line" "$HOME/.bashrc" || echo "$line" >> "$HOME/.bashrc"
export PATH="$HOME/.elan/bin:$HOME/.local/bin:$PATH"

# Resolve the pinned Mathlib rev (lakefile.toml) and fetch prebuilt oleans
cd "$REPO/lean"
lake update
lake exe cache get
lean --version
