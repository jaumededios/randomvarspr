#!/usr/bin/env bash
set -euo pipefail

if [ "$(uname -s)" != "Linux" ]; then
  echo "this setup script is for Linux only" >&2
  exit 1
fi

for cmd in git go lake; do
  if ! command -v "$cmd" >/dev/null 2>&1; then
    echo "missing required command: $cmd" >&2
    exit 1
  fi
done

ROOT_DIR="$(pwd)"
TOOLS_DIR="${ROOT_DIR}/.proof-audit-tools"
SRC_DIR="${TOOLS_DIR}/src"
BIN_DIR="${TOOLS_DIR}/bin"
COMPARATOR_TAG="v4.32.0-rc1"
LEAN4EXPORT_TAG="v4.32.0-rc1"

mkdir -p "$SRC_DIR" "$BIN_DIR"

clone_or_update() {
  local repo_url="$1"
  local repo_dir="$2"
  local tag="$3"

  if [ ! -d "$repo_dir/.git" ]; then
    git clone "$repo_url" "$repo_dir"
  fi

  git -C "$repo_dir" fetch --tags origin
  git -C "$repo_dir" checkout "$tag"
}

clone_or_update https://github.com/leanprover/comparator.git \
  "$SRC_DIR/comparator" \
  "$COMPARATOR_TAG"

clone_or_update https://github.com/leanprover/lean4export.git \
  "$SRC_DIR/lean4export" \
  "$LEAN4EXPORT_TAG"

(cd "$SRC_DIR/comparator" && lake build)
(cd "$SRC_DIR/lean4export" && lake build)

cp "$SRC_DIR/comparator/.lake/build/bin/comparator" "$BIN_DIR/comparator"
cp "$SRC_DIR/lean4export/.lake/build/bin/lean4export" "$BIN_DIR/lean4export"

GOBIN="$BIN_DIR" go install github.com/zouuup/landrun/cmd/landrun@latest

echo "Installed comparator toolchain into $BIN_DIR"
echo "Add it to PATH with:"
echo "  export PATH=\"$BIN_DIR:\$PATH\""
echo "Then run:"
echo "  ./scripts/run_local_comparator.sh \"$BIN_DIR/comparator\""
