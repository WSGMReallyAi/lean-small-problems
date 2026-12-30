#!/usr/bin/env bash
set -euo pipefail
HERE="$(cd "$(dirname "$0")" && pwd)"
ROOT="${1:-$(mktemp -d)}"
exec bash "$HERE/../openai-common/verify.sh" "$ROOT" "$HERE"
