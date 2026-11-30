#!/bin/bash
# SessionStart hook：准备 Lean 4 + Mathlib 环境
set -euo pipefail

# 只在 Claude Code 云端会话中运行
if [ "${CLAUDE_CODE_REMOTE:-}" != "true" ]; then
  exit 0
fi

cd "${CLAUDE_PROJECT_DIR:-.}"

# 1. 没装 elan 就安装（不预装默认工具链，lake 会按 lean-toolchain 自动拉取）
if [ ! -x "$HOME/.elan/bin/elan" ]; then
  tmp="$(mktemp -d)"
  curl -sSfL https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh -o "$tmp/elan-init.sh"
  sh "$tmp/elan-init.sh" -y --default-toolchain none
  rm -rf "$tmp"
fi

# 2. 把 elan 加进 PATH（本脚本内 + 整个会话）
export PATH="$HOME/.elan/bin:$PATH"
if [ -n "${CLAUDE_ENV_FILE:-}" ]; then
  echo 'export PATH="$HOME/.elan/bin:$PATH"' >> "$CLAUDE_ENV_FILE"
fi

# 3. 拉取 Mathlib 预编译缓存；依赖文件没变时跳过
hashes=.lake/.session-start.sha256
if ! sha256sum --check --status "$hashes" 2>/dev/null; then
  rm -f "$hashes"
  lake exe cache get
  sha256sum .claude/hooks/session-start.sh lean-toolchain lakefile.toml lake-manifest.json > "$hashes"
fi
