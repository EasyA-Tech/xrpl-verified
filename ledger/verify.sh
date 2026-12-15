#!/bin/sh
# Use an installed Lean distribution. LEAN may be an absolute executable path.
set -eu
root=$(cd "$(dirname "$0")" && pwd)
if ! python3 -c 'import z3' 2>/dev/null; then
    for dir in /opt/homebrew/opt/z3/lib/python*/site-packages /usr/local/opt/z3/lib/python*/site-packages; do
        if [ -f "$dir/z3/__init__.py" ]; then
            export PYTHONPATH="$dir${PYTHONPATH:+:$PYTHONPATH}"
            break
        fi
    done
fi
exec python3 "$root/tools/check.py" "$@"
