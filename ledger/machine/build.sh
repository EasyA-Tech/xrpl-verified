#!/bin/sh
set -eu
here=$(cd "$(dirname "$0")" && pwd)
src=$1
date_include=$2
dest=$3
mkdir -p "$dest"
zig c++ -target riscv64-linux-musl -mcpu=generic_rv64+m+a+f+d -c -g0 \
    -std=c++23 -O2 -DNDEBUG -fno-rtti -fno-builtin \
    -fno-stack-protector -fno-asynchronous-unwind-tables -mno-relax -fno-pic -fomit-frame-pointer \
    -I "$src/include" -I "$date_include" "$here/entry.cpp" -o "$dest/entry.o"
zig ld.lld -static --build-id=none --strip-debug -z separate-code -e effective \
    "$dest/entry.o" -o "$dest/entry.elf"
