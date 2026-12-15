"""Offline public encoding comparison for XRPLF/rippled 3.5.0."""
from collections import Counter
from hashlib import sha256
from pathlib import Path
import re
import subprocess
import sys


ADAPTER = r"""
#include <algorithm>
#include <array>
#include <compare>
#include <cstdint>
#include <cstring>
#include <iostream>
#include <optional>
#include <span>
#include <stdexcept>
#include <string>
#include <vector>

namespace xrpl {
struct Slice : std::span<std::uint8_t const> {
    using std::span<std::uint8_t const>::span;
    Slice operator+(std::size_t n) const {
        if (n > size()) throw std::out_of_range("slice");
        return {data() + n, size() - n};
    }
    Slice& operator+=(std::size_t n) { return *this = *this + n; }
};
int digit(char c) {
    if (c >= '0' && c <= '9') return c-'0';
    if (c >= 'A' && c <= 'F') return c-'A'+10;
    if (c >= 'a' && c <= 'f') return c-'a'+10;
    throw std::runtime_error("hex");
}

// Nonnegative, at most 33 big-endian octets. The only subtraction
// in the extracted function follows the strict upper-bound check.
struct UInt264 {
    std::array<std::uint8_t,33> data{};
    explicit UInt264(std::string const& s) {
        if (!s.starts_with("0x") || s.size() < 4 || s.size() > 68 || s.size()%2)
            throw std::runtime_error("width");
        for (std::size_t i = 2; i < s.size(); i += 2)
            data[33 - (s.size()-i)/2] = 16*digit(s[i]) + digit(s[i+1]);
    }
    auto operator<=>(UInt264 const&) const = default;
    UInt264 operator-(UInt264 const& b) const {
        UInt264 out(*this);
        int borrow = 0;
        for (int i = 32; i >= 0; --i) {
            int d = data[i] - b.data[i] - borrow;
            borrow = d < 0;
            out.data[i] = std::uint8_t(d + borrow*256);
        }
        if (borrow) throw std::runtime_error("underflow");
        return out;
    }
};
"""

DRIVER = r"""
std::string hex(Slice x) {
    if (x.empty()) return "-";
    std::string s;
    for (auto b : x) {
        s += "0123456789abcdef"[b >> 4];
        s += "0123456789abcdef"[b & 15];
    }
    return s;
}

std::string run(char group, Slice bytes) {
    switch (group) {
        case 'E': return ed25519Canonical(bytes) ? "1" : "0";
        case 'K': return isWeakEd25519Key(bytes) ? "1" : "0";
        case 'P': {
            auto part = sigPart(bytes);
            return part ? hex(*part) + "/" + hex(bytes) : "none";
        }
        case 'C': {
            auto result = ecdsaCanonicality(bytes);
            if (!result) return "0";
            return *result == ECDSACanonicality::Canonical ? "1" : "2";
        }
    }
    throw std::runtime_error("group");
}
} // namespace xrpl

int main() {
    std::string token;
    char group;
    while (std::cin >> group >> token) {
        if (token == "-") token.clear();
        if (token.size()%2) throw std::runtime_error("odd hex");
        std::vector<std::uint8_t> bytes;
        for (std::size_t j = 0; j < token.size(); j += 2)
            bytes.push_back(16*xrpl::digit(token[j]) + xrpl::digit(token[j+1]));
        std::cout << xrpl::run(group, {bytes.data(), bytes.size()}) << '\n';
    }
    return std::cin.eof() ? 0 : 2;
}
"""


def pinned(path, digest):
    data = path.read_bytes()
    if sha256(data).hexdigest() != digest:
        raise ValueError(f"Unrecognized file {path}")
    return data.decode("utf-8")


def extract(base):
    header = pinned(base / "include/xrpl/protocol/PublicKey.h",
                    "14b17061b8ee249bc7a9a8ab7a930fcc4a35011670c8d39c39e580102032ea0b")
    source = pinned(base / "src/libxrpl/protocol/PublicKey.cpp",
                    "547ae50757bb7699bfaaf10bda24d6f646d27bbe7ac763e1a8bb1bd85e6a06d5")
    hd = header.splitlines(keepends=True)
    cc = source.splitlines(keepends=True)
    table = "".join(hd[289:342])
    raw = bytes(int(h, 16) for h in re.findall(r"0x([0-9A-Fa-f]{2})\b", table))
    if len(raw) != 330:
        raise ValueError("Unexpected public table size")
    # Replace only the Boost-specific UInt264 alias at lines 116-121.
    slices = "".join(cc[50:98] + cc[112:115] + cc[121:173] + cc[211:241])
    return ADAPTER + hd[184] + table + slices + DRIVER, raw


def part(x):
    if len(x) < 3 or x[0] != 2 or not 1 <= x[1] <= min(33, len(x)-2):
        return None
    payload, rest = x[2:2+x[1]], x[2+x[1]:]
    n = int.from_bytes(payload, "big", signed=True)
    # A positive integer in the shortest signed-width representation.
    if n <= 0 or (n.bit_length()+8)//8 != len(payload):
        return None
    return payload, rest


def reference(group, x, table):
    if group == "K":
        y = int.from_bytes(x[1:], "little") % 2**255
        return int(len(x) == 33 and x[0] == 237 and (x in table or y >= 2**255-19))
    if group == "E":
        l = 2**252 + 27742317777372353535851937790883648493
        return int(len(x) == 64 and int.from_bytes(x[32:], "little") < l)
    if group == "P":
        found = part(x)
        return "/".join(v.hex() or "-" for v in found) if found else "none"
    if group != "C":
        raise ValueError(group)
    g = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
    if not 8 <= len(x) <= 72 or x[:2] != bytes([48, len(x)-2]):
        return 0
    a = part(x[2:])
    b = part(a[1]) if a else None
    if not b or b[1]:
        return 0
    r, s = int.from_bytes(a[0], "big"), int.from_bytes(b[0], "big")
    return 0 if max(r, s) >= g else (2 if s <= g//2 else 1)


def transcript(path, raw):
    text = pinned(path, "444f4535231bed6866f887de63ed6724c8d5a2b399cc5901ef2d28d14aa0052b")
    rows = [row.split(" ") for row in text.splitlines()]
    table = [raw[i:i+33] for i in range(0, 330, 33)]
    if [(g, x) for g, x, _ in rows[:10]] != [("K", key.hex()) for key in table]:
        raise ValueError("Public table differs between PublicKey.h and FlightKey.points")
    inputs, outputs = [], []
    for i, (group, token, expected) in enumerate(rows, 1):
        value = b"" if token == "-" else bytes.fromhex(token)
        if str(reference(group, value, table)) != expected:
            raise ValueError(f"Integer oracle differs from Lean on line {i}")
        inputs.append(f"{group} {token}\n")
        outputs.append(expected)
    if len(set(inputs)) != len(rows) or Counter(x[0] for x in inputs) != dict(K=64, E=37, P=523, C=182):
        raise ValueError("Incomplete encoding matrix")
    return "".join(inputs).encode("ascii"), outputs


def run(cpp, tmp, stem, level, cases):
    source, binary = tmp / (stem + ".cpp"), tmp / stem
    source.write_text(cpp)
    subprocess.run(["c++", "-std=c++23", level, source, "-o", binary], check=True)
    return subprocess.run([binary.resolve()], input=cases, stdout=subprocess.PIPE,
                          check=True).stdout


def lines(xs):
    return "".join(s + "\n" for s in xs).encode("ascii")


def main(base, tmp, fixture):
    cpp, raw = extract(base)
    cases, expected = transcript(fixture, raw)
    tmp.mkdir(exist_ok=True, parents=True)
    for level in ("-O0", "-O2"):
        if run(cpp, tmp, "encoding" + level, level, cases) != lines(expected):
            raise ValueError(f"Native {level} and Lean differ")
    old, new = "len > 33", "len > 32"
    if cpp.count(old) != 1:
        raise ValueError("Ambiguous control")
    control = run(cpp.replace(old, new), tmp, "encoding-control", "-O2", cases)
    actual = control.decode("ascii").splitlines()
    if lines(actual) != control or len(actual) != len(expected):
        raise ValueError("Malformed control results")
    changes = [f"{i} {a}" for i, (a, b) in enumerate(zip(actual, expected), 1) if a != b]
    digest = "eef5b0099b38778db66803362c2a774b0b547705777cff9912ceb1eb4ca6b606"
    if len(changes) != 14 or sha256(lines(changes)).hexdigest() != digest:
        raise ValueError("Unexpected width-control result")
    print("encoding native 806 cases, 330 table bytes, -O0 and -O2 and integer oracle "
          "exact matches, pinned width-control differences=14")


if __name__ == "__main__":
    main(*map(Path, sys.argv[1:]))
