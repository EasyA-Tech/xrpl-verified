"""Run the pinned applyTemplate body against the expanded XRPL catalog."""
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys


def lines(path, digest):
    source = path.read_bytes()
    if sha256(source).hexdigest() != digest:
        raise ValueError(f"Expected rippled 3.5.0 source at {path}")
    return source.decode().splitlines(keepends=True)


def harness(src):
    obj = lines(src / "src/libxrpl/protocol/STObject.cpp",
                "c876d64c611d3a5f1cecc743dec6323f02e365443d57d332788f247628416b2f")
    field = lines(src / "include/xrpl/protocol/SField.h",
                  "7c5847e88df4f890aed5880a4b02efdb9619f8ee55f916f765b416f253a6042f")
    # Extract the definitions without changing their text.
    return (STUBS + "".join(field[241:246] + field[275:280]) + OBJECT
            + "".join(obj[152:200]) + DRIVER)


STUBS = r"""
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <ranges>
#include <sstream>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

struct NoLog {
    template<class T> NoLog& operator<<(T const&) { return *this; }
};
#define JLOG(...) NoLog{}
using FieldErr = std::runtime_error;
template<class E> [[noreturn]] void Throw(std::string const& msg) { throw E(msg); }

using Code = std::uint32_t;
struct SField {
    Code fieldCodeMem;
    int fieldValue;
    std::string fieldName;
    explicit SField(Code c)
        : fieldCodeMem(c), fieldValue(c & 65535u), fieldName(std::to_string(c)) {}
    std::string const& getName() const { return fieldName; }
"""

OBJECT = r"""
};
enum SOEStyle { SoeRequired = 0, SoeOptional = 1, SoeDefault = 2 };
struct SOElement {
    SField field;
    SOEStyle policy;
    SField const& sField() const { return field; }
    SOEStyle style() const { return policy; }
};
using SOTemplate = std::vector<SOElement>;

namespace detail {
struct Absent {};
constexpr Absent gNonPresentObject{};
struct STVar {
    SField field;
    Code payload;
    bool defaulted;
    bool present;
    STVar(Code code, bool d) : field(code), payload(code), defaulted(d), present(true) {}
    STVar(Absent, SField const& f) : field(f), payload(0), defaulted(false), present(false) {}
    STVar const& get() const { return *this; }
    STVar const* operator->() const { return this; }
    SField const& getFName() const { return field; }
    bool isDefault() const { return defaulted; }
};
}
struct STObject {
    SOTemplate const* type_ = nullptr;
    std::vector<detail::STVar> v_;
    void applyTemplate(SOTemplate const&);
};
"""

DRIVER = r"""
void report(FieldErr const& ex) {
    std::string text(ex.what());
    auto end = text.find("' ", 7);
    if (!text.starts_with("Field '") || end == std::string::npos) throw;
    auto field = text.substr(7, end - 7);
    auto reason = text.substr(end + 2);
    if (reason == "is required but missing.") std::cout << "MISSING ";
    else if (reason == "may not be explicitly set to default.") std::cout << "DEFAULT ";
    else if (reason == "found in disallowed location.") std::cout << "DISALLOWED ";
    else throw;
    std::cout << field << '\n';
}

int main() {
    std::ios::sync_with_stdio(false);
    std::cin.tie(nullptr);
    std::size_t size, count;
    while (std::cin >> size >> count) {
        SOTemplate schema;
        for (std::size_t i = 0; i < size; ++i) {
            Code code;
            unsigned policy;
            if (!(std::cin >> code >> policy) || policy > 2) return 1;
            schema.push_back({SField(code), static_cast<SOEStyle>(policy)});
        }
        for (std::size_t j = 0; j < count; ++j) {
            STObject obj;
            std::size_t n;
            if (!(std::cin >> n)) return 2;
            for (std::size_t i = 0; i < n; ++i) {
                Code code;
                bool defaulted;
                if (!(std::cin >> code >> defaulted)) return 3;
                obj.v_.emplace_back(code, defaulted);
            }
            try {
                obj.applyTemplate(schema);
            } catch (FieldErr const& ex) {
                report(ex);
                continue;
            }
            if (obj.type_ != &schema || obj.v_.size() != size) return 4;
            std::cout << "OK";
            for (auto const& x : obj.v_) {
                if (x.present) std::cout << ' ' << x.payload;
                else std::cout << " -";
            }
            std::cout << '\n';
        }
    }
    return std::cin.eof() ? 0 : 5;
}
"""


def rows(schema):
    full = [(code, 0) for code, _ in reversed(schema)]
    yield full
    yield []
    yield [(code, 0) for code, policy in schema if policy == 0]
    yield full + [(65535 * 65536 + 256, 0)]
    yield full + [(65535 * 65536 + 257, 0)]
    for key, _ in schema:
        yield [(code, 0) for code, _ in full if code != key]
        yield [(code, int(code == key)) for code, _ in full]
        yield full + [(key, 0)]


def transcript(catalog):
    codes = {f["name"]: f["code"] for f in catalog["fields"]}
    styles = {"SoeRequired": 0, "SoeOptional": 1, "SoeDefault": 2}
    data = []
    cases = 0
    for group in ("transactions", "ledger_entries"):
        common = catalog[group + "_common"]
        for fmt in sorted(catalog[group], key=lambda t: t["id"]):
            schema = [(codes[f["name"]], styles[f["presence"]]) for f in fmt["fields"] + common]
            if len({code for code, _ in schema}) != len(schema):
                raise ValueError(f"Duplicate template code in {fmt['name']}")
            tests = list(rows(schema))
            cases += len(tests)
            data.append(f"{len(schema)} {len(tests)}")
            data.append(" ".join(f"{k} {v}" for k, v in schema))
            for row in tests:
                data.append(str(len(row)) + " " + " ".join(f"{k} {v}" for k, v in row))
    return "\n".join(data) + "\n", cases


def main(src, catalog, scratch):
    scratch.mkdir(parents=True, exist_ok=True)
    cpp = scratch / "template_native.cpp"
    exe = scratch / "template_native"
    cpp.write_text(harness(src))
    subprocess.run(["c++", "-std=c++23", "-O2", str(cpp), "-o", str(exe)], check=True)
    data, count = transcript(json.loads(catalog.read_text()))
    output = subprocess.check_output([str(exe.resolve())], input=data, text=True)
    if output.count("\n") != count:
        raise ValueError("Incomplete native template output")
    sys.stdout.write(output)


if __name__ == "__main__":
    if len(sys.argv) != 4:
        raise SystemExit("Usage: template_native.py RELEASE CATALOG_JSON SCRATCH")
    main(*map(Path, sys.argv[1:]))
