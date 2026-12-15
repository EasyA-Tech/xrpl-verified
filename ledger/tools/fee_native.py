"""Isolate the fee-settings fragment of Ledger::setup. Run in a scratch directory."""
import hashlib
from pathlib import Path
import subprocess
import sys

src,tmp=map(Path,sys.argv[1:])
tmp.mkdir(parents=True,exist_ok=True)

def read(name,digest):
    data=(src/name).read_bytes()
    if hashlib.sha256(data).hexdigest()!=digest:
        raise ValueError(name)
    return data.decode()

text=read('src/libxrpl/ledger/Ledger.cpp','2726965275bcb0aa56804dccabf6432717eb5725dcd8b76fa34ec2d447e0af16')
fees=read('include/xrpl/protocol/Fees.h','d3af630fd78776569a02492ae2655859ccf41415cb2b8739c8c7569b6fdf617b')
start=text.index('        if (auto const sle = FeeSettingsEntryR(*this))',text.index('Ledger::setup()'))
body=text[start:text.index('    }\n    catch (SHAMapMissingNode',start)]
limits=fees[fees.index('inline constexpr std::uint32_t kDefaultGasLimit'):].splitlines()[:3]
if 'kDefaultGasPrice' not in limits[2]:
    raise ValueError('gas defaults')
prologue=r"""
#include <cstdint>
#include <optional>
#include <iostream>

using XRPAmount=std::int64_t;
struct STAmount {
    bool isNative;
    XRPAmount n;
    bool native() const {return isNative;}
    XRPAmount xrp() const {return n;}
};
enum Feature {featureSmartEscrow,featureXRPFees};
struct Rules {
    unsigned i;
    bool enabled(Feature x) const {return i & (x==featureSmartEscrow?2:1);}
};
struct Schedule {
    XRPAmount base=17,reserve=19,increment=23;
    std::uint32_t gasLimit=29,bytecodeSizeLimit=31,gasPrice=37;
};
template<int K> struct Field { Field operator~() const {return {};} };
constexpr Field<0> sfBaseFee;
constexpr Field<1> sfReserveBase;
constexpr Field<2> sfReserveIncrement;
constexpr Field<3> sfGasLimit;
constexpr Field<4> sfBytecodeSizeLimit;
constexpr Field<5> sfGasPrice;
constexpr Field<6> sfBaseFeeDrops;
constexpr Field<7> sfReserveBaseDrops;
constexpr Field<8> sfReserveIncrementDrops;
struct Decoded {
    unsigned k;
    std::optional<std::uint64_t> at(Field<0>) const {
        if (k & 1) return UINT64_MAX;
        return {};
    }
    template<int K> requires (K>=1 && K<6)
    std::optional<std::uint32_t> at(Field<K>) const {
        constexpr std::uint32_t n[]={0,0,UINT32_MAX,0,61,UINT32_MAX};
        if (k & (1u<<K)) return n[K];
        return {};
    }
    template<int K> requires (K>=6)
    std::optional<STAmount> at(Field<K>) const {
        constexpr int n[]={53,-59,0};
        unsigned v=k/64;
        for(int j=6;j<K;++j) v/=3;
        if (v%3) return STAmount{v%3==1,n[K-6]};
        return {};
    }
};
struct View {
    Rules rules_;
    Decoded row;
    Schedule fees_{};
    static const Decoded* FeeSettingsEntryR(View const& c){
        return c.row.k==1728?nullptr:&c.row;
    }
    bool run() {
        bool ret=true;
"""
epilogue=r"""
        return ret;
    }
};
int main() {
    for (unsigned i=0;i<6916;++i) {
        View v{{i},{i/4}};
        std::cout << i;
        if (v.run()) {
            auto const& s=v.fees_;
            std::cout << ' ' << s.base << ' ' << s.reserve << ' ' << s.increment
                      << ' ' << s.gasLimit << ' ' << s.bytecodeSizeLimit << ' ' << s.gasPrice;
        } else std::cout << " rejected";
        std::cout << '\n';
    }
}
"""
cpp=tmp/'fees.cpp'
cpp.write_text('#include <cstdint>\n'+'\n'.join(limits)+'\n'+prologue+body+epilogue)
subprocess.run(['c++','-std=c++23','-O2',str(cpp),'-o',str(tmp/'fees')],check=True)
subprocess.run([str((tmp/'fees').resolve())],check=True)

