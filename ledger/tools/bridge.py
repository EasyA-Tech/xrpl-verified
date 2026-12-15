"""Extract named definitions verbatim, bypassing unrelated XRPL dependencies.
The surrounding C++ types and error handler are a test harness, not xrpld."""
from pathlib import Path
import sys,re
src = Path(sys.argv[1])
out = Path(sys.argv[2])
ser = (src/'src/libxrpl/protocol/Serializer.cpp').read_text()
hdr = (src/'include/xrpl/protocol/Serializer.h').read_text()
quorum = (src/'src/xrpld/app/misc/detail/ValidatorList.cpp').read_text()
def definition(needle):
    start = ser.index('\n'+needle)+1
    return ser[start:ser.index('\n}',start)+2]+'\n'
def calc():
    start = quorum.index('return static_cast<std::size_t>(\n        std::max(std::ceil(effectiveUnlSize')
    return quorum[start:quorum.index(';',start)+1]
begin = hdr.index('    static constexpr int kMaxNumberOfBytesInHeader')
end = hdr.index('    explicit Serializer(',begin)
write = ['addRaw(void','addFieldID(','addEncoded(','encodeLengthLength(','decodeLengthLength(',
         'decodeVLLength(std::byte firstByte)','decodeVLLength(std::byte firstByte, std::byte secondByte)',
         'decodeVLLength(std::byte firstByte, std::byte secondByte, std::byte thirdByte)']
prefix = '''#include <algorithm>
#include <array>
#include <cassert>
#include <cmath>
#include <cstddef>
#include <cstdint>
#include <format>
#include <stdexcept>
#include <vector>
#include <iostream>
#define XRPL_ASSERT(p,...) assert(p)
template<class E, class S> [[noreturn]] void Throw(S s) { throw E(s); }
struct Serializer {
    std::vector<unsigned char> data_;
    int addRaw(void const*,int);
    int addFieldID(int,int);
    int addEncoded(int);
    static int encodeLengthLength(int);
    static int decodeLengthLength(std::byte);
    static int decodeVLLength(std::byte);
    static int decodeVLLength(std::byte,std::byte);
    static int decodeVLLength(std::byte,std::byte,std::byte);
'''
body = prefix+hdr[begin:end]+'''};
struct SerialIter {
    unsigned char const* p_;
    std::size_t remain_,used_=0;
    unsigned char get8();
    void getFieldID(int&,int&);
    int getVLDataLength();
};
'''
for name in write:
    body += definition('int\nSerializer::'+name)
for name in ('unsigned char\nSerialIter::get8(', 'void\nSerialIter::getFieldID(', 'int\nSerialIter::getVLDataLength('):
    body += definition(name)
body += '\nstd::size_t pinnedQuorum(std::size_t unlSize,std::size_t effectiveUnlSize) {\n'+calc()+'\n}\n'
# Compare all 12 signingPrefix selections with the bytes in Signing.lean.
proto=src/'include/xrpl/protocol'
tags=(proto/'HashPrefix.h').read_text()
roles=(proto/'Sign.h').read_text()
sign=(src/'src/libxrpl/protocol/Sign.cpp').read_text()
body+=tags[tags.index('namespace detail {'):tags.index('template <class Hasher>')]
body+=roles[roles.index('enum class SignatureRole'):roles.index('};',roles.index('enum class SignatureRole'))+2]
body+='''
struct Rules { bool active; bool enabled(int) const { return active; } };
constexpr int fixCleanup3_4_0=0;
#define UNREACHABLE(...) throw std::logic_error("unreachable")
'''
i=sign.index('HashPrefix\nsigningPrefix(')
body+=sign[i:sign.index('\n}',i)+2]+'\nbool signingCases() {\n'
lean=(Path(__file__).resolve().parents[1]/'proofs/Signing.lean').read_text()
table={(r,m):int.from_bytes(bytes(map(int,bs.split(','))),'big')
       for r,m,bs in re.findall(r'\| \.(\w+), (true|false) => \[([\d,]+)\]',lean)}
if len(table)!=6: raise ValueError('signature prefixes')
for r in ['transaction','counterparty','sponsor']:
    for m in ['false','true']:
        for active in ['false','true']:
            expected=table[r if active=='true' else 'transaction',m]
            body+=f'if(static_cast<uint32_t>(signingPrefix(SignatureRole::{r.title()},{m},Rules{{{active}}}))!={expected}u) return false;\n'
body+='return true;\n}\n'
test = Path(__file__).with_name('bridge_test.cpp').read_text()
(out/'codec.cpp').write_text(body+test)
