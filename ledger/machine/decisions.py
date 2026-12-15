"""Build a second ELF from the three decision functions with inert log sinks."""
import sys, subprocess
from pathlib import Path
src, dest = map(Path,sys.argv[1:])
dest.mkdir(exist_ok=True,parents=True)
code=(src/'src/libxrpl/consensus/Consensus.cpp').read_text()
params=(src/'include/xrpl/consensus/ConsensusParms.h').read_text()
types=(src/'include/xrpl/consensus/ConsensusTypes.h').read_text()
# Elide map-valued avalanche configuration. It is not read by these functions.
head=params[params.index('struct ConsensusParms'):params.index('    enum class AvalancheState')]
st=types.index('enum class ConsensusState')
enum=types[st:types.index('};',st)+2]
body=code[code.index('bool\nshouldCloseLedger('):code.index('}  // namespace xrpl')]
# Use a dummy stream in the exceptional-time logging branch. Keep the branch.
body=body.replace('std::stringstream ss;', 'Sink ss;')
body=body.replace('std::unique_ptr<std::stringstream> const& clog','int clog')
body=body.replace('beast::Journal j','int')
wrappers="""
extern "C" unsigned decision(uint16_t prev,uint16_t total,uint16_t agree,uint16_t finished,
                             uint32_t prevMs,uint32_t elapsed,bool stalled,bool proposing) {
    using D=std::chrono::milliseconds;
    return static_cast<unsigned>(checkConsensus(prev,total,agree,finished,D{prevMs},D{elapsed},
                                 stalled,ConsensusParms{},proposing,0,0));
}
extern "C" bool reached(uint16_t agree,uint16_t total,bool self,bool max,bool stalled) {
    return checkConsensusReached(agree,total,self,ConsensusParms{}.minConsensusPct,max,stalled,0);
}
extern "C" bool should_close(bool any,uint16_t prev,uint16_t closed,uint16_t validated,
                             int prevMs,int since,int open,int idle) {
    using D=std::chrono::milliseconds;
    return shouldCloseLedger(any,prev,closed,validated,D{prevMs},D{since},D{open},D{idle},
                             ConsensusParms{},0,0);
}
"""
unit="""#include <chrono>
#include <cstdint>
#include <algorithm>
#include <cstddef>
struct Sink {
    template<class A> Sink& operator<<(A const&) { return *this; }
    int str() const { return 0; }
};
#define JLOG(...) Sink()
#define CLOG(...) Sink()
""" + head + '\n};\n' + enum + '\n' + body + wrappers
(dest/'decisions.cpp').write_text(unit)
subprocess.run(['zig','c++','-target','riscv64-linux-musl','-mcpu=generic_rv64+m+a+f+d',
    '-std=c++23','-O2','-g0','-DNDEBUG','-fomit-frame-pointer','-fno-exceptions','-fno-rtti',
    '-fno-builtin','-fno-stack-protector','-fno-asynchronous-unwind-tables','-mno-relax',
    '-fno-pic','-ffunction-sections','-c',dest/'decisions.cpp','-o',dest/'decisions.o'],check=True)
subprocess.run(['zig','ld.lld','-static','--build-id=none','--strip-debug','--gc-sections',
    '-z','separate-code','-e','decision','-u','reached','-u','should_close',
    dest/'decisions.o','-o',dest/'decisions.elf'],check=True)
