"""Compile release channel timing functions and projections for RV64."""
import sys, subprocess
from pathlib import Path

src,dest=map(Path,sys.argv[1:])
dest.mkdir(parents=True,exist_ok=True)
ledger=src/'src/libxrpl/ledger'
tx=src/'src/libxrpl/tx/transactors/payment_channel'
def part(path,a,b):
    s=path.read_text()
    i=s.index(a)
    return s[i:s.index(b,i)]
after=part(ledger/'View.cpp','bool\nafter(NetClock','}  // namespace xrpl')
time=part(ledger/'helpers/PaymentChannelHelpers.cpp','uint32_t\nsaturatingAdd','}  // namespace xrpl')
fund=tx/'PaymentChannelFund.cpp'
claim=tx/'PaymentChannelClaim.cpp'
# Preserve the expressions and replace field and context access with scalar parameters.
def adapt(s):
    return (s.replace('ctx_.view()', 'view')
             .replace('(*slep)[sfSettleDelay]', 'delay')
             .replace('(*slep)[~sfCancelAfter]', 'cancel')
             .replace('(*slep)[~sfExpiration]', 'curExpiration'))
expired=adapt(part(fund,'if (isChannelExpired','        return closeChannel'))
if expired!=adapt(part(claim,'if (isChannelExpired','        return closeChannel')):
    raise ValueError('different expiry conditions')
limit=adapt(part(fund,'auto minExpiration =','        (*slep)[~sfExpiration] ='))
settle=adapt(part(claim,'auto const settleExpiration =','            ctx_.view().update(slep);'))
template="""#include <cstdint>
#include <algorithm>
#include <optional>
#include <limits>
#include <chrono>
using Instant=std::chrono::time_point<std::chrono::steady_clock,std::chrono::duration<uint32_t>>;
struct NetClock { using time_point=Instant; };
constexpr int fixCleanup3_2_0=1;
struct Rules { bool fixed; bool enabled(int) const {return fixed;} };
struct ApplyView {
   Rules cfg; Instant parentCloseTime;
   Rules rules() const {return cfg;}
   ApplyView const& header() const {return *this;}
};
static ApplyView observe(bool fixed,uint32_t now) {
   return {{fixed},Instant{Instant::duration{now}}};
}
static std::optional<uint32_t> field(bool present,uint32_t n) {
   if (present) return n;
   return std::nullopt;
}
using TER=int;
constexpr TER tecNO_PERMISSION=139, temBAD_EXPIRATION=-296;
namespace {
@after@
@time@
}
extern "C" bool channel_after(uint32_t now,uint32_t mark) {
    return after(observe(true,now).parentCloseTime,mark);
}
extern "C" uint32_t channel_add(bool fixed,uint32_t now,uint32_t delay) {
    return saturatingAdd({fixed},now,delay);
}
extern "C" bool channel_expired(bool fixed,uint32_t now,bool present,uint32_t mark) {
    return isChannelExpired(observe(fixed,now),field(present,mark));
}
extern "C" bool channel_end(bool fixed,uint32_t now,bool hasCancel,uint32_t cut,
                           bool hasExpiry,uint32_t expiry) {
    auto view=observe(fixed,now);
    auto cancel=field(hasCancel,cut);
    auto curExpiration=field(hasExpiry,expiry);
    @expired@
        return true;
    }
    return false;
}
extern "C" int channel_fund(bool fixed,uint32_t now,uint32_t delay,
                            bool exists,uint32_t prior,uint32_t proposed) {
    auto view=observe(fixed,now);
    auto curExpiration=field(exists,prior);
    auto newExpiration=field(true,proposed);
    @limit@
    return 0;
}
extern "C" uint32_t channel_schedule(bool fixed,uint32_t now,uint32_t delay,
                                      bool exists,uint32_t prior) {
    auto view=observe(fixed,now);
    auto curExpiration=field(exists,prior);
    @settle@
    }
    return *curExpiration;
}
"""
for name,value in [('after',after),('time',time),('expired',expired),('limit',limit),('settle',settle)]:
    template=template.replace('@'+name+'@',value)
(dest/'channel.cpp').write_text(template)
subprocess.run(['zig','c++','-target','riscv64-linux-musl','-mcpu=generic_rv64+m+a+f+d',
    '-std=c++23','-O2','-g0','-DNDEBUG','-fomit-frame-pointer','-fno-exceptions','-fno-rtti',
    '-fno-builtin','-fno-stack-protector','-fno-asynchronous-unwind-tables','-mno-relax',
    '-fno-pic','-ffunction-sections','-c',dest/'channel.cpp','-o',dest/'channel.o'],check=True)
subprocess.run(['zig','ld.lld','-static','--build-id=none','--strip-debug','--gc-sections',
    '-z','separate-code','-e','channel_after','-u','channel_add','-u','channel_expired',
    '-u','channel_end','-u','channel_fund','-u','channel_schedule',
    dest/'channel.o','-o',dest/'channel.elf'],check=True)

