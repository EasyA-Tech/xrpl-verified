"""Rebuild vault helper and scalar-branch adapters from the archived release."""
from pathlib import Path
import re,sys,subprocess
src,dest=map(Path,sys.argv[1:])
dest.mkdir(parents=True,exist_ok=True)
p=src/'include/xrpl/protocol'
l=src/'src/libxrpl/ledger'
h=(p/'Protocol.h').read_text()
v=(src/'include/xrpl/ledger/View.h').read_text()
t=(l/'View.cpp').read_text()
a=(l/'helpers/VaultHelpers.cpp').read_text()
c=(src/'src/libxrpl/tx/invariants/VaultInvariant.cpp').read_text()
def block(txt,marker):
    start=txt.index(marker)
    pos=txt.index('{',start)
    level=1
    while level:
        pos+=1
        level+=(txt[pos]=='{')-(txt[pos]=='}')
    return txt[start:pos+1]
tx,=re.findall(r'TRANSACTION\(ttVAULT_DELETE, (\d+),',(p/'detail/transactions.macro').read_text())
constants=[f'constexpr H ttVAULT_DELETE={tx};']
constants.extend(block(h,'enum class '+k+' :')+';' for k in ('VaultKind','VaultPhase'))
constants.extend(next(row for row in h.splitlines() if row.startswith('constexpr std::uint32_t '+k+' ='))
                 for k in ('kMinInvestmentPeriod','kMaxInvestmentPeriod'))
expiry=block(v,'enum class ExpiryComparison')+';\n'+v[v.index('bool\nhasExpired('):].split(';',1)[0]+';'
adapter=Path(__file__).with_name('vault.cpp.in').read_text()
for k,s in dict(constants='\n'.join(constants),expiry=expiry,expired=block(t,'bool\nhasExpired('),
                gap=block(a,'[[nodiscard]] bool\nisValidClosedEndedGap('),
                phase=block(a,'[[nodiscard]] VaultPhase\ngetVaultPhase(\n'),
                correct=block(c,'ValidVault::deltaAssetsForParty(').split('{',1)[1][:-1],
                remove=block(c[c.index('ValidVault::finalize('):],'if (afterVault_.empty())\n    {').split('{',1)[1][:-1]).items():
    if adapter.count('@'+k+'@')!=1:raise ValueError(k)
    adapter=adapter.replace('@'+k+'@',s)
(dest/'vault.cpp').write_text(adapter)
subprocess.run(['zig','c++','-target','riscv64-linux-musl','-mcpu=generic_rv64+m+a+f+d',
    '-std=c++23','-O2','-g0','-DNDEBUG','-fwrapv','-fomit-frame-pointer','-fno-exceptions','-fno-rtti',
    '-fno-builtin','-fno-stack-protector','-fno-asynchronous-unwind-tables','-mno-relax',
    '-fno-pic','-fno-jump-tables','-ffunction-sections','-c',dest/'vault.cpp','-o',dest/'vault.o'],check=True)
subprocess.run(['zig','ld.lld','-static','--build-id=none','--strip-debug','--gc-sections',
    '-z','separate-code','-e','vault_gap','-u','vault_expired','-u','vault_phase','-u','vault_present','-u','vault_delta','-u','vault_remove',
    dest/'vault.o','-o',dest/'vault.elf'],check=True)
