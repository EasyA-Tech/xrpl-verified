"""Extract three accounting checks and compile scalar projections for RV64."""
from pathlib import Path
import re,sys,subprocess

src,dest=map(Path,sys.argv[1:])
dest.mkdir(parents=True,exist_ok=True)
prot=src/'include/xrpl/protocol'
entries=(prot/'detail/ledger_entries.macro').read_text()
kinds=[]
for name in ['ltACCOUNT_ROOT','ltESCROW','ltPAYCHAN','ltSPONSORSHIP']:
    code,=re.findall(r'LEDGER_ENTRY\('+name+r', (0x[0-9a-f]+),',entries)
    kinds.append(f'constexpr unsigned {name}={code};')
cap,=re.findall(r"static_assert\(kInitialXrp.drops\(\) == ([0-9']+)\);",
                (prot/'SystemParameters.h').read_text())
invariants=(src/'src/libxrpl/tx/invariants/InvariantCheck.cpp').read_text()
bodies=invariants[invariants.index('void\nTransactionFeeCheck::visitEntry'):
                  invariants.index('void\nNoBadOffers::visitEntry')]
if (bodies.count('::visitEntry('),bodies.count('::finalize('))!=(3,3):
    raise ValueError('invariant body extraction')
adapter=Path(__file__).with_name('invariant.cpp.in').read_text()
(dest/'invariant.cpp').write_text(adapter.replace('@bodies@',bodies).replace('@cap@',cap)
                                 .replace('@types@','\n'.join(kinds)))
subprocess.run(['zig','c++','-target','riscv64-linux-musl','-mcpu=generic_rv64+m+a+f+d',
    '-std=c++23','-O2','-g0','-DNDEBUG','-fwrapv','-fomit-frame-pointer','-fno-exceptions','-fno-rtti',
    '-fno-builtin','-fno-stack-protector','-fno-asynchronous-unwind-tables','-mno-relax',
    '-fno-pic','-ffunction-sections','-c',dest/'invariant.cpp','-o',dest/'invariant.o'],check=True)
subprocess.run(['zig','ld.lld','-static','--build-id=none','--strip-debug','--gc-sections',
    '-z','separate-code','-e','inv_fee','-u','inv_net','-u','inv_balances','-u','inv_low','-u','inv_high',
    dest/'invariant.o','-o',dest/'invariant.elf'],check=True)
