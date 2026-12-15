"""Extract five ledger checks and compile scalar projections for RV64."""
from pathlib import Path
import re,sys,subprocess

src,dest=map(Path,sys.argv[1:])
dest.mkdir(parents=True,exist_ok=True)
prot=src/'include/xrpl/protocol'
entries=(prot/'detail/ledger_entries.macro').read_text()
kinds=[]
for name in ['ltACCOUNT_ROOT','ltESCROW','ltOFFER','ltRIPPLE_STATE','ltMPTOKEN_ISSUANCE','ltMPTOKEN']:
    code,=re.findall(r'LEDGER_ENTRY\('+name+r', (0x[0-9a-f]+),',entries)
    kinds.append(f'constexpr unsigned {name}={code};')
cap,=re.findall(r"static_assert\(kInitialXrp.drops\(\) == ([0-9']+)\);",
                (prot/'SystemParameters.h').read_text())
invariants=(src/'src/libxrpl/tx/invariants/InvariantCheck.cpp').read_text()
flags=(prot/'LedgerFormats.h').read_text()
for name in ['LowFreeze','HighFreeze','LowDeepFreeze','HighDeepFreeze','DisableMaster','DefaultRipple','DepositAuth']:
    code,=re.findall(r'LSF_FLAG\(lsf'+name+r',\s*(0x[0-9a-fA-F]+)\)',flags)
    kinds.append(f'constexpr U lsf{name}={code};')
limit,=re.findall(r"constexpr std::uint64_t kMaxMpTokenAmount = (0x[0-9A-Fa-f']+ull);",
                  (prot/'Protocol.h').read_text())
kinds.append(f'constexpr W kMaxMpTokenAmount={limit};')
raw=invariants
bodies=raw[raw.index('void\nNoBadOffers::visitEntry'):raw.index('void\nAccountRootsNotDeleted::visitEntry')]
bodies+=raw[raw.index('void\nNoXRPTrustLines::visitEntry'):raw.index('static std::optional<STAmount>\nclawbackTrustLineBalanceInHolderTerms')]
if (bodies.count('::visitEntry('),bodies.count('::finalize('))!=(5,5):
    raise ValueError('invariant body extraction')
adapter=Path(__file__).with_name('guards.cpp.in').read_text()
(dest/'guards.cpp').write_text(adapter.replace('@bodies@',bodies).replace('@cap@',cap)
                                 .replace('@constants@','\n'.join(kinds)))
subprocess.run(['zig','c++','-target','riscv64-linux-musl','-mcpu=generic_rv64+m+a+f+d',
    '-std=c++23','-O2','-g0','-DNDEBUG','-fwrapv','-fomit-frame-pointer','-fno-exceptions','-fno-rtti',
    '-fno-builtin','-fno-stack-protector','-fno-asynchronous-unwind-tables','-mno-relax',
    '-fno-pic','-fno-jump-tables','-ffunction-sections','-c',dest/'guards.cpp','-o',dest/'guards.o'],check=True)
subprocess.run(['zig','ld.lld','-static','--build-id=none','--strip-debug','--gc-sections',
    '-z','separate-code','-e','line_issue','-u','line_freeze','-u','offer_check','-u','escrow_check',
    '-u','create_check','-u','create_count',
    dest/'guards.o','-o',dest/'guards.elf'],check=True)
