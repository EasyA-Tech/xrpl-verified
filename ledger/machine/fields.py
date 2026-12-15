"""Rebuild scalar and one-entry adapters for the release field checks."""
from pathlib import Path
import re,sys,subprocess
from immutable_table import read

src,dest=map(Path,sys.argv[1:])
dest.mkdir(parents=True,exist_ok=True)
prot=src/'include/xrpl/protocol'
entries=(prot/'detail/ledger_entries.macro').read_text()
kinds=[]
for name in ['ltLOAN_BROKER','ltLOAN','ltVAULT']:
    code,=re.findall(r'LEDGER_ENTRY\('+name+r', (0x[0-9a-f]+),',entries)
    kinds.append(f'constexpr U {name}={code};')
for name in ['STI_OBJECT','STI_LEDGERENTRY','STI_ARRAY','STI_TRANSACTION','STI_AMOUNT']:
    code,=re.findall(r'STYPE\('+name+r',\s*(\d+)\)',(prot/'SField.h').read_text())
    kinds.append(f'constexpr U {name}={code};')
for name in ['lsfLoanOverpayment','lsfLoanDefault']:
    mask,=re.findall(r'LSF_FLAG\('+name+r',\s*(0x\w+)\)',(prot/'LedgerFormats.h').read_text())
    kinds.append(f'constexpr U {name}={mask};')
limit,=re.findall(r"constexpr std::uint64_t kMaxMpTokenAmount = (0x[0-9A-Fa-f']+ull);",
                  (prot/'Protocol.h').read_text())
kinds.append(f'constexpr W kMaxMpTokenAmount={limit};')
amt=(prot/'STAmount.h').read_text()
cap,=re.findall(r"kMaxNativeN = ([0-9']+ull);",amt)
legal=amt[amt.index('[[nodiscard]] inline bool\nisLegalNet('):amt.index('/* Check recursively if an object')]
unit=(src/'src/libxrpl/protocol/STAmount.cpp').read_text()
start='static bool\nhasInvalidAmount(STBase const& field, int depth, beast::Journal j)\n{'
dispatch=unit[unit.index(start):unit.index('\nbool\nhasInvalidAmount(STBase const& field, beast::Journal j)')]
source=(src/'src/libxrpl/tx/invariants/InvariantCheck.cpp').read_text()
fixed=source[source.index('void\nNoModifiedUnmodifiableFields::visitEntry'):source.index('void\nValidAmounts::visitEntry')]
delta=fixed[fixed.index('auto const kFieldChanged ='):fixed.index('for (auto const& slePair')]
_,names=read(src)
fields='\n'.join(f'constexpr Field {n}{{{i}}};' for i,n in enumerate(names))
adapter=Path(__file__).with_name('fields.cpp.in').read_text()
for k,s in dict(constants='\n'.join(kinds),fields=fields,dispatch=dispatch,legal=legal,cap=cap,
                immutable=fixed,**{'lambda':delta}).items():
    if adapter.count('@'+k+'@')!=1:raise ValueError(k)
    adapter=adapter.replace('@'+k+'@',s)
(dest/'fields.cpp').write_text(adapter)
subprocess.run(['zig','c++','-target','riscv64-linux-musl','-mcpu=generic_rv64+m+a+f+d',
    '-std=c++23','-O2','-g0','-DNDEBUG','-fwrapv','-fomit-frame-pointer','-fno-exceptions','-fno-rtti',
    '-fno-builtin','-fno-stack-protector','-fno-asynchronous-unwind-tables','-mno-relax',
    '-fno-pic','-fno-jump-tables','-ffunction-sections','-c',dest/'fields.cpp','-o',dest/'fields.o'],check=True)
subprocess.run(['zig','ld.lld','-static','--build-id=none','--strip-debug','--gc-sections',
    '-z','separate-code','-e','field_delta','-u','fixed_entry','-u','amount_node','-u','amount_scalar',
    dest/'fields.o','-o',dest/'fields.elf'],check=True)
