"""Compile unchanged decision bodies with explicit field and ledger adapters."""
from pathlib import Path
import subprocess, sys

SYMBOLS = [
    'seq_value','seq_ticket','check_seq','check_prior',
    'consume_code','consume_seq','consume_count','consume_present','consume_erase',
    'consume_cleanup','consume_owner','consume_dir',
    'payer_id','tx_payer','payer_type','payer_key','payer_field',
    'fee_code','fee_balance','fee_present','fee_update'
]

def build(src, out):
    lib = src/'src/libxrpl'
    inc = src/'include/xrpl'
    tr = (lib/'tx/Transactor.cpp').read_text()
    tx = (lib/'protocol/STTx.cpp').read_text()
    hdr = (inc/'tx/Transactor.h').read_text()
    proposal = (lib/'ledger/helpers/ProposalHelpers.cpp').read_text()
    sponsor = (inc/'ledger/helpers/SponsorHelpers.h').read_text()
    flags = (inc/'protocol/TxFlags.h').read_text()
    def cut(text, start, stop):
        if text.count(start) != 1:
            raise ValueError(start)
        pos = text.index(start)
        return text[pos:text.index(stop,pos)]
    parts = {
        'definitions':cut(hdr,'enum class FeePayerType {','class Transactor :'),
        'flags':cut(flags,'inline constexpr FlagValue spfSponsorFee =','\n'),
        'fee_sponsor':cut(sponsor,'inline bool\nisFeeSponsored(', '\n\n'),
        'proxy':cut(tx,'SeqProxy\nSTTx::getSeqProxy()', 'void\nSTTx::sign('),
        'initiator':cut(tx,'AccountID\nSTTx::getInitiator()', '//-----'),
        'reserved':cut(proposal,'bool\ncanConsumeTicket(', '}  // namespace xrpl::proposal'),
        'apply':cut(tr,'TER\nTransactor::payFee()', '// check stuff before'),
        'payer':cut(tr,'FeePayer\nTransactor::getFeePayer(', '// The sole purpose')
    }
    text = Path(__file__).with_name('transactor.cpp.in').read_text()
    for slot, data in parts.items():
        marker='/*@'+slot+'*/'
        if text.count(marker) != 1:
            raise ValueError(marker)
        text=text.replace(marker,data)
    out.mkdir(parents=True,exist_ok=True)
    cpp = out/'transactor.cpp'
    cpp.write_text(text)
    subprocess.run(['zig','c++','-target','riscv64-linux-musl','-mcpu=generic_rv64+m+a+f+d',
        '-std=c++23','-O2','-mllvm','-inline-threshold=10000','-g0','-DNDEBUG',
        '-fomit-frame-pointer','-fno-rtti','-fwrapv','-fno-builtin','-fno-stack-protector',
        '-fno-asynchronous-unwind-tables','-mno-relax','-fno-pic','-ffunction-sections',
        '-I',src/'include','-c',cpp,'-o',out/'transactor.o'],check=True)
    subprocess.run(['zig','ld.lld','-static','--build-id=none','--strip-debug','--gc-sections',
        '-z','separate-code','-e',SYMBOLS[0]]+['-u'+s for s in SYMBOLS[1:]]+
        [out/'transactor.o','-o',out/'transactor.elf'],check=True)

if __name__=='__main__':
    build(*map(Path,sys.argv[1:]))
