"""Extract the result-selection and metadata retry code from Transactor."""
import subprocess,sys
from pathlib import Path

def build(src,out):
    out.mkdir(exist_ok=True,parents=True)
    inc=src/'include/xrpl'
    app=(inc/'tx/applySteps.h').read_text()
    tr=(src/'src/libxrpl/tx/Transactor.cpp').read_text()
    def cut(text,start,stop):
        if text.count(start)!=1:raise ValueError(start)
        pos=text.index(start)
        return text[pos:text.index(stop,pos)]
    pieces={
        'apply':cut(tr,'    auto result = ctx_.preclaimResult;','\n}\n'),
        'reset':cut(tr,'std::pair<TER, XRPAmount>\nTransactor::resetToFeeClaim(', '\nFeePayer\n'),
        'flags':cut((inc/'ledger/ApplyView.h').read_text(),'enum ApplyFlags :','\n\nconstexpr ApplyFlags'),
        'cap':cut((inc/'protocol/Protocol.h').read_text(),'constexpr std::size_t kOversizeMetaDataCap =','\n'),
        'result':cut(app,'struct ApplyResult\n','\n/**\n * Class describing')
    }
    text=Path(__file__).with_name('operator_apply.cpp.in').read_text()
    for k,v in pieces.items():
        tag='/*@'+k+'*/'
        if text.count(tag)!=1: raise ValueError(k)
        text=text.replace(tag,v)
    cpp=out/'operator_apply.cpp'
    cpp.write_text(text)
    subprocess.run(['zig','c++','-target','riscv64-linux-musl','-mcpu=generic_rv64+m+a+f+d',
        '-std=c++23','-O2','-mllvm','-inline-threshold=10000','-g0','-DNDEBUG','-fomit-frame-pointer',
        '-fno-rtti','-fwrapv','-fno-builtin','-fno-stack-protector','-fno-asynchronous-unwind-tables',
        '-mno-relax','-fno-pic','-ffunction-sections','-I',src/'include',
        '-c',cpp,'-o',out/'operator_apply.o'],check=True)
    symbols=['final_code','applied','attempts','burn','kind','metadata']
    subprocess.run(['zig','ld.lld','-static','--build-id=none','--strip-debug','--gc-sections',
        '-z','separate-code','-e',symbols[0]]+['-u'+s for s in symbols[1:]]+
        [out/'operator_apply.o','-o',out/'operator_apply.elf'],check=True)

if __name__=='__main__':build(*map(Path,sys.argv[1:]))
