"""Create and compile a release Payment decision harness. Source fragments are
copied without editing. Their context is modeled by payment.cpp.in."""
from pathlib import Path
import sys, re, subprocess

def build(src, out):
    tx='xrpl/tx/transactors/payment/Payment'
    pay=(src/'src/libxrpl/tx/transactors/payment/Payment.cpp').read_text()
    hdr=(src/('include/'+tx+'.h')).read_text()
    inc=src/'include/xrpl/protocol'
    tf=(inc/'TxFlags.h').read_text()
    lf=(inc/'LedgerFormats.h').read_text()
    tr=(src/'src/libxrpl/tx/Transactor.cpp').read_text()
    cred=(src/'src/libxrpl/ledger/helpers/CredentialHelpers.cpp').read_text()
    harness=Path(__file__).with_name('payment.cpp.in').read_text()
    def part(start, end):
        a=pay.index(start)
        return pay[a:pay.index(end,a)]
    values=''
    for data,names in [(tf,['tfPartialPayment','tfNoRippleDirect','tfLimitQuality','tfSponsorCreatedAccount']),
                       (lf,['lsfRequireDestTag','lsfPasswordSpent','lsfDisableMaster','lsfDepositAuth'])]:
        for n in names:
            v,=re.findall(r'(?:TF|LSF)_FLAG\('+n+r',\s*(0x\w+)\)',data)
            values+=f'constexpr unsigned {n} = {v};\n'
    masks=tf[tf.index('inline constexpr FlagValue tfFullyCanonicalSig'):tf.index('#pragma push_macro')]
    values+='using FlagValue=unsigned;\n'+masks+'''
constexpr unsigned tfPaymentMask = ~(tfUniversal | tfPartialPayment | tfNoRippleDirect |
                                      tfLimitQuality | tfSponsorCreatedAccount);'''
    for slot,code in {
        'flags':values,
        'limits':hdr[hdr.index('    static std::size_t const kMaxPathSize'):hdr.index('public:')],
        'flight':part('bool\nPayment::checkExtraFeatures','NotTEC\nPayment::checkGranularSemantics'),
        'claim':part('TER\nPayment::preclaim','TER\nPayment::doApply'),
        'deposit':cred[cred.index('TER\ncheckDepositPreauth('):cred.index('}  // namespace xrpl')],
        'single':tr[tr.index('NotTEC\nTransactor::checkSingleSign('):tr.index('NotTEC\nTransactor::checkMultiSign(')],
        'native':part('    XRPL_ASSERT(dstAmount.native()', '\n}\n\nvoid\nPayment::visitInvariantEntry')
    }.items():
        key='/*@'+slot+'*/'
        if harness.count(key)!=1: raise ValueError(key)
        harness=harness.replace(key,code)
    out.mkdir(exist_ok=True,parents=True)
    cpp=out/'payment.cpp'
    cpp.write_text(harness)
    subprocess.run(['zig','c++','-target','riscv64-linux-musl','-mcpu=generic_rv64+m+a+f+d',
        '-std=c++23','-O2','-mllvm','-inline-threshold=10000','-g0','-DNDEBUG','-fomit-frame-pointer','-fno-rtti',
        '-fwrapv','-fno-builtin','-fno-stack-protector','-fno-asynchronous-unwind-tables',
        '-mno-relax','-fno-pic','-ffunction-sections','-I',src/'include',
        '-c',cpp,'-o',out/'payment.o'],check=True)
    symbols=['flight','claim','features','flag_mask','native_code','native_src','native_dst',
             'native_password','native_auth','deposit','single']
    subprocess.run(['zig','ld.lld','-static','--build-id=none','--strip-debug','--gc-sections',
        '-z','separate-code','-e',symbols[0]]+['-u'+s for s in symbols[1:]]+
        [out/'payment.o','-o',out/'payment.elf'],check=True)
if __name__=='__main__':build(*map(Path,sys.argv[1:]))
