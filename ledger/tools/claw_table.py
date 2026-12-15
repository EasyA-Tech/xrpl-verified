"""Compare selected release declarations with the Clawback models."""
import re
import sys
from pathlib import Path


def read(path):
    return re.sub(r'/\*.*?\*/|//[^\n]*', '', path.read_text(), flags=re.S)


def one(pattern, text):
    value, = re.findall(pattern, text, re.M)
    return value


def check(left, right, label):
    if left != right:
        raise ValueError(f'{label} differs, {left!r} versus {right!r}')


def scalar(body, name):
    return int(one(r'^def '+name+r' : (?:BitVec 32|Nat) := (\w+)$',body),0)


def main(release, lean):
    inc = release / 'include/xrpl'
    src = release / 'src/libxrpl'
    protocol = inc / 'protocol'
    header = read(inc / 'tx/invariants/InvariantCheck.h')
    impl = read(src / 'tx/invariants/InvariantCheck.cpp')
    claw = impl.split('ValidClawback::visitEntry',1)[1].split('static bool',1)[0]
    tx = read(src / 'tx/transactors/token/Clawback.cpp')
    main_lean = lean.read_text()
    request = lean.with_name('ClawRequest.lean').read_text()
    amount = lean.with_name('ClawAmount.lean').read_text().split('def mag ',1)[0]
    names = header.split('using InvariantChecks = std::tuple<')[1].split('>')[0]
    check(names.split(',')[14].strip(),'ValidClawback','finalizer 15')
    members = header.split('class ValidClawback',1)[1].split('public:',1)[0]
    check(re.findall(r'std::uint32_t (\w+)\s*=\s*0;',members),
          ['trustlinesChanged_','mptokensChanged_'],'counter declaration')
    check('count : BitVec 32 := 0' in main_lean,True,'counter width')
    macros = read(protocol / 'detail/transactions.macro') + read(protocol / 'detail/ledger_entries.macro')
    for sym,name in [('ttCLAWBACK','clawback'),('ltRIPPLE_STATE','line'),('ltMPTOKEN','mpt')]:
        value = one(r'^(?:TRANSACTION|LEDGER_ENTRY)\('+sym+r',\s*(\w+),',macros)
        check(int(value,0),scalar(main_lean,name),sym)
        check(sym in claw,True,sym+' selector')
    rules = re.findall(r'\.enabled\((\w+)\)',claw+tx)
    check(rules,re.findall(r'AmendmentTable\.(\w+)\.id',main_lean+request),'amendments')
    flags = read(protocol / 'LedgerFormats.h')
    for sym,name in [('lsfNoFreeze','noFreezeMask'),('lsfAllowTrustLineClawback','allowMask'),
                     ('lsfMPTCanClawback','mptMask')]:
        check(int(one(r'LSF_FLAG\('+sym+r',\s*(0x\w+)\)',flags),16),scalar(request,name),sym)
        check('isFlag('+sym+')' in tx,True,sym+' check')
    fields = read(protocol / 'detail/sfields.macro')
    check(re.findall(r'TYPED_SFIELD\((\w+),[^)]*SField::kSmdPseudoAccount',fields),
          ['sfAMMID','sfVaultID','sfLoanBrokerID'],'pseudo-account fields')
    mpt = one(r"kMaxMpTokenAmount\s*=\s*(0x[0-9A-Fa-f']+)ull;",read(protocol / 'Protocol.h'))
    check(int(mpt.replace("'",""),16),scalar(request,'maximum'),'MPT maximum')
    amt = read(protocol / 'STAmount.h')
    offsets = [int(one(f'{k}Offset = (-?[0-9]+);',amt)) for k in ('kMin','kMax')]
    check(offsets,list(map(int,one(r'(-?\d+) ≤ x.exponent ∧ x.exponent ≤ (-?\d+)',amount))),
          'decimal exponents')
    bounds = [int(one(p,amt).replace("'","")) for p in
              [r"kMinValue = ([0-9']+)ull",r"kMaxValue == ([0-9']+)ull"]]
    powers = one(r'10\^(\d+) ≤ x.mantissa.toNat ∧ x.mantissa.toNat < 10\^(\d+)',amount)
    check(bounds,[10**int(powers[0]),10**int(powers[1])-1],'decimal mantissas')
    codes = {}
    value = 0
    for code,explicit in re.findall(r'^\s*(te[mcsr]\w+)(?:\s*=\s*(-?\d+))?\s*,',read(protocol/'TER.h'),re.M):
        value = int(explicit) if explicit else value+1
        codes[code] = value
    tests = tx.split('Clawback::preclaim(',1)[0]
    observed = set(re.findall(r'return (te\w+);',tests+tx.split('Clawback::preclaim(',1)[1].split('applyHelper',1)[0]))
    check(len(observed),11,'result count')
    returns = {int(k) for k in re.findall(r'(?:then |else |=> |some \(?)(-?\d+)\b',request)}
    check({codes[k] for k in observed},returns,'return code set')
    print('Clawback checks agree on position 15, 2 counters, 3 types, 3 amendments, '
          '3 flag masks, amount bounds and 11 local results')


if __name__ == '__main__':
    main(Path(sys.argv[1]),Path(sys.argv[2]))
