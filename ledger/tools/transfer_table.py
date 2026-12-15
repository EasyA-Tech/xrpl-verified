"""Structural cross-checks for the MPToken transfer rule and key derivation."""
import re
import sys
from pathlib import Path


def read(f):
    return re.sub(r'/\*.*?\*/|//[^\n]*', '', f.read_text(), flags=re.S)


def require(ok, label):
    if not ok:
        raise ValueError(label)


def main(root, proofs):
    inc = root/'include/xrpl/protocol/detail'
    code = root/'src/libxrpl'
    tx = read(inc/'transactions.macro')
    tags = dict(re.findall(r'TRANSACTION\((tt\w+),\s*(\d+),', tx))
    override = [int(n) for n, clause in
                re.findall(r'TRANSACTION\(tt\w+,\s*(\d+),(.+?)(?=\bTRANSACTION\(|\Z)', tx, re.S)
                if 'Privilege::OverrideFreeze' in clause]
    require(override == [31], 'privilege')
    types = dict(re.findall(r'LEDGER_ENTRY\((lt\w+),\s*(0x\w+),', read(inc/'ledger_entries.macro')))
    require([int(types[k], 16) for k in ['ltMPTOKEN','ltACCOUNT_ROOT']] == [127,97], 'entry tags')
    body = read(code/'tx/invariants/MPTInvariant.cpp').split('ValidMPTTransfer::visitEntry(', 1)[1]
    require([int(tags[k]) for k in re.findall(r'\btt[A-Z_0-9]+',body)] ==
            [0,35,36,7,37,69,77,84,75], 'branches')
    require(re.findall(r'\benabled\((\w+)\)',body) ==
            ['fixCleanup3_4_0','featureMPTokensV2','fixCleanup3_2_0','fixCleanup3_5_0'], 'rules')
    require(re.findall(r'\blsf\w+',body) ==
            ['lsfMPTAuthorized','lsfMPTCanTransfer','lsfMPTCanTrade','lsfMPTRequireAuth'],'flags')
    require(re.findall(r'std::uint16_t (\w+) = 0;',body) == ['senders','receivers'],'count words')
    require('if (after)' in body and 'update(*after, false)' in body,'terminal visitor')
    idx = read(code/'protocol/Indexes.cpp')
    require(re.findall(r"\b(MPToken(?:Issuance)?) = '(.)'",idx) ==
            [('MPTokenIssuance',chr(126)),('MPToken',chr(116))], 'spaces')
    for part in ['indexHash(LedgerNameSpace::MPTokenIssuance, issuanceID)',
                 'mptoken(mptokenIssuance(issuanceID).key, holder)',
                 'indexHash(LedgerNameSpace::MPToken, issuanceKey, holder)']:
        require(part in idx,part)
    for name, required in {
        'MPTIndex':['octets 2 126 ++ octets 24','octets 2 116 ++ List.ofFn k ++ octets 20',
                    'source e.2.1 == some 127','target e.2.1 == 127','source e.2.1 == some 97'],
        'MPTHolders':['c.tx == '+str(k) for k in [0,35,36,7,37,69,77,84,75]],
        'MPTTransfer':['abbrev Count := BitVec 16','if c.tx == 31 then true']}.items():
        mod=(proofs/(name+'.lean')).read_text()
        for part in required:
            require(part in mod,part)
    print('MPToken transfer selectors, two 16-bit counters and nested index namespaces agree')


if __name__=='__main__':
    main(Path(sys.argv[1]),Path(sys.argv[2]))
