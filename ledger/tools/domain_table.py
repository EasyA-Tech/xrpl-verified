"""Compare selected constants and branch selectors of the three domain and book finalizers."""
import re
import sys
from pathlib import Path


def source(path):
    return re.sub(r'/\*.*?\*/|//[^\n]*', '', path.read_text(), flags=re.S)


def one(pattern, text):
    value, = re.findall(pattern, text, re.M)
    return value


def check(a, b, name):
    if a != b:
        raise ValueError(f'{name} differs, {a!r} versus {b!r}')


def constant(module, name):
    return int(one(r'^def '+name+r' : (?:Nat|BitVec 32) := (\w+)$', module), 0)


def main(release, lean):
    inc = release / 'include/xrpl'
    proto = inc / 'protocol'
    src = release / 'src/libxrpl'
    inv = src / 'tx/invariants'
    spec = source(inc / 'tx/invariants/InvariantCheck.h').split('using InvariantChecks = std::tuple<')[1]
    names = [v.strip() for v in spec.split('>')[0].split(',')]
    check(names[16:19], ['ValidPermissionedDomain', 'ValidPermissionedDEX', 'ValidBookDirectory'],
          'finalizer positions')
    domain = lean.read_text()
    dex, book, creds, index = [lean.with_name(n+'.lean').read_text() for n in
                               ['InvariantDEX', 'InvariantBook', 'DomainCredentials', 'BookIndex']]
    dc, xc, bc = [source(inv / (n+'Invariant.cpp')) for n in
                  ['PermissionedDomain', 'PermissionedDEX', 'Directory']]
    macros = source(proto / 'detail/transactions.macro') + source(proto / 'detail/ledger_entries.macro')
    for module, name, key, body in [
            (domain,'setType','ttPERMISSIONED_DOMAIN_SET',dc),
            (domain,'deleteType','ttPERMISSIONED_DOMAIN_DELETE',dc),
            (dex,'payment','ttPAYMENT',xc), (dex,'offerCreate','ttOFFER_CREATE',xc),
            (domain,'domainType','ltPERMISSIONED_DOMAIN',dc),
            (dex,'offerType','ltOFFER',xc), (dex,'dirType','ltDIR_NODE',bc)]:
        expected = one(r'^(?:TRANSACTION|LEDGER_ENTRY)\('+key+r',\s*(\w+),',macros)
        check(constant(module,name),int(expected,0),name)
        check(key in body,True,key)
    flag = one(r'LSF_FLAG\(lsfHybrid,\s*(0x\w+)\)',source(proto / 'LedgerFormats.h'))
    check(constant(dex,'hybridMask'),int(flag,16),'hybrid flag')
    check(xc.count('after->isFlag(lsfHybrid)'),2,'hybrid checks')
    limit = one(r'kMaxPermissionedDomainCredentialsArraySize\s*=\s*(\d+);',source(proto / 'Protocol.h'))
    check(constant(creds,'limit'),int(limit),'credentials limit')
    check('credentialsSize > kMaxPermissionedDomainCredentialsArraySize' in dc,True,'limit use')
    fixed = one(r'^def fixed [^\n]*AmendmentTable\.(\w+)\.id$',domain)
    for body, keys, name in [(dc,[fixed],'domain'),(xc,[fixed]+[
            one(r'^def '+k+r' [^\n]*AmendmentTable\.(\w+)\.id$',dex)
            for k in ('skipDomain','skipRegular')],'DEX'),
            (bc,[one(r'^def enforce [^\n]*AmendmentTable\.(\w+)\.id$',book)],'directory')]:
        check(re.findall(r'view\.rules\(\)\.enabled\((\w+)\)',body),keys,name)
    check(re.findall(r'isFeatureEnabled\((\w+)\)',xc),['fixCleanup3_4_0'],'absent after gate')
    check('malformed (r : Rules) (s : Acc) := if fixed r' in dex,True,'hybrid mode')
    found = re.findall(r'dir\.isFieldPresent\(sf(\w+)\)',bc.split('badExchangeRate(')[0])
    mapping = {'ExchangeRate':'rate.isSome','DomainID':'domain.isSome'}
    for side in ('Pays','Gets'):
        for kind in ('Currency','Issuer','MPT'):
            mapping['Taker'+side+kind] = side.lower()+kind
    marker = book.split('def marker ')[1].split('def badRate ')[0]
    check(re.findall(r'f\.([\w.]+)',marker),[mapping[k] for k in found],'marker fields')
    ix = source(src / 'protocol/Indexes.cpp')
    for key,num in [('PermissionedDomain',one(r'^def creationInput [^\n]*:=\s*\[0,(\d+)\]',domain)),
                    ('BookDir',one(r'^def input [^\n]*:=\s*0 :: (\d+) ::',index))]:
        check(int(num),ord(one(r"^\s*"+key+r"\s*=\s*'(.)',",ix)),key)
    groups = re.findall(r'return getIndexHash\(\s*LedgerNameSpace::BookDir,\s*([^;]+)\);',ix)
    cases = [re.sub(r'\s+', '', c).split(',') for c in groups]
    check(cases,[['in.currency','out.currency','in.account','out.account'],
                 ['kIssueToMPTTag','in.currency','out.getMptID()','in.account'],
                 ['kMPTToIssueTag','in.getMptID()','out.currency','out.account'],
                 ['kMPTToMPTTag','in.getMptID()','out.getMptID()']],'book hash arguments')
    tags = [int(one(c[0]+r'\s*=\s*(0x\w+);',ix),0) for c in cases[1:]]
    check(tags,list(map(int,re.findall(r'^  \| .* => (\d+) ::',index,re.M))),'MPT tags')
    check('load_big_u64(uBase.end() - 8)' in ix and 'store_big_u64(x.end() - 8, q)' in ix,
          True,'big endian quality')
    check('readWord 8 ((List.ofFn k).drop 24)' in index,True,'quality suffix')
    print('Domain and directory checks agree on positions 17–19, 7 types, 5 rule selectors, '
          '8 marker fields, hybrid mask, credential limit, 2 namespaces, 3 MPT tags and quality width')


if __name__ == '__main__':
    main(Path(sys.argv[1]),Path(sys.argv[2]))
