"""Cross-check creation privilege masks, flags, tags and amendments with XRPL 3.5.0."""
import re
import sys
from pathlib import Path


def read(path):
    return re.sub(r'/\*.*?\*/|//[^\n]*', '', path.read_text(), flags=re.S)


def require(ok, label):
    if not ok:
        raise ValueError(label)


def main(release, lean):
    inc = release / 'include/xrpl/protocol'
    settings = read(inc / 'TxSettings.h')
    tx = read(inc / 'detail/transactions.macro')
    checks = read(release / 'src/libxrpl/tx/invariants/InvariantCheck.cpp')
    creation = lean.read_text()
    pseudo = lean.with_name('InvariantPseudo.lean').read_text()
    enum, = re.findall(r'enum class Privilege[^{}]*\{([^{}]*)\}', settings)
    bits = {k: int(n, 16) for k, n in re.findall(r'(\w+)\s*=\s*(0x\w+)', enum)}
    require('Privilege privileges{Privilege::NoPriv};' in settings and bits['NoPriv'] == 0,
            'default privilege')
    require('.privileges & priv) != Privilege::NoPriv' in checks, 'privilege test')
    rows = re.findall(r'^TRANSACTION\(\s*\w+,\s*(\d+),\s*\w+,\s*\(\{([^}]*)\}\)', tx, re.M)
    require(len(rows) == len({tag for tag, _ in rows}) == 86, 'transaction count')
    privileges = {}
    for tag, text in rows:
        value = bits['NoPriv']
        if '.privileges' in text:
            fields, = re.findall(r'\.privileges\s*=\s*([^,]+)', text)
            for field in fields.split('|'):
                key, = re.findall(r'^Privilege::(\w+)$', field.strip())
                value |= bits[key]
        privileges[int(tag)] = value
    for name, priv in [('ordinary', 'CreateAcct'), ('pseudo', 'CreatePseudoAcct')]:
        src = [tag for tag, mask in privileges.items() if bits[priv] & mask]
        raw, = re.findall(r'def ' + name + r' : List Nat := \[([^\]]*)\]', creation)
        require(src == list(map(int, raw.split(','))), priv)
    flags = read(inc / 'LedgerFormats.h')
    flag_bits = {k: int(n, 16) for k, n in re.findall(r'LSF_FLAG\((\w+),\s*(0x\w+)\)', flags)}
    expected, = re.findall(r'const expected\s*=\s*\((lsf[^)]+)\)', checks)
    used = [k.strip() for k in expected.split('|')]
    mask, = re.findall(r'^def mask := (.*)$', creation, re.M)
    require([flag_bits[x] for x in used] == [int(n.strip(), 16) for n in mask.split('|||')],
            'creation flags')
    require('after->isFlag(' + expected + ')' in checks, 'pseudo-account flags')
    tags = read(inc / 'detail/ledger_entries.macro')
    types = {k: int(n, 16) for k, n in re.findall(r'^LEDGER_ENTRY\((\w+),\s*(0x\w+)', tags, re.M)}
    require('target e.1 == ' + str(types['ltACCOUNT_ROOT']) in creation, 'account root tag')
    require('target e.1 == ' + str(types['ltDIR_NODE']) in pseudo, 'owner directory tag')
    obj = checks.split('ObjectHasPseudoAccount::visitEntry', 1)[1]
    listed = [types[x] for x in re.findall(r'case (lt\w+):', obj)]
    deleted, = re.findall(r'fun k => \[([^\]]+)\].contains k', pseudo)
    require(listed == list(map(int, deleted.split(','))), 'deleted object tags')
    for body, module, names in [
        ('ValidNewAccountRoot', creation, ['mode']),
        ('ValidPseudoAccounts', pseudo, ['enforce', 'ownership']),
        ('ObjectHasPseudoAccount', pseudo, ['removal']),
    ]:
        method = checks.split(body+'::finalize(', 1)[1].split('\n}', 1)[0]
        modes = re.findall(r'view.rules\(\).enabled\((\w+)\)', method)
        entries = [module.split('def ' + name + ' ', 1)[1].split('\ndef ', 1)[0] for name in names]
        require(modes and modes == re.findall(r'AmendmentTable\.(\w+)\.id', ''.join(entries)), body)
    indexes = read(release / 'src/libxrpl/protocol/Indexes.cpp')
    for name, tag in [('lineInput','TrustLine'), ('issuanceInput','MPTokenIssuance'),
                      ('tokenInput','MPToken')]:
        space, = re.findall(r"^\s*" + tag + r"\s*=\s*'(.)',", indexes, re.M)
        code, = re.findall(r'^def ' + name + r' [^\n]+:=\s*\[0,(\d+)\]', pseudo, re.M)
        require(int(code) == ord(space), name)
    print('Creation and pseudo-account checks agree on privileges across 86 transaction types, '
          'three flags, five ledger tags, five amendment tests and three index namespaces')


if __name__ == '__main__':
    main(Path(sys.argv[1]), Path(sys.argv[2]))
