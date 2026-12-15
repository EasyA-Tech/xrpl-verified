"""Read-only consistency check for the pinned 3.5.0 invariant lists and hooks."""
import re
import sys
from pathlib import Path


def demand(ok, what):
    if not ok:
        raise ValueError(what)


def uncomment(text):
    return re.sub(r"/\*.*?\*/|//[^\n]*", "", text, flags=re.S)


def main(root, lean):
    include = root / "include/xrpl"
    hdr = (include / "tx/invariants/InvariantCheck.h").read_text()
    raw, = re.findall(r"using\s+InvariantChecks\s*=\s*std::tuple<([^>]+)>;", uncomment(hdr))
    compiled = [item.strip() for item in raw.split(",")]
    model, = re.findall(r"def protocol : List Check :=\s*\[([^\]]+)\]", lean.read_text())
    expected = [item.strip() for item in model.split(",")]
    demand(len(compiled) == len(set(compiled)) == 33, "protocol tuple shape")
    demand(["." + name for name in compiled] == expected, "protocol tuple order")

    tx = uncomment((include / "protocol/detail/transactions.macro").read_text())
    kinds = re.findall(r"^TRANSACTION\(\s*\w+,\s*(\d+),\s*(\w+)\s*,", tx, flags=re.M)
    demand(len(kinds) == len(set(k for k, _ in kinds)) == 86, "transaction catalogue")
    cleanup = lean.with_name('InvariantCleanup.lean').read_text()
    def values(label):
        fields, = re.findall(r"def "+label+r" : List \w+ := \[([^\]]+)\]",cleanup)
        return [x.strip().lstrip('.') for x in fields.split(',')]
    settings=re.findall(r"^TRANSACTION\(\s*\w+,\s*(\d+),\s*\w+,\s*\(\{([^}]*)\}\)",tx,re.M)
    demand(len(settings)==86,"privilege coverage")
    for key in ['must','may']:
        flag='Privilege::'+key.capitalize()+'DeleteAcct'
        demand([i for i,text in settings if flag in text]==values(key),"delete privileges")
    lib=root/'src/libxrpl'
    direct=(lib/'protocol/Indexes.cpp').read_text().split('kDirectAccountKeylets{',1)[1].split('};',1)[0]
    names=re.findall(r'\.function\s*=\s*&keylet::(\w+)',uncomment(direct))
    demand([name.replace('nftokenPage','nft') for name in names]==values('direct'),'keylets')
    sf=uncomment((include/'protocol/detail/sfields.macro').read_text())
    fields=re.findall(r'TYPED_SFIELD\((sf\w+),[^)]*\bkSmdPseudoAccount\b[^)]*\)',sf)
    pseudo={'sfAMMID':'amm','sfVaultID':'vault','sfLoanBrokerID':'loanBroker'}
    account=(include/'protocol/detail/ledger_entries.macro').read_text().split(
        'LEDGER_ENTRY(ltACCOUNT_ROOT,',1)[1].split('}))',1)[0]
    demand(all(name in account for name in fields) and [pseudo[f] for f in fields]==values('pseudo'),
           'pseudo-account fields')
    code=uncomment((lib/'tx/invariants/InvariantCheck.cpp').read_text())
    clause=code.split('AccountRootsDeletedClean::finalize(',1)[1].split('bool const enforce =',1)[1].split(';',1)[0]
    rules=re.findall(r'enabled\((\w+)\)',clause)
    enabled=cleanup.split('def enforce ',1)[1].split('def zeroed',1)[0]
    demand(len(rules)==4 and rules==re.findall(r'AmendmentTable\.(\w+)\.id',enabled),'cleanup rules')
    print('Account deletion privileges, six direct keys, three pseudo fields and four activation gates agree')
    aliases = {}
    headers = include / "tx/transactors"
    for name in ("system/Change.h", "bridge/XChainBridge.h"):
        text = uncomment((headers / name).read_text())
        aliases.update(re.findall(r"^using (\w+) = (\w+);", text, re.M))
    classes = {aliases.get(name, name) for _, name in kinds}
    demand(len(classes) == 84, "transaction class aliases")

    hooks = {"visitInvariantEntry": "", "finalizeInvariants": "returntrue;"}
    found = set()
    functions = re.compile(
        r"\b(\w+)::(visitInvariantEntry|finalizeInvariants)\s*\([^{};]*?\)\s*\{([^{}]*)\}")
    for file in (root / "src/libxrpl/tx/transactors").rglob("*.cpp"):
        text = uncomment(file.read_text())
        for cls, hook, body in functions.findall(text):
            demand((cls, hook) not in found, f"duplicate {cls}::{hook}")
            demand("".join(body.split()) == hooks[hook], f"nontrivial body in {file} for {cls}::{hook}")
            found.add((cls, hook))
    demand(found == {(cls, hook) for cls in classes for hook in hooks}, "custom hook coverage")
    print("33 protocol checks in order, 86 transaction names, 84 classes, 168 trivial hook bodies")


if __name__ == "__main__":
    main(Path(sys.argv[1]), Path(sys.argv[2]))
