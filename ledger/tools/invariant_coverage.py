"""Generate the structural protocol coverage index from the local proof package."""
from pathlib import Path
import re, tarfile, hashlib, json

root=Path(__file__).resolve().parents[1]
pin='https://github.com/XRPLF/rippled/blob/fc46e966d221aea0b78d9d3088c5c0be4151b79f/'
def require(ok,msg):
    if not ok:
        raise ValueError(msg)

def local(module):
    return (root/'proofs'/(module+'.lean')).read_text()

def cases(module,name):
    first=local(module).split('\ndef '+name+' ',1)[1].split('\n\n',1)[0]
    labels=re.findall(r'^  \| \.(\w+) =>\s+some ',first,re.M)
    require(len(labels)==len(set(labels)),'duplicate case')
    return set(labels)

manifest=json.loads((root/'sources/blobs.json').read_text())
archive={}
hdr='include/xrpl/tx/invariants/InvariantCheck.h'
with tarfile.open(root/'sources/xrpl-3.5.0.tar.gz','r:gz') as f:
    for item in f:
        name=item.name
        if name!=hdr and not re.fullmatch(r'src/libxrpl/tx/invariants/\w+\.cpp',name):
            continue
        require(name not in archive and item.isfile(),'duplicated or non-file source')
        b=f.extractfile(item).read()
        require(hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()==manifest[name],name)
        archive[name]=b.decode()
raw,=re.findall(r'using\s+InvariantChecks\s*=\s*std::tuple<([^>]+)>;',archive[hdr])
protocol=[k.strip() for k in raw.split(',')]
decl,=re.findall(r'def protocol : List Check :=\s*\[([^\]]+)\]',local('InvariantDispatch'))
require(protocol==re.findall(r'\.(\w+)',decl) and len(set(protocol))==len(protocol)==33,'protocol order')
base=cases('InvariantView','finalize')
additional=cases('GuardView','final')
generated=cases('GuardMachine','machine')
journal=cases('JournalChecks','final')
fields=cases('JournalChecks','machine')
last=cases('ProtocolView','final')
require(len(last)==5 and not (base|additional|journal)&last and
        base|additional|journal|last==set(protocol),'incomplete protocol coverage')
reverse=re.findall(r'^  \| (\w+) => exact congrArg some ',local('ProtocolIff'),re.M)
require(sorted(reverse)==sorted(protocol),'converse proof coverage')
supplied,=re.findall(r'def supplied : List Check :=\s*\[([^\]]+)\]',local('JournalLinks'))
require(not (base|additional)&journal and fields<=journal and
        (base|additional|journal)<=set(protocol),'unexpected journal branch')
require([k for k in protocol if k not in base|additional|journal]==re.findall(r'\.(\w+)',supplied),
        'supplied finalizer mismatch')
require((len(journal),len(fields))==(14,2),'journal coverage')
require(not base & additional and generated<=additional and base|additional<=set(protocol),
        'unexpected case')
require((len(base),len(additional),len(generated))==(6,8,5),'expected sets')
def locate(k,method):
    hits=[(name,n) for name,data in archive.items() if name!=hdr
          for n,line in enumerate(data.splitlines(),1) if line.startswith(k+'::'+method+'(')]
    require(len(hits)==1,k+' '+method)
    name,n=hits[0]
    return '['+method+']('+pin+name+'#L'+str(n)+')'

print('# Protocol check coverage\n')
print('[Combined proof](ProtocolView.md) · [Order and control flow](InvariantDispatch.md) · [Full type inventory](Coverage.md)\n')
print('The normal-return application model computes **33 of 33** protocol finalizers from typed observations. The [acceptance equivalence](proofs/ProtocolIff.lean) covers this same set in both directions. The separate transaction-specific callback is outside this table. Every row still needs full validator correspondence.\n')
print('Each C++ link points to a method definition in the pinned release. The model column links to the Lean function that selects the verdict. The last column identifies branches where the [field formulas](FieldPolicy.md) or [guard formulas](GuardView.md) can replace the typed result under the [width conditions](GuardView.md#six-compiled-contracts-for-five-checks). The [vault ABI checks](VaultInvariant.md#compiled-helpers) cover parts of slot 25. Three of the six base checks already use [earlier generated formulas](InvariantAccounting.md#compiled-checks).\n')
print('| Slot | Protocol check | C++ methods | Model | Additional substitution |')
print('|---:|---|---|---|---|')
for i,k in enumerate(protocol,1):
    code=locate(k,'visitEntry')+' · '+locate(k,'finalize')
    m='InvariantView' if k in base else 'GuardView' if k in additional else 'JournalChecks' if k in journal else 'ProtocolView'
    decision='[Computed](proofs/'+m+'.lean)'
    subst='[GuardMachine](proofs/GuardMachine.lean)' if k in generated else '[JournalChecks](proofs/JournalChecks.lean)' if k in fields else '—'
    print(f'| {i} | {k} | {code} | {decision} | {subst} |')
print('\nThe [indexer](tools/invariant_coverage.py) checks the tuple order, source blob IDs, method locations and named branch sets, including the converse proof. It is a structural cross-check. The proofs and solver reports supply the behavioral evidence for the modeled portions. Recreate this table from the package directory with the following command.\n')
print('~~~sh\npython3 -B tools/invariant_coverage.py | diff - InvariantCoverage.md\n~~~')
