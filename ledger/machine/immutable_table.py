"""Check immutable field groups and regenerate the Lean field and bit-index map."""
import re,sys,json
from pathlib import Path

def read(root):
    src=(root/'src/libxrpl/tx/invariants/InvariantCheck.cpp').read_text()
    body=src.split('NoModifiedUnmodifiableFields::finalize(',1)[1].split('void\nValidAmounts::visitEntry',1)[0]
    body=re.sub(r'/\*.*?\*/|//[^\n]*','',body,flags=re.S)
    fields=lambda b:re.findall(r'kFieldChanged\(before, after, (sf\w+)\)',b)
    clause=body.split('switch (type)',1)[1]
    tags=re.findall(r'case (lt\w+):',clause)
    if tags!=['ltLOAN_BROKER','ltLOAN','ltVAULT']:
        raise ValueError('case tags')
    blocks=[clause.split('case '+tag+':',1)[1].split('break;',1)[0] for tag in tags]
    groups=dict(common=fields(body.split('switch (type)',1)[0]),broker=fields(blocks[0])[:-1],
                later=fields(blocks[0])[-1:],loan=fields(blocks[1]),vault=fields(blocks[2]))
    if list(map(len,groups.values()))!=[2,9,1,18,12] or sum(groups.values(),[])!=fields(body):
        raise ValueError('immutable groups')
    if re.findall(r'enabled\((\w+)\)',body)!=['featureLendingProtocol','featureLendingProtocolV1_2',
       'featureLendingProtocolV1_1','featureLendingProtocolV1_1']:
        raise ValueError('amendment order')
    names=list(dict.fromkeys(fields(body)))
    if len(names)!=36:raise ValueError('immutable names')
    return groups,names

def main(root,db,dest):
    catalog=json.loads(db.read_text())
    codes={f['name']:f['code'] for f in catalog['fields']}
    kinds={e['tag']:e['id'] for e in catalog['ledger_entries']}
    groups,names=read(root)
    if [kinds[x] for x in ('ltLOAN_BROKER','ltLOAN','ltVAULT')]!=[136,137,132]:
        raise ValueError('ledger tags')
    flags=(root/'include/xrpl/protocol/LedgerFormats.h').read_text()
    masks=dict(re.findall(r'LSF_FLAG\((\w+),\s*(0x\w+)\)',flags))
    if [int(masks[x],16) for x in ['lsfLoanDefault','lsfLoanOverpayment']]!=[65536,262144]:
        raise ValueError('loan flags')
    out=['import FormatCheck','','/- Generated from the release field comparisons by machine/immutable_table.py. -/',
         'namespace XRPL.FixedTable','']
    out.extend(f'def {k} : Nat := {codes[k]}' for k in names)
    out+=['','def codes : List Nat := ['+', '.join(names)+']','']
    for key,items in groups.items():
        mask=sum(1<<names.index(x) for x in items)
        out.append('def '+key+' : List Nat := ['+', '.join(items)+']')
        out.append(f'def {key}Mask : BitVec 64 := {mask}')
        out.append('')
    out+=['theorem unique : codes.Nodup := by decide',
          'theorem size : codes.length = 36 := by decide',
          'theorem declared : codes.all Catalog.codes.contains = true := by decide',
          '','end XRPL.FixedTable','']
    dest.write_text('\n'.join(out))

if __name__=='__main__':main(*map(Path,sys.argv[1:]))
