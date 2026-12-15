"""Find a checked theorem by name. Pass --statement to see the actual hypotheses."""
import argparse,json,re
from pathlib import Path

root=Path(__file__).resolve().parent
p=argparse.ArgumentParser(description=__doc__)
p.add_argument('name',help='Full or partial theorem name, case insensitive')
p.add_argument('--statement',action='store_true',help='Print the Lean signature and recorded dependencies')
args=p.parse_args()
evidence=root/'evidence'
index=json.loads((evidence/'inventory.json').read_text())
names=[n for n in index if args.name.lower() in n.lower()]
if not names:
    raise SystemExit('No matching named theorem.')
if args.statement:
    text=(evidence/'statements.txt').read_text()
    spans=list(re.finditer(r'^XRPL\.\w+\.[\w\x27]+',text,re.M))
    if [m.group() for m in spans]!=list(index):
        raise SystemExit('Names differ from the statement inventory.')
    statements={m.group():text[m.start():spans[i+1].start() if i+1<len(spans) else None].strip()
                for i,m in enumerate(spans)}
for n in names:
    file=index[n]['file']
    print(n,file,sep='  ')
    if args.statement:
        print(statements[n])
        print('Axiom dependencies',', '.join(index[n]['axioms']) or 'none',end='\n\n')
