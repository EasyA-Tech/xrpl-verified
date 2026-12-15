"""Check both Lean collections and their intersection in one environment."""
import argparse, concurrent.futures, hashlib, json, os, re, shutil, subprocess, sys, tempfile
from pathlib import Path

root = Path(__file__).resolve().parent
base, extra = root/'ledger',root/'payment'
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('--base',type=Path,help='Reuse previously checked 807 ledger oleans. Default builds all sources.')
parser.add_argument('--native',action='store_true',help='Also repeat the four finite AMM C++ suites.')
parser.add_argument('--report',type=Path,help='Save inventory, statements and dependencies in this directory.')
args = parser.parse_args()

def require(ok,reason):
    if not ok:
        raise SystemExit(reason)

def integrity(d):
    for line in (d/'SHA256SUMS').read_text().splitlines():
        digest,path=line.split('  ',1)
        require(hashlib.sha256((d/path).read_bytes()).hexdigest()==digest,'Changed file '+path)

integrity(base)
if (root/'SHA256SUMS').exists():
    integrity(root)
subprocess.run([sys.executable,'-B',str(extra/'check_image.py')],check=True)
lean = ['lean','--trust=0','-DwarningAsError=true','--tstack=32768']
require('version 4.19.0,' in subprocess.check_output(['lean','--version'],text=True),'Lean 4.19.0 required')
files = sorted((base/'proofs').glob('*.lean'))+sorted(extra.glob('*.lean'))
modules={x.stem:x for x in files}
require(len(modules)==len(files)==872,'Module list mismatch')
deps, names, source = {},[],{}
for mod,x in modules.items():
    code=x.read_text()
    require(not re.search(r'\b(?:sorry|admit|axiom|unsafe|native_decide|sorryAx|ofReduceBool)\b',code),mod)
    deps[mod]=set(re.findall(r'^import (\w+)',code,re.M)) - {'Std','Init'}
    require(deps[mod].issubset(modules),mod+' has unknown imports')
    for t in re.findall(r"^(?:@\[simp\] )?theorem ([\w']+)",code,re.M):
        name='XRPL.'+mod+'.'+t
        names.append(name)
        source[name]=str(x.relative_to(root))
previous=json.loads((base/'evidence'/'lean.json').read_text())['dependencies']
require(len(names)==len(source)==10878 and len(previous)==10535,'Theorem inventory mismatch')
require(set(previous)=={t for t in names if source[t].startswith('ledger/')},'Base theorem mismatch')
with tempfile.TemporaryDirectory() as tmp:
    d=Path(tmp)
    env=dict(os.environ,LEAN_PATH=tmp)
    def command(argv,cwd=d):
        return subprocess.check_output(argv,cwd=cwd,env=env,text=True,stderr=subprocess.STDOUT)
    def build(m):
        f=modules[m]
        out=d/(m+'.olean')
        if args.base and f.parent==base/'proofs':
            shutil.copy(args.base/out.name,out)
        else:
            subprocess.run(lean+['-o',str(out),f.name],cwd=f.parent,env=env,check=True)
    pending=set(modules)
    with concurrent.futures.ThreadPoolExecutor(max_workers=2) as pool:
        while pending:
            ready=sorted(m for m in pending if not deps[m]&pending)
            require(ready,'Cyclic imports')
            list(pool.map(build,ready))
            pending.difference_update(ready)
    print('Loaded',len(modules),'modules. Reused',807 if args.base else 0,flush=True)
    (d/'Inventory.txt').write_text(''.join(n+'\n' for n in names))
    prefix=''.join('import '+m+'\n' for m in modules)
    def query(cmd):
        f=d/'Combined.lean'
        f.write_text(prefix+''.join(cmd+' '+n+'\n' for n in names))
        try:
            return command(lean+[f.name])
        except subprocess.CalledProcessError as error:
            raise SystemExit(error.output[-1500:])
    report={}
    for line in query('#print axioms').splitlines():
        match=re.fullmatch(r"'([^']+)' (?:does not depend on any axioms|depends on axioms: \[(.*?)\])",line)
        require(match,line)
        name,raw=match.groups()
        used=raw.split(', ') if raw else []
        require(set(used)<={'propext','Quot.sound','Classical.choice'} and name not in report,line)
        if name in previous:
            require(set(used)==set(previous[name]),'Base dependencies differ for '+name)
        report[name]=used
    require(set(report)==set(names),'Not all theorems were audited')
    print('Combined dependency audit passed for',len(names),'results.',flush=True)
    statements=query('#check')
    if args.report:
        args.report.mkdir(parents=True,exist_ok=True)
        (args.report/'statements.txt').write_text(statements)
        (args.report/'inventory.json').write_text(json.dumps(
            {n:{'file':source[n],'axioms':report[n]} for n in names},indent=1)+'\n')
    print('Replaying kernel declarations',flush=True)
    replay=command(lean+['--run',str(base/'tools'/'KernelReplay.lean'),'Inventory.txt',*sorted(modules)])
    print(replay,end='',flush=True)
    if args.report:
        (args.report/'kernel.log').write_text(replay)
    if args.native:
        for t in ['poolswap','pooloffer','poolflow','roundtrip']:
            cmd=([str(extra/'roundtrip.py')] if t=='roundtrip' else
                 [str(extra/(t+'-test')/(t+'_native.py')),'--lean-path',tmp])
            actual=subprocess.check_output([sys.executable,'-B',*cmd],env=env)
            require(actual==(extra/'evidence'/(t+'.log')).read_bytes(),t+' comparison differs')
            print('Matched',t,flush=True)
