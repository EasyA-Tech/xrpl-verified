"""Optional second-solver replay. Pass the path to the extracted XRPL directory."""
from pathlib import Path
from hashlib import sha256
import cvc5, json,sys

def check(file,mode):
    solver=cvc5.Solver()
    solver.setOption('tlimit-per','45000')
    if mode=='eager':
        solver.setOption('bitblast','eager')
    parser=cvc5.InputParser(solver)
    manager=parser.getSymbolManager()
    parser.setFileInput(cvc5.InputLanguage.SMT_LIB_2_6,str(file))
    answers=[]
    while not parser.done():
        cmd=parser.nextCommand()
        if cmd.isNull(): break
        out=cmd.invoke(solver,manager).strip()
        if cmd.getCommandName()=='check-sat':
            answers.append(out)
        elif out not in ('','success'):
            raise RuntimeError((file.name,out))
    if len(answers)!=1:raise RuntimeError(file)
    return answers[0]

def main():
    path=Path(sys.argv[1])
    records={}
    for file in sorted((path/'evidence').glob('*/*.smt2')):
        report=json.loads((file.parent/'results.json').read_text())
        expected=report['queries'][file.stem] if 'queries' in report else report['functions'][file.stem]['query_result']
        mode='default'
        result=check(file,mode)
        if result=='unknown' and 'QF_BV' in file.read_text().splitlines()[0]:
            mode='eager'
            result=check(file,mode)
        key=file.relative_to(path).as_posix()
        print(key,result,mode,file=sys.stderr,flush=True)
        records[key]=dict(sha256=sha256(file.read_bytes()).hexdigest(),cvc5=result,z3=expected,mode=mode)
    match=sum(r['cvc5']==r['z3'] and r['cvc5'] in ('sat','unsat') for r in records.values())
    print(json.dumps(dict(cvc5=cvc5.__version__,checked=len(records),agreements=match,records=records),indent=2))
    if match!=135 or len(records)!=135:raise SystemExit('incomplete comparison')
if __name__=='__main__':main()
