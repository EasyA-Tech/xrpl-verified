"""Compare the nested OpenView loop to the deterministic Lean transcript."""
from hashlib import sha256
from pathlib import Path
import re,subprocess,sys

src,tmp,evidence=map(Path,sys.argv[1:])
def read(rel,digest):
    b=(src/rel).read_bytes()
    if sha256(b).hexdigest()!=digest: raise ValueError(rel)
    return b.decode()
cpp=read("src/libxrpl/tx/apply.cpp","656182354ab102ca5e775d9bd7effbe40132ca4a5e9fcc05aaab076b0d67f717")
ter=read("include/xrpl/protocol/TER.h","ba315856555ddec5c1b42d623af3c4b6ac18ac168fd446fec5142f2a074e1879")
flags=read("include/xrpl/protocol/TxFlags.h","718ecf6045ad8d8d4aff6f1bd198412e36b567da1408076343b3451533f7d700")
names="telLOCAL_ERROR temMALFORMED tefFAILURE terRETRY tesSUCCESS tecCLAIM".split()
defs="".join("constexpr int "+re.search(r"\b"+name+r"\s*=\s*-?\d+",ter)[0]+";\n" for name in names)
defs+="\n".join(ter.splitlines()[660:696])
modes=re.findall(r"TF_FLAG\((tf(?:AllOrNothing|UntilFailure|OnlyOne|Independent)), (0x[0-9a-fA-F]+)\)",flags)
if len(modes)!=4: raise ValueError(modes)
values="".join(f"constexpr unsigned {k}={v};\n" for k,v in modes)
body="\n".join(cpp.splitlines()[200:317])
adapter=Path(__file__).with_name("batch.cpp.in").read_text()
unit=adapter.replace("/*TER*/",defs).replace("/*FLAGS*/",values).replace("/*APPLY*/",body)
if sha256(evidence.read_bytes()).hexdigest()!="14387bfc0a4e697014c6ab85b3bca31416638bd690d177bcfbe279462340b435":
    raise ValueError("batch cases")
rows=[s.split() for s in evidence.read_text().splitlines()]
grid={(str(1<<bit),str(n),str(i)) for bit in range(16,20) for n in range(2,9) for i in range(3**n)}
if (len(rows)!=40681 or len(grid)!=39348 or
        {tuple(r[:3]) for r in rows if r[3:6]==["0","1","1"]}!=grid or
        len({tuple(r[:6]) for r in rows})!=len(rows)):
    raise ValueError("batch matrix")
inputs="".join(" ".join(r[:6])+"\n" for r in rows)
want=[" ".join(r[6:]) for r in rows]
def native(code,suffix,opt):
    path=tmp.resolve()/("batch-"+suffix)
    path.with_suffix(".cpp").write_text(code)
    subprocess.run(["c++","-std=c++23",opt,str(path)+".cpp","-o",path],check=True)
    result=subprocess.run([path],text=True,input=inputs,stdout=subprocess.PIPE,check=True)
    seen=result.stdout.splitlines()
    if len(seen)!=len(want): raise ValueError("batch transcript truncated")
    return [i for i,(x,y) in enumerate(zip(want,seen),1) if x!=y]
for opt in ("-O0","-O2"):
    diff=native(unit,"reference"+opt,opt)
    if diff:raise ValueError((opt,len(diff),diff[:4]))
needle="if ((mode & tfAllOrNothing) != 0u)"
if unit.count(needle)!=1:raise ValueError("control target")
diff=native(unit.replace(needle,"if (false)"),"control","-O2")
if len(diff)!=9830: raise ValueError("rollback control")
print("batch native 39348 inner sequences and 1333 dispatch cases, -O0 and -O2, control differences="+str(len(diff)))

