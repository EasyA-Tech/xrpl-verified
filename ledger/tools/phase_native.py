"""Compare both binary32 evaluation modes of the intermediate pause threshold."""
from pathlib import Path
import subprocess, sys

def cases():
    rows=set()
    nset=list(range(1,33))+[127,128,129,255,256,1000,4095,65535,2**24-1,
                            2**24,2**24+1,2**32-1,2**63-1,2**64-1]
    for n in nset:
        for q in [0,1,3*n//5,4*n//5,n-1,n,2**64-1]:
            for p in [1,2,3]:
                t=q+((n-q)*p)//4
                for a in [0,1,n,n-1,t-1,t,t+1]:
                    if 0<=a<=n: rows.add((n,q,p,a))
    if len(rows)!=5208: raise ValueError('pause case inventory')
    return [' '.join(map(str,r)) for r in sorted(rows)]

def main(src,tmp,fixture):
    source=(src/'include/xrpl/consensus/Consensus.h').read_text().splitlines()
    body='\n'.join(source[1384:1393])
    if 'float const nonLaggards' not in body or 'willPause = true' not in body:
        raise ValueError('pause extraction')
    wrapper="""#include <iostream>
#include <cstddef>
#include <cmath>
#include <limits>
static_assert(sizeof(std::size_t)==8);
static_assert(std::numeric_limits<float>::is_iec559 && sizeof(float)==4);
int main(){
std::size_t totalValidators,quorum,phase,active;
while (std::cin>>totalValidators>>quorum>>phase>>active){
std::size_t laggards=totalValidators-active,offline=0;
constexpr std::size_t kMaxPausePhase=4;
bool willPause=false;
""" + body + """
bool fused=nonLaggards/totalValidators < std::fma(allowedDissent,phaseFactor,quorumRatio);
std::cout<<willPause<<" "<<fused<<"\\n";
}
}"""
    cpp=tmp/'phase.cpp'
    cpp.write_text(wrapper)
    rows=cases()
    reference=fixture.read_text()
    for level in ('-O0','-O2'):
        subprocess.run(['c++','-std=c++23',level,'-fno-fast-math','-ffp-contract=off',
                        cpp,'-o',tmp/'phase'],check=True)
        result=subprocess.run([tmp/'phase'],input='\n'.join(rows)+'\n',
                              capture_output=True,text=True,check=True).stdout.splitlines()
        transcript=''.join(row+' '+value+'\n' for row,value in zip(rows,result,strict=True))
        if transcript!=reference: raise ValueError('pause transcript '+level)
    print('PASS 5208 pause inputs, separate and fused, -O0 and -O2')
if __name__=='__main__':
    main(*map(Path,sys.argv[1:]))
