"""Build witnesses from exact subset sums of powers of ten modulo n.
Generation is untrusted. The Lean checker tests each individual witness.
"""
import math
from pathlib import Path
import sys

def witness(n):
    core=n
    zeros=0
    while (g:=math.gcd(core,10)) > 1:
        zeros+=1
        core//=g
    if core==1:
        return 10**zeros
    mask=(1<<core)-1
    tape=[]
    state=1
    r=1
    for i in range(core):
        if (state>>(core-r))&1:
            rest=core-r
            m=1
            for step,old in reversed(tape):
                m*=10
                if not (old>>rest)&1:
                    rest=(rest-step)%core
                    m+=1
            assert rest==0
            return m*10**zeros
        tape.append((r,state))
        state |= ((state<<r)&mask) | (state>>(core-r))
        r=10*r%core
    raise ValueError(n)

def build(k):
    best=(0,0)
    for n in range(1,10**k-1):
        m=witness(n)
        assert 0<m<int('1'*(9*k)) and m%n==0 and set(str(m))<={'0','1'}
        best=max(best,(m,n))
        if n+2==10**len(str(n)):
            print('n ≤',n,'largest witness',best[0],'at',best[1],flush=True)
        yield m

if __name__=='__main__':
    k=int(sys.argv[1])
    p=Path(__file__).parent / f'data{k}.txt'
    p.write_text('\n'.join(map(str,build(k)))+'\n')
