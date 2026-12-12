"""Independent finite cross-checks. Usage: python3 recheck.py /path/to/OEIS"""
from collections import Counter
from math import gcd, isqrt
from pathlib import Path
import re
import sys

def primes_to(n):
    v = bytearray([1])*(n+1)
    v[0:2] = b'\0\0'
    for p in range(2, isqrt(n)+1):
        if v[p]:
            v[p*p::p] = b'\0'*((n-p*p)//p + 1)
    return v

def murthy_check():
    n=1002
    D=n*n-1
    prime=primes_to(D)
    odd={p for p in range(3, D+1, 2) if prime[p]}
    indices={p for p in odd if p<=n-3}
    terms=Counter((p+1)*(n-p-1)-1 for p in indices)
    hits={k:t for k,t in terms.items() if prime[k]}
    rest=odd-indices-set(hits)
    assert 1009 in rest
    assert not indices.intersection(hits)
    assert min(hits)>n-2
    assert hits[56519]==2
    excess=len(indices)+sum(hits.values())+len(rest)-len(odd)
    assert excess==5
    print('Niu–Zhang (3.2), n=1002, summands and RHS:',len(indices), sum(hits.values()), len(rest),len(odd))
    print('Repeated prime values:', sorted(k for k,t in hits.items() if t==2))
    print('Excess:',excess)

def digit_check(folder):
    s=(folder/'Record4.lean').read_text(encoding='utf-8')
    blocks=re.findall(r'private def block(\d+) : List ℕ := \[([^\]]*)\]',s)
    seen={}
    for base,entries in blocks:
        for i,m in enumerate(map(int,entries.split(',')), int(base)):
            assert i not in seen
            assert m>0 and m%i==0 and set(str(m))<={'0','1'}
            seen[i]=m
    assert set(seen)==set(range(1,9999))
    for k in range(1,5):
        assert max(seen[i] for i in range(1,10**k-1)) < (10**(9*k)-1)//9
    print('A004290: checked',len(seen),'positive moduli, all thresholds k = 1..4.')

def riesel_check(folder):
    s=(folder/'Riesel.lean').read_text(encoding='utf-8')
    ts=s.split('def witnesses',1)[1].split('def candidates',1)[0]
    ws=[(int(k),int(m)) for k,m in re.findall(r'\((\d+),\s*(\d+)\)',ts)]
    assert len(set(k for k,m in ws))==len(ws)==41
    for k,m in ws:
        v=k*(1<<m)-1
        assert k<509203 and k%2 and m>0
        for d in range(1,4097):
            assert gcd(v,(1<<d)-1)==1
    print('A108129: checked',len(ws),'listed multipliers, all orders 1..4096.')

def row_check():
    count=0
    for n in range(1,1001):
        for m in range(1,n-6*isqrt(2*n)):
            k=isqrt(n*m)+1
            t=isqrt(k*k-n*m)
            i,j=k+t,k-t
            assert 0<j<i<n and i-j<=2*isqrt(2*i)
            assert n*m<=i*j and i*(j+1)<=n*(m+1)
            count+=1
    print('A110835: checked',count,'far rows, n = 1..1000.')

if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled.')
    modules=Path(sys.argv[1])
    murthy_check()
    digit_check(modules)
    riesel_check(modules)
    row_check()
