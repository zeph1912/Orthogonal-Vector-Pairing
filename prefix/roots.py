"""Dimension-sensitive exact counting bound. Python 3.10+, stdlib.
Floats propose theta and a bracket. Only rational/integer checks certify them.
For fixed theta, x = Y^(-1/m) and S(x) = 1 as in the proof.
"""
from fractions import Fraction as F
import math, json, sys
from pathlib import Path

def propose(theta):
    m=(1+theta)*0.5
    l=0.49; r=.71
    for _ in range(52):
        x=(l+r)/2
        t=1.; total=0.
        for j in range(1,145):
            t*=x*(j-theta)/j
            total+=t*m/(j-m)
        if total>1: r=x
        else: l=x
    return -m*math.log2(x),x

def search(c):
    a=0.; b=1.-1.e-6
    def k(t):
        return c*propose(t)[0]-t
    for _ in range(33):
        l=(2*a+b)/3; r=(a+2*b)/3
        if k(l)<k(r): b=r
        else: a=l
    return F(min(9999,max(0,round(5000*(a+b)))),10000)

CS=['1.05','1.1','1.2','1.25','1.3','1.35','1.356','1.4','1.45','1.5','1.55','1.6','5/3','1.7','1.75','1.8','1.9','1.95','2','2.01','2.5','3','3.8']
PATH=Path(__file__).with_name('certificate.json')
NTERMS=142
K=10**14

def generate():
    # Only candidate generation. Run this script with no arguments to verify.
    cases=[]
    for i in range(20):
        cases.append((None,F(i,20)))
    for c in CS:
        cases.append((c,search(float(F(c)))))
    out=[]
    for c,t in cases:
        x=round(propose(float(t))[1]*K)
        out.append(dict(c=c,theta=str(t),lo=x-5,hi=x+5))
    PATH.write_text(json.dumps(out,indent=1)+'\n')

def bracket(t,x):
    # Fixed-point enclosure, positive terms only. Each operation rounds outward.
    assert 0<=t<1 and 0<x<K
    p,q=t.numerator,t.denominator
    base=10**34
    lo=hi=base
    L=H=0
    for j in range(1,NTERMS+1):
        r=x*(q*j-p)
        s=K*q*j
        lo=lo*r//s; hi=(hi*r+s-1)//s
        z=2*q*j-q-p
        L+=lo*(p+q)//z
        H+=(hi*(p+q)+z-1)//z
    # Consecutive term ratios are strictly below x/K.
    H+=(hi*(p+q)*x+z*(K-x)-1)//(z*(K-x))
    return F(L,base),F(H,base)

def ln_ge1(z):
    assert 1<=z<=3
    u=(z-1)/(z+1)
    n=36
    a=sum(2*u**(2*i+1)/(2*i+1) for i in range(n))
    return a,a+2*u**(2*n+1)/((2*n+1)*(1-u*u))

D=ln_ge1(F(2))
def check(case):
    t=F(case['theta']); m=(1+t)/2
    lo=case['lo']; hi=case['hi']
    assert isinstance(lo,int) and isinstance(hi,int) and 0<lo<hi<K
    assert bracket(t,lo)[1]<1<bracket(t,hi)[0]
    e=(m*ln_ge1(F(K,hi))[0]/D[1],m*ln_ge1(F(K,lo))[1]/D[0])
    assert t<e[0]<e[1] and e[1]-e[0]<F(1,10**11)
    return t,e

def fmt(z,k=10,up=False):
    z= -((-z*10**k)//1) if up else (z*10**k)//1
    return f'{z//10**k}.{z%10**k:0{k}d}'

def main():
    assert __debug__
    records=json.loads(PATH.read_text())
    old=check(records[0])[1]
    assert F(records[0]['theta'])==0 and F('.2626480006')<old[0]<old[1]<F('.2626480007')
    assert [r['c'] for r in records if r['c']]==CS
    print('c      theta   log2(Y)_lower log2(Y)_upper   new N power <   min(pair,dense,Ye) >=   gap >    log2(base) <')
    for r in records:
        t,e=check(r)
        line=f"{r['c'] or '-':<6} {fmt(t,4)}  {fmt(e[0])}  {fmt(e[1],up=True)}"
        if r['c']:
            c=F(r['c'])
            val=1-t+c*e[1]
            prev=min(F(2),c,1+c*old[0])
            if c<=2: assert val<prev
            line+=f"   {fmt(val,9,True)}       {fmt(prev,9)}          "+(fmt(prev-val,8) if prev>val else '    --    ')+f"   {fmt((val-1)/c,9,True)}"
        print(line)
    print(f'PASS {len(records)} brackets, {NTERMS} terms, c is the multiplier of log2 N. Fixed slack is absorbed by each strict upper rounding.')
if __name__=='__main__':
    if sys.argv[1:]==['--generate']: generate()
    main()
