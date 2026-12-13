"""Decision trade-off. As in roots.py floats only propose witnesses on --generate."""
from roots import F, D, ln_ge1, fmt, CS
import math,json,sys
from pathlib import Path
PATH=Path(__file__).with_name('decision.json')

def guess(c):
    def cost(t):
        z=2**(-(1+t)/(1-t))
        return 1-t+c*(1+t-(1-t)*math.log2(2-z))/2
    a,b=0,.999999
    for i in range(42):
        l=(2*a+b)/3; r=(a+2*b)/3
        if cost(l)<cost(r): b=r
        else: a=l
    return F(min(9999,max(0,round(5000*(a+b)))),10000)

def bounds(t):
    # For log2(2-z), get z=2^(-r), r>=1, by enclosing ln(1/z).
    r=(1+t)/(1-t)
    assert r>=1
    L=F(0); H=F(1,2)
    for _ in range(52):
        mid=(L+H)/2
        k=0; y=1/mid
        while y>2: y/=2; k+=1
        ll,lh=ln_ge1(y)
        if k+ll/D[1]>r: L=mid
        elif k+lh/D[0]<r: H=mid
        else: break
    assert H-L<=F(1,10**12)
    return (1+t-(1-t)*ln_ge1(2-L)[1]/D[0])/2,(1+t-(1-t)*ln_ge1(2-H)[0]/D[1])/2

def main():
    assert __debug__
    if sys.argv[1:]==['--generate']:
        PATH.write_text(json.dumps({c:str(guess(float(F(c)))) for c in CS},indent=1)+'\n')
    cases=json.loads(PATH.read_text())
    assert list(cases)==CS
    old=bounds(F(0))
    assert F('.20751874')<old[0]<old[1]<F('.20751876')
    print('c      theta    U_lower        U_upper        new N power <   min(pair,dense,AL) >=   gap >    log2(base) <')
    for cs,ts in cases.items():
        t=F(ts); c=F(cs)
        assert 0<=t<1
        low,high=bounds(t)
        assert high-low<F(1,10**12) and low>=t
        val=1-t+c*high; prev=min(F(2),c,1+c*old[0])
        if c<=2: assert val<prev
        print(f"{cs:<6} {fmt(t,4)}   {fmt(low)}   {fmt(high,up=True)}   {fmt(val,9,True)}       {fmt(prev,9)}          "+(fmt(prev-val,8) if prev>val else '    --    ')+f"   {fmt((val-1)/c,9,True)}")
    print(f'PASS {len(cases)} rigorous upper bounds, proposal optimization excluded from trust base.')
if __name__=='__main__': main()
