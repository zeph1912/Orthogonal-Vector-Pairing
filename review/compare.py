"""Exact interval lower witnesses for a *comparison formula* on diagonal slices.
Python 3.10+, standard library. No claim of an algorithmic lower bound.
Run python3 compare.py. Output values are rounded DOWN.
"""
from fractions import Fraction as Q

P = 2**112
def down(x):
    return Q((x*P).__floor__(), P)
def up(x):
    return -down(-x)
def I(x):
    return x if isinstance(x, tuple) else (Q(x), Q(x))
def add(x, y):
    a,b=I(x); c,d=I(y)
    return down(a+c),up(b+d)
def sub(x,y):
    c,d=I(y)
    return add(x,(-d,-c))
def mul(x,y):
    a,b=I(x); c,d=I(y)
    p = [a*c,a*d,b*c,b*d]
    return down(min(p)),up(max(p))
def div(x,y):
    c,d=I(y)
    assert c>0
    return mul(x,(1/d,1/c))

def exp_positive(x):
    assert 0<=x<=3
    term=s=Q(1)
    for j in range(1,61):
        term *= x/j
        s += term
    # Ratios after term 60 do not exceed x/61.
    return down(s),up(s+term*x/(61-x))

def atanh_series(t):
    # Twice atanh; remaining powers decrease at least geometrically.
    assert 0<=t<=Q(1,3)
    n=36
    z=sum((2*t**(2*j+1)/(2*j+1) for j in range(n)),Q(0))
    return down(z),up(z+2*t**(2*n+1)/((2*n+1)*(1-t*t)))

LOG2=atanh_series(Q(1,3))
def log2_point(x):
    assert x>0
    s=0
    while x<1:
        x*=2; s-=1
    while x>=2:
        x/=2; s+=1
    return add(s,div(atanh_series((x-1)/(x+1)),LOG2))
def lg(x):
    a,b=I(x)
    return log2_point(a)[0],log2_point(b)[1]
def entropy(x):
    y=sub(1,x)
    return sub(sub(0,mul(x,lg(x))),mul(y,lg(y)))
def show(x,n=7):
    value=int(I(x)[0]*10**n)
    return f'{value//10**n}.{value%10**n:0{n}d}'

witnesses=[
("1.1",342051,467486), ("1.2",528888,427235), ("1.25",605978,407217),
("1.3",675002,387950), ("1.35",737158,369686), ("1.4",793369,352545),
("1.45",844389,336561), ("1.5",890848,321714), ("1.55",933283,307953),
("1.6",972148,295210), ("5/3",1019082,279672), ("1.7",1040676,272477),
("1.75",1070959,262339), ("1.8",1098931,252927), ("1.9",1148772,236034),
("2",1191597,221355), ("2.5",1199679,186547), ("3",1199679,161453)]
def main():
    print("c       x*10^6  u*10^6  weight s   1+c G(s)   c h(u)     1+c s h(u/s)    minimum")
    for cs,X,U in witnesses:
        c=Q(cs); x=Q(X,10**6); u=Q(U,10**6)
        E=exp_positive(2*x)
        sinh2=div(sub(E,div(1,E)),2)
        tanh=div(sub(E,1),add(E,1))
        s=div(2*x,add(2*x,sinh2))
        assert 0<u<s[0]<=s[1]<Q(1,2)
        g=sub(mul(s,lg(mul(x,tanh))),lg(tanh))
        costs = [add(1,mul(c,g)), mul(c,entropy(u)), add(1,mul(mul(c,s),entropy(div(u,s))))]
        assert max(z[1]-z[0] for z in costs) < Q(1,10**23)
        low=min(z[0] for z in costs)
        assert low>1 and low<=min(2,c)
        if cs=='1.5': assert low>Q('1.35935')
        if cs=='2': assert low>Q('1.52526')
        print(f"{cs:<7} {X:7} {U:7}  {show(s)}  {show(costs[0])}  {show(costs[1])}  {show(costs[2])}       {show(low)}")
if __name__=='__main__':
    main()
