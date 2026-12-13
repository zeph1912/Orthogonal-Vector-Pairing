"""Exact interval proof for convexity of the symmetric root exponent.

Run with Python 3.12. No external packages. Every real computation uses
outward-rounded fixed point or a Fraction. Intervals store integer endpoints.
"""
from fractions import Fraction as F

S=10**24
N=164
XMAX=7*S//10
CELLS=128


def ceildiv(x,y):
    return -((-x)//y)


class I:
    def __init__(self,lo,hi=None):
        self.lo=lo
        self.hi=lo if hi is None else hi
        assert self.lo<=self.hi
    def __repr__(self):
        return f"[{self.lo}/{S},{self.hi}/{S}]"
    def __add__(self,y):
        if isinstance(y,int):
            y=I(y*S)
        return I(self.lo+y.lo,self.hi+y.hi)
    __radd__=__add__
    def __neg__(self):
        return I(-self.hi,-self.lo)
    def __sub__(self,y):
        return self+(-y)
    def __rsub__(self,y):
        return (-self)+y
    def __mul__(self,y):
        if isinstance(y,int):
            return I(min(self.lo*y,self.hi*y),max(self.lo*y,self.hi*y))
        vals=[x*z for x in (self.lo,self.hi) for z in (y.lo,y.hi)]
        return I(min(vals)//S,ceildiv(max(vals),S))
    __rmul__=__mul__
    def __truediv__(self,y):
        if isinstance(y,int):
            assert y>0
            return I(self.lo//y,ceildiv(self.hi,y))
        assert y.lo>0
        return self*I(S*S//y.hi,ceildiv(S*S,y.lo))


def coeffs(lam):
    m=1-lam
    p,u,v=2*lam,I(2*S),I(0)
    c=[(2*m,I(-2*S),I(0))]
    for j in range(2,N+1):
        r=j-1+2*lam
        p,u,v=(r*p)/j,(r*u+2*p)/j,(r*v+4*u)/j
        D=j-m
        # m/(j-m)=j/(j-m)-1
        q=m/D
        dq=I(-j*S)/D/D
        ddq=(-2*dq)/D
        c.append((p*q,u*q+p*dq,v*q+2*u*dq+p*ddq))
    return c

r=F(7,10)
terms=16*F(N+1)**2*r**(N+1)
ratio=r*F(N+2,N+1)**2
tail=terms/(1-ratio)
T=ceildiv(tail.numerator*S,tail.denominator)


def pos_bound(c,x,is_upper):
    # Horner evaluation at a fixed x>=0. Coefficients are nonnegative.
    v=0
    if is_upper:
        for a,_,_ in reversed(c):
            v=ceildiv((v+a.hi)*x,S)
        return v+T
    for a,_,_ in reversed(c):
        v=((v+a.lo)*x)//S
    return v


def bracket(c,iters):
    lo,hi=0,XMAX
    assert pos_bound(c,XMAX,False)>S
    for i in range(iters):
        mid=(lo+hi)//2
        if pos_bound(c,mid,True)<S:lo=mid
        else:hi=mid
    left=lo
    lo,hi=0,XMAX
    for i in range(iters):
        mid=(lo+hi)//2
        if pos_bound(c,mid,False)>S:hi=mid
        else:lo=mid
    assert pos_bound(c,left,True)<S<pos_bound(c,hi,False)
    return I(left,hi)


def derivatives(lam,iters=22):
    c=coeffs(lam)
    x=bracket(c,iters)
    a=b=d=e=f=I(-T,T)
    power=I(S)
    for j,(w,u,v) in enumerate(c,1):
        power=power*x
        a+=power*u
        b+=power*w*j
        d+=power*v
        e+=power*u*j
        f+=power*w*(j*j)
    tp=a/b
    tpp=(d-2*tp*e+tp*tp*f)/b
    upp=(1-lam)*tpp-2*tp
    return x,tp,upp


def ln(z):
    z=F(z,S)
    assert 1<=z<=3
    v=(z-1)/(z+1)
    n=40
    l=sum(2*v**(2*j+1)/(2*j+1) for j in range(n))
    h=l+2*v**(2*n+1)/((2*n+1)*(1-v*v))
    return I((l*S)//1,ceildiv(h.numerator*S,h.denominator))


def main():
    assert __debug__
    assert S%(2*CELLS)==0
    sl=[]
    for j in range(CELLS):
        lam=I(S*j//(2*CELLS),S*(j+1)//(2*CELLS))
        x,tp,upp=derivatives(lam)
        assert upp.lo>0,(j,x,tp,upp)
        sl.append((upp.lo,upp.hi))
    print("scale",S,"cells",CELLS,"terms",N,"scaled tail",T)
    print("d2(log Y)/d(lambda)^2 interval",min(z[0] for z in sl),max(z[1] for z in sl),"units of 1/scale")
    x,tp,_=derivatives(I(S//2),76)
    t=I(-ln(2*x.hi).hi,-ln(2*x.lo).lo)+ln(2*S)
    ln2=ln(2*S)
    derivative=(t-tp/2)/(2*ln2)
    critical=I(S)/derivative
    print("x(0) for theta=0",x)
    print("d(log2 Y)/d(theta) at 0",derivative)
    print("c_critical",critical)
    print("all checks passed")

if __name__=="__main__":
    main()
