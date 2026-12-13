"""Small exact executable for the block and prefix identities. Python 3.10+.
These deliberately small circuits are test instances, not optimized asymptotic witnesses.
Masks are nonnegative integers, read low block first. Empty lists are allowed here.
"""
from itertools import combinations_with_replacement, product
from collections import Counter, defaultdict
from functools import lru_cache
from math import isqrt

def masks(k,j):
    return [x for x in range(1<<k) if x.bit_count()==j]

def compress(x,W):
    v=0; i=0
    while W:
        b=W&-W
        if x&b: v|=1<<i
        W-=b; i+=1
    return v

def stars(X,Y,side):
    if side: return [(c,R,L) for c,L,R in stars(Y,X,0)]
    return [((),[x],[y for y in Y if not x&y]) for x in X]

def buckets(k,i,j,side,depth):
    """One deterministic cover per step. A unique owner makes counts exact."""
    if side: return [(c,R,L) for c,L,R in buckets(k,j,i,0,depth)]
    X=masks(k,i); Y=masks(k,j)
    if not depth or not i or not j or i+j>=k:
        return stars(X,Y,depth%2)
    size=min(k-1,(k+j+1)//2)
    # Greedy cover. The paper uses conditional expectation instead.
    uncovered=set(Y); result=[]
    while uncovered:
        W=max(masks(k,size),key=lambda w:sum((y&w)==y for y in uncovered))
        assigned=sorted(y for y in uncovered if y&W==y)
        assert assigned
        uncovered.difference_update(assigned)
        for s in range(size-j+1):
            Xs=[x for x in X if (x&W).bit_count()==s]
            if not Xs: continue
            for color,rows,cols in buckets(size,s,j,1,depth-1):
                L=[x for x in Xs if compress(x,W) in rows]
                R=[y for y in assigned if compress(y,W) in cols]
                if L and R: result.append(((s,)+color,L,R))
    return result

def cuts(k,i,j):
    X=masks(k,i); Y=masks(k,j)
    t=max(i,min(k-j,(k+i-j)//2))
    return [((),[x for x in X if x&w==x],[y for y in Y if not y&w]) for w in masks(k,t)]

def pressure(rects):
    # For this tiny demo we price each type as one color to select the circuit.
    return (max(Counter(x for _,L,_ in rects for x in L).values()),
            max(Counter(y for _,_,R in rects for y in R).values()),len(rects))

def verify_block(k,rects,boolean):
    matrix=Counter((x,y) for _,L,R in rects for x in L for y in R)
    assert all((v>0 if boolean else v==1) and x&y==0 for (x,y),v in matrix.items())
    assert len(matrix)==3**k

@lru_cache(None)
def block(k,tick,boolean):
    assert 0<=tick<=8
    rects=[]
    for i in range(k+1):
        for j in range(k-i+1):
            X=masks(k,i); Y=masks(k,j)
            options=[stars(X,Y,z) for z in [0,1]]
            options.extend(buckets(k,i,j,z,2) for z in [0,1])
            if boolean: options=[cuts(k,i,j)] # deliberately allow overlaps
            def key(C):
                l,r,z=pressure(C)
                return l**tick*r**(8-tick)*z**4
            chosen=min(options,key=key)
            rects.extend([((i,j,col),L,R) for col,L,R in chosen])
    verify_block(k,rects,boolean)
    counts=defaultdict(lambda:[Counter(),Counter(),0])
    for col,L,R in rects:
        counts[col][0].update(L); counts[col][1].update(R); counts[col][2]+=1
    # Log upper bounds in units of 1/8, exact via integer powers.
    prices={c:tuple((u**8-1).bit_length() for u in (max(l.values()),max(r.values()),z))
            for c,(l,r,z) in counts.items()}
    table=[defaultdict(list),defaultdict(list)]
    for g,(c,L,R) in enumerate(rects):
        for side,S in enumerate((L,R)):
            for x in S: table[side][x].append((g,c))
    return table,prices

def forward(V,d,k,side,boolean=False,stats=None):
    m=(d+k-1)//k
    assert k>0 and all(0<=x<1<<d for x in V)
    D=Counter((4,(),x) for x in V)
    den=max(1,8*k*isqrt(m+1))
    if stats is not None: stats.append((len(V),len(D)))
    for _ in range(m):
        new=Counter(); raw=0
        for (tick,prefix,x),weight in D.items():
            table,prices=block(k,tick,boolean)
            for g,c in table[side][x&((1<<k)-1)]:
                dl,dr,_=prices[c]
                # Quantized update is only a circuit selector for these finite tests.
                # The asymptotic proof uses the exact projected iterate.
                t=min(8,max(0,tick+round_div(8*(dl-dr),den)))
                out=(t,prefix+(g,),x>>k)
                raw+=1
                if boolean: new[out]=1
                else: new[out]+=weight
        D=new
        if stats is not None: stats.append((raw,len(D)))
    assert all(x==0 for tick,prefix,x in D)
    return D

def round_div(a,b): return (2*a+b)//(2*b)

def join(L,R,boolean):
    if boolean: return any(g in R for g in L)
    return sum(w*R[g] for g,w in L.items())

def evaluate(X,Y,d,k,boolean=False):
    return join(forward(X,d,k,0,boolean),forward(Y,d,k,1,boolean),boolean)

def brute(X,Y): return sum(not(x&y) for x in X for y in Y)

def test_family(sets,d,k):
    for boolean in [False,True]:
        L=[forward(X,d,k,0,boolean) for X in sets]
        R=[forward(Y,d,k,1,boolean) for Y in sets]
        for i,X in enumerate(sets):
            for j,Y in enumerate(sets):
                v=brute(X,Y)
                assert join(L[i],R[j],boolean)==(bool(v) if boolean else v)
    return len(sets)**2

def main():
    assert __debug__
    n=0
    for k,t,b in product(range(1,6),range(9),[False,True]):
        block(k,t,b); n+=1
    print('verified exact block tables',n,'through k=5, nine selector values, both semantics')
    for k in [2,3,4]:
        total=0
        for d in range(1,8):
            total+=test_family([(x,) for x in range(1<<d)],d,k)
        print('k',k,'singleton ordered pairs across d=1..7 per mode',total)
    sets=[tuple(i for i in range(8) if (s>>i)&1) for s in range(256)]
    print('d=3 all ordered subset pairs per mode, k=2',test_family(sets,3,2))
    for k in [2,3]:
        sets=list(combinations_with_replacement(range(16),2))
        print('d=4 all size-2 multiset pairs per mode, k',k,test_family(sets,4,k))
    d=10; n=1<<d
    odd=[x for x in range(n) if x&1]
    sets=[[],list(range(n)),[0]*109,[n-1]*71,odd,odd[:-1]+[0],
          masks(d,3),masks(d,7),list(range(32))*15,[x<<5 for x in range(32)]*12,
          [n-1]*39+[3],[n-1]*79+[n-4]]
    assert brute(sets[-2],sets[-1])==1
    for k in [3,4]:
        print('adversarial pairs per mode d=10 k',k,test_family(sets,d,k))
    st=[]
    forward(list(range(1024)),10,4,0,False,st)
    print('all 1024 masks d=10,k=4 left counts (expanded,coalesced) starting with input',st)
    assert any(before>after for before,after in st[1:])
    # Verify all legal levels really partition for an independent generator.
    n=0
    for k in range(1,7):
        for depth,side in product(range(4),[0,1]):
            gates=[g for i in range(k+1) for j in range(k-i+1) for g in buckets(k,i,j,side,depth)]
            verify_block(k,gates,False); n+=1
    print('verified bucket partitions',n,'through k=6 and depth=3')
    print('PASS')
if __name__=='__main__': main()
