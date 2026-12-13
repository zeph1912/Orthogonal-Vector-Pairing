"""Standard-library exact lower checks for the decision comparison formula.
Run python3 decision-comparison.py. Values printed are rounded down.
"""
from compare import Q, add, sub, mul, I, entropy, show

# c, diagonal input weight and downward-closure layer in millionths
rows=[
('1.05',491076,485038),('1.1',478088,464848),('1.2',445875,418736),
('1.25',428262,395178),('1.26',424702,390531),('1.3',410473,372311),
('1.35',392951,350582),('1.4',375997,330234),('1.45',359797,311359),
('1.5',344449,293953),('1.55',333333,280305),('1.6',333333,274851),
('5/3',333333,267820),('1.7',333333,264408),('1.75',333333,259421),
('1.8',333333,254586),('1.9',333333,245363),('2',333333,236707),
('2.1',333333,228582),('2.15',333333,224707)]
print("c       s*10^6  u*10^6   1+c ell(s) c h(u)     1+c s h(u/s)    minimum")
for cs,S,U in rows:
    c,s,u=Q(cs),Q(S,10**6),Q(U,10**6)
    assert 0<u<s<Q(1,2)
    ell=add(sub(2*s,entropy(s)),mul(Q(1,2),entropy(2*s)))
    costs=[add(1,mul(c,ell)),mul(c,entropy(u)),add(1,mul(c*s,entropy(u/s)))]
    assert max(hi-lo for lo,hi in costs)<Q(1,10**23)
    low=min(lo for lo,hi in costs)
    if cs=='1.5': assert low>Q('1.31065')
    if cs=='2': assert low>Q('1.41503')
    assert 1<low<=min(2,c)
    print(f"{cs:<7}  {S:6}  {U:6}   {show(costs[0])}  {show(costs[1])}  {show(costs[2])}       {show(low)}")
