"""End-to-end tests of the compiler, the state update, merging and the final join."""
from fractions import Fraction as Q
from itertools import combinations_with_replacement, product
from ov import Evaluator, choose, compile_net, dense, merge, plan


def exercise(e, d, left, right):
    answer = sum((x & y)==0 for x in left for y in right)
    expected = bool(answer) if e.decision else answer
    actual = e.run(left,right,d)
    assert type(actual) is type(expected) and actual == expected


def figure():
    block = ((((0,1,2,3),(0,)),((1,),(2,))),
             (((0,),(1,2,3)),((2,),(1,))))
    for x,y in product(range(4),repeat=2):
        assert sum(x in a and y in b for z in block for a,b in z) == (x&y==0)
    for J in range(2,10):
        e = Evaluator(2,J,{i:block for i in range(J+1)})
        suffix = 5
        rows = merge(e.advance([( ((),(suffix<<2)|v,e.scale//2),w)
                                for v,w in [(0,2),(1,3)]],0),False)
        states = {(p[0][1],p[0][2]):(s,w,Q(t,e.scale)) for (p,s,t),w in rows}
        plus = Q(1,2)+Q(1,2*J)
        minus = Q(1,2)-Q(1,2*J)
        assert states == {(0,0):(suffix,5,plus),(0,1):(suffix,3,plus),(1,0):(suffix,2,minus)}
        # Walk repeated branches to both clipping boundaries.
        for gate, target in (((0,0),e.scale),((1,0),0)):
            r = (((),0,e.scale//2),1)
            for _ in range(J+2):
                r = next(a for a in e.advance([r],0) if a[0][0][-1][1:] == gate)
            assert r[0][2] == target
    print("Figure 1 counts, next tilts and both clipping boundaries J=2..9 PASS")


def check():
    figure()
    for decision in [False,True]:
        theta = Q('0.3034' if decision else '0.3655')
        # Exercise the unreduced decimal prices in the manuscript.
        e = Evaluator(2,3,compile_net(2,theta,3,decision),decision)
        total = 0
        for d in range(6):
            for x,y in product(range(1<<d),repeat=2):
                exercise(e,d,[x],[y])
                total += 1
        assert total == 1365
        multisets = list(combinations_with_replacement(range(8),2))
        for left,right in product(multisets,repeat=2):
            exercise(e,3,left,right)
        for k in (2,3,4):
            e = Evaluator(k,4,compile_net(k,Q(1,3),4,decision),decision)
            d = 7
            cases = [[], [0], [127], [127]*30, [0]*50, [1,1,7], list(range(128)),
                     [1,2,4,8,16,32,64], [127 ^ (1<<i) for i in range(d)]]
            for left,right in product(cases,repeat=2):
                exercise(e,d,left,right)
        e = Evaluator(7,2,compile_net(7,Q(1,3),2,decision,m=1),decision)
        exercise(e,10,[7,7,511,131,435,39],[56,56,56,28,512,242])
        print("decision" if decision else "counting", total, "singleton pairs,", len(multisets)**2,
              "multiset pairs,",3*len(cases)**2,"adversarial pairs and K=7 recursion PASS")
        # Include both the dense and the prefix outcomes of price selection.
        outcomes = set()
        for d,n in ((1,40),(21,2)):
            j,net = choose(n,d,6,3,decision)
            x,y = [1]*n,[0]*n
            outcomes.add(net is None)
            if net is None:
                assert j==3 and dense(x,y,d,decision)==(True if decision else n*n)
            else:
                exercise(Evaluator(6,3,net,decision),d,x,y)
        assert outcomes=={False,True}
    assert plan(Q(1,10)) == dict(J=100,K=6922240000,startup_exponent=346112000000)
    assert plan(Q("1e-9"))["K"] == 65536 * 10**22
    assert plan(Q("2e-7"))["K"] == 1048576 * 10**16
    print("Integer choice, dense endpoint and three sufficient sizes PASS")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O.")
    check()
