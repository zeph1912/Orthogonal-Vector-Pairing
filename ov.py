"""Exact evaluation on small blocks. See README.md for the input format."""
import argparse
import json
import sys
from fractions import Fraction as Q
from itertools import groupby
from operator import itemgetter
from compile.construct import block_size, compile_net, degrees, price8


def merge(rows, decision):
    """Return sorted ((address, suffix, scaled tilt), multiplicity) records."""
    out = []
    for key, group in groupby(sorted(rows, key=itemgetter(0)), itemgetter(0)):
        out.append((key, 1 if decision else sum(w for _, w in group)))
    return out


class Evaluator:
    def __init__(self, k, grid, tables, decision=False):
        self.k, self.grid, self.decision = k, grid, decision
        self.scale = 2*k*grid**2
        self.incidence = []
        for i in range(grid+1):
            by_side = [[[] for _ in range(1 << k)] for _ in (0,1)]
            for z, color in enumerate(tables[i]):
                dl, dr, _ = degrees(color)
                # ceil(grid*log2(D)) = bit_length(D**grid-1), including D=1.
                change = 2*((dl**grid-1).bit_length() - (dr**grid-1).bit_length())
                for idx, gate in enumerate(color):
                    for side in (0,1):
                        for mask in gate[side]:
                            by_side[side][mask].append(((i,z,idx), change))
            self.incidence.append(by_side)

    def advance(self, rows, side):
        k, grid, scale = self.k, self.grid, self.scale
        for (prefix, suffix, state), weight in rows:
            i = (2*state*grid + scale)//(2*scale)
            for gate, change in self.incidence[i][side][suffix & ((1 << k)-1)]:
                nxt = min(scale, max(0, state + change))
                yield (prefix + (gate,), suffix >> k, nxt), weight

    def side(self, values, d, side):
        rows = merge(((((), x, self.scale//2), 1) for x in values), self.decision)
        for _ in range(0, d, self.k):
            rows = merge(self.advance(rows, side), self.decision)
        return rows

    def run(self, left, right, d):
        a = self.side(left,d,0)
        b = self.side(right,d,1)
        i = j = count = 0
        while i < len(a) and j < len(b):
            if a[i][0] < b[j][0]:
                i += 1
            elif b[j][0] < a[i][0]:
                j += 1
            else:
                if self.decision:
                    return True
                count += a[i][1]*b[j][1]
                i += 1
                j += 1
        return False if self.decision else count


def dense(left, right, d, decision):
    size = 1 << d
    f = [0]*size
    for y in right:
        f[y] += 1
    for bit in range(d):
        v = 1 << bit
        for y in range(size):
            if y & v:
                f[y] += f[y ^ v]
    ans = sum(f[(size-1)^x] for x in left)
    return bool(ans) if decision else ans


def choose(n, d, k, grid, decision):
    """Minimize the integer objective of Section 7, on a user-sized block."""
    if k % grid:
        raise ValueError("--auto requires --block divisible by --grid")
    # The endpoint is the dense transform. Resolve ties in its favor.
    best = (Q(2**k)**(grid*d), grid, None)
    for j in range(1,grid):
        theta = Q(j, grid)
        net = compile_net(k,theta,grid,decision)
        width = max(Q(2**(k*j//grid)),
                    max(Q(price8(net[i],theta,Q(i,grid)), 8) for i in net))
        score = n**(k*(grid-j))*width**(grid*d)
        if score < best[0]:
            best = (score,j,net)
    return best[1:]


def plan(delta):
    if not 0 < delta <= 1:
        raise ValueError("slack must be in (0,1]")
    grid = -(-10//delta)
    k = block_size(Q(1,grid))
    return dict(J=grid, K=k, startup_exponent=k*grid//2)


def main():
    ap = argparse.ArgumentParser(description=__doc__, epilog="Tables grow exponentially. Use --plan for large sizes.")
    ap.add_argument("--decision", action="store_true", help="return true or false")
    ap.add_argument("--block", type=int, default=2, help="block length K (default 2)")
    ap.add_argument("--grid", type=int, default=4, help="tilt denominator J (default 4)")
    goal = ap.add_mutually_exclusive_group()
    goal.add_argument("--price", type=Q, default=Q(1,3), help="fixed price, e.g. 0.3655")
    goal.add_argument("--auto", action="store_true", help="compare all j/J and the dense transform")
    goal.add_argument("--plan", type=Q, metavar="DELTA", help="print sufficient sizes without constructing tables")
    args = ap.parse_args()
    k, grid = args.block, args.grid
    if not __debug__:
        ap.error("Run without -O.")
    try:
        if args.plan is not None:
            print(json.dumps(plan(args.plan)))
            return
        if k < 1 or grid < 2 or not 0 < args.price < 1:
            ap.error("Use positive K, J >= 2 and price strictly between 0 and 1.")
        obj = json.load(sys.stdin)
        d, left, right = obj["d"], obj["left"], obj["right"]
        if type(d) is not int or d < 0:
            ap.error("d must be a nonnegative integer")
        for values in (left, right):
            if not isinstance(values, list) or not all(
                    type(x) is int and x >= 0 and x.bit_length() <= d for x in values):
                ap.error("each list must contain d-bit nonnegative integers")
        if args.auto:
            j, net = choose(max(len(left), len(right),1), d,k,grid,args.decision)
            print("chosen price", Q(j,grid), file=sys.stderr)
        else:
            net = compile_net(k,args.price,grid,args.decision)
        if net is None:
            answer = dense(left,right,d,args.decision)
        else:
            answer = Evaluator(k,grid,net,args.decision).run(left,right,d)
        print(json.dumps(answer))
    except (KeyError, ValueError, TypeError) as err:
        ap.error(str(err))


if __name__ == "__main__":
    main()
