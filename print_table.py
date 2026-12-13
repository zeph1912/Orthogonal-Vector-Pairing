"""Recompute the display table and the four macros used in the text."""
from fractions import Fraction as Q
import json
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT / "prefix"))
import decision
import roots

def generate():
    records = json.loads(roots.PATH.read_text())
    counting = {r["c"]: r for r in records if r["c"]}
    costs = json.loads(decision.PATH.read_text())
    tc0, ec0 = roots.check(records[0])
    assert tc0 == 0
    ed0 = decision.bounds(Q(0))
    def fields(c, t, e, old):
        high = roots.fmt(1-t+c*e[1], 6, True)
        low = roots.fmt(min(c, 1+c*old[0]), 6)
        assert 0 < t < 1 and Q(high) < Q(low)
        assert Q(roots.fmt(t, 4)) == t
        return [low, roots.fmt(t, 4), high]
    body = [r"\begin{tabular}{@{}r rrr rrr@{}}", r"\toprule",
            r"& \multicolumn{3}{c}{Exact counting} & \multicolumn{3}{c}{Decision}\\",
            r"\cmidrule(lr){2-4}\cmidrule(l){5-7}",
            r"$c$ & Endpoints & $\theta$ & Upper bound & Endpoints & $\theta$ & Upper bound\\",
            r"\midrule"]
    names = ["priceCount","countPower","priceDec","decPower"]
    for key in ("1.25", "1.35", "1.5", "1.75", "2"):
        c = Q(key)
        tc, ec = roots.check(counting[key])
        td = Q(costs[key])
        ed = decision.bounds(td)
        left, right = fields(c,tc,ec,ec0), fields(c,td,ed,ed0)
        if c == Q(3,2):
            assert ec[1] < Q("0.4750753305") and ed[1] < Q("0.3772530683")
            macros = "".join("\\newcommand{\\" + n + "}{" + v + "}\n"
                             for n,v in zip(names,left[1:]+right[1:]))
            for label,t in (("countNumerator",tc), ("decNumerator",td)):
                macros += "\\newcommand{\\" + label + "}{" + str(int(10000*t)) + "}\n"
            left[1:], right[1:] = (["\\"+n for n in names[:2]], ["\\"+n for n in names[2:]])
        body.append(" & ".join([roots.fmt(c,2)] + left + right) + r"\\")
    return {"rates.tex":macros, "table.tex":"\n".join(body+[r"\bottomrule",r"\end{tabular}",""])}

if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O.")
    if sys.argv[1:] not in ([], ["--write"]):
        sys.exit("Usage: python3 print_table.py [--write]")
    for name, content in generate().items():
        dest = ROOT/"generated"/name
        if sys.argv[1:]:
            dest.write_text(content)
        assert dest.read_text() == content, name
        print(name, "verified")
