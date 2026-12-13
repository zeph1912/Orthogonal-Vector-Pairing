"""Replay exact calculations and compare them with the archived outputs."""
from pathlib import Path
from subprocess import run
import argparse
import difflib
import json
import os
import re
import sys

HERE = Path(__file__).resolve().parent
STDLIB = [
    ("test_ov", "results/evaluator"),
    ("compile/check", "compile/check"),
    ("prefix/alman_li", "prefix/alman_li"),
    ("prefix/roots", "prefix/roots"),
    ("prefix/decision", "prefix/decision"),
    ("review/compare", "review/comparison"),
    ("review/decision-comparison", "review/decision-comparison"),
    ("barrier/endpoint", "barrier/endpoint"),
    ("barrier/convexity", "barrier/convexity"),
    ("prefix/execute", "prefix/execute"),
]
EXTRA = [("barrier/widthcheck", "barrier/widthchecks"),
         ("barrier/check", "barrier/checks"),
         ("prefix/transfer_check", "prefix/transfer_check")]


def check_text(name, actual, expected):
    if actual != expected:
        diff = difflib.unified_diff(expected.splitlines(),actual.splitlines(),
                                    fromfile="archived",tofile="new",lineterm="")
        raise RuntimeError(name + " output differed\n" + "\n".join(diff))
    print(name, "PASS", flush=True)


def python_tests(cases):
    for script,out in cases:
        got = run([sys.executable, "-B", script+".py"], cwd=HERE, check=True,
                  text=True, stdout=-1).stdout
        expected = (HERE/(out+".txt")).read_text()
        if script in {"barrier/widthcheck", "barrier/check"}:
            print("Environment",got.splitlines()[0],flush=True)
            got, expected = (x.partition("\n")[2] for x in (got,expected))
        check_text(script+".py", got, expected)


def cli():
    run([sys.executable,"-B","print_table.py"], cwd=HERE, check=True)
    for flags,result in [([],4),(["--decision"],True),(["--auto","--grid","2"],4)]:
        r = run([sys.executable,"-B","ov.py"]+flags, cwd=HERE,
                input=(HERE/"example.json").read_text(),check=True,text=True,
                stdout=-1,stderr=-1)
        check_text(" ".join(["ov.py"]+flags),r.stdout,json.dumps(result)+"\n")
    r = run([sys.executable,"-B","ov.py"],cwd=HERE,text=True,stdout=-1,stderr=-1,
            input='{"d":1,"left":[2],"right":[0]}')
    if r.returncode == 0 or "d-bit" not in r.stderr:
        raise RuntimeError("invalid input mask was not rejected")
    print("invalid mask rejected PASS")


def lean():
    exe = os.environ.get("LEAN", "lean")
    version = run([exe, "--version"],cwd=HERE,check=True,stdout=-1,text=True).stdout
    print(version.strip(),flush=True)
    if "version 4.16.0," not in version:
        raise RuntimeError("Select Lean 4.16.0 as specified in lean-toolchain.")
    for name in ["Merge","Balance","Size","Numerics"]:
        path = Path("lean")/(name+".lean")
        code = (HERE/path).read_text()
        if re.search(r"\b(sorry|admit|native_decide|axiom)\b",code):
            raise RuntimeError("unexpected proof shortcut in "+str(path))
        result = run([exe,"-DwarningAsError=true",str(path)],cwd=HERE,text=True,stdout=-1)
        if result.returncode:
            sys.exit(result.stdout + "Lean failed on "+str(path))
        check_text(str(path), result.stdout, (HERE/"results"/(name+".txt")).read_text())


def hashes():
    import hashlib
    for line in (HERE/"SHA256SUMS").read_text().splitlines():
        value,name = line.split("  ",1)
        if hashlib.sha256((HERE/name).read_bytes()).hexdigest() != value:
            sys.exit("checksum mismatch: "+name)
    print("SHA256SUMS PASS")


if __name__ == "__main__":
    if not __debug__:
        sys.exit("Run without -O.")
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("suite", nargs="?",default="check",
                    choices=("check","python","lean","symbolic","hashes","all"))
    suite = ap.parse_args().suite
    if suite in ("hashes","all"):
        hashes()
    if suite in ("python","check","all"):
        cli()
        python_tests(STDLIB)
    if suite in ("lean","check","all"):
        lean()
    if suite in ("symbolic","all"):
        python_tests(EXTRA)
