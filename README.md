# Deterministic Algorithms for Orthogonal Vectors via a Tradeoff Between Gate Count and Degree

**Authors**

- Zhihao Yao (NJIT)
- Zhiwen Wang (NJIT)
- Sichao Liu (Independent Researcher)

December 12, 2026

**Paper:** [arXiv:2612.21252](https://arxiv.org/abs/2612.21252)

Given two lists of bit vectors, how many pairs have no 1 in a common position? Each vector can be sent to several gates for the first block of bits. If two vectors reach the same gate and have the same remaining bits, their continuations agree. The evaluator replaces the two records by one and adds their multiplicities. For the decision problem it can discard the multiplicity.

This changes how we choose the gates. We bound the number of records both by the number of extensions of the input and by the number of possible gate prefixes and suffixes. The price θ interpolates between these bounds. A second parameter, the tilt, changes along a path to balance the two lists.

For two lists of length N and dimension ⌈1.5 log₂ N⌉, the paper gives deterministic time bounds of O(N^1.347113) for counting and O(N^1.262480) for decision. They hold asymptotically. The sufficient blocks are very large, and the savings depend on the dimension. The question of a fixed positive saving in the exponent for every fixed multiplier of log₂ N remains open.

## Run a small instance

Use Python 3.10 or later, with assertions enabled. No package installation is needed for the evaluator or the numerical certificates.

```sh
python3 -B ov.py < example.json
python3 -B ov.py --decision < example.json
```

The answers are `4` and `true`. The first list contains two copies of 1. Each is disjoint from both 2 and 4. The JSON input has fields `d`, `left` and `right`. The masks are integers between 0 and 2^d − 1. The evaluator reads the low bits first and pads the last block with zeros. It also accepts unequal or empty lists.

```sh
python3 -B ov.py --block 4 --grid 4 --price 0.3655 < example.json
python3 -B ov.py --decision --block 4 --grid 4 --price 0.3034 < example.json
python3 -B ov.py --block 6 --grid 3 --auto < example.json
python3 -B ov.py --plan 0.1
```

The first two commands choose the price and the block size explicitly. The third compares the grid prices and the dense transform by the integer test in Section 7. In this mode the grid denominator must divide the block length. The last command prints sufficient parameters for an overall fixed-price slack of 0.1 bits per coordinate. It constructs no tables.

Use small blocks for experiments. The constructor enumerates masks and materializes rectangle incidences. Section 7 applies the bound in Appendix B to give sufficient lengths of 6.5536 × 10^26 and 1.048576 × 10^22 bits at the two headline prices with slacks 10^−9 and 2 × 10^−7. To check these numbers run `python3 -B ov.py --plan 1e-9` and `python3 -B ov.py --plan 2e-7`. The executable leaves the choice of block size to the caller.

## Reproduce the checks

```sh
make hashes
make python
make lean
```

`make check` runs the Python and Lean suites. The proof files import only Lean's standard library. Use Lean 4.16.0. With elan installed, the pin in `lean-toolchain` selects the release. A standalone Lean 4.16.0 binary on PATH works as well. The optional symbolic checks use SymPy 1.14.0.

```sh
python3 -m pip install -r requirements-symbolic.txt
make symbolic
make all
```

The last command runs all suites, including the checksum test. With the dependencies installed the checks run offline. Without Make, use `python3 -B verify.py all`, or replace `all` by one of `hashes`, `python`, `lean`, `check` or `symbolic`. The verifier checks the programs' output against the archived results. It ignores the environment line in two SymPy transcripts.

## Guide to the files

| Question | Where to look |
| --- | --- |
| How does an input travel through the gates? | `ov.py` constructs incidence lists, updates the tilt with integers, sorts and merges the records, then joins the final addresses. `test_ov.py` checks Figure 1 and compares answers with a direct scan. |
| How are the blocks built? | `compile/construct.py` uses conditional expectations, assigns each column to a unique owner for counting, and rounds each color cost by integer roots. `compile/check.py` checks 90 blocks and 504 individual steps. |
| Do the numbers in Table 1 follow from the rate formulas? | `prefix/roots.py` and `prefix/decision.py` check the rational witnesses in the two JSON files. `make table` recomputes and compares both LaTeX fragments in `generated/`. The optional `--generate` flag on the two search scripts proposes new witnesses using floating point and rewrites the JSON files. It is unnecessary for verification. |
| Where do the dimension cutoffs come from? | `barrier/endpoint.py` encloses the counting derivative at zero. `barrier/convexity.py` gives a second check by interval arithmetic. Appendix C proves convexity analytically. |
| Which earlier bounds are compared? | `prefix/alman_li.py` checks the two-bit partition and its tensor with its transpose. The `review/` programs evaluate witnesses for the two comparison formulas in Section 8.1. They give no lower bound on other algorithms. |
| What else is exercised? | `prefix/execute.py` uses a separate small-block construction and checks every pair of subsets of the three-bit cube. `barrier/widthcheck.py`, `barrier/check.py` and `prefix/transfer_check.py` give supplementary symbolic and finite checks. |

## Scope of the Lean proofs

* `Merge.lean` proves preservation of counts and of positivity for arbitrary block depth, lists with repetitions and state-dependent policies satisfying the local partition or cover property. It proves the local property for concrete two-bit policies. It also bounds the mass along a fixed path and proves that the unique-owner step preserves a correct child test.
* `Balance.lean` proves cardinality bounds for records under explicit emission and key hypotheses, their integer interpolation, the projected update inequality, rounding bounds and the sum over a weighted tree.
* `Size.lean` derives sufficient integer parameters from the stated finite-block error term and checks the worked examples.
* `Numerics.lean` verifies the integer inequalities behind the ten upper bounds, the two example rates and both cutoff enclosures by kernel reduction.

The interpretation of the series, the continuous recurrence, its discretization and the full time analysis remain mathematical proofs in the paper. The Python program has no formal refinement proof. See `VERIFICATION.md` for precise assumptions and commands. The code, certificates and documentation in this archive are distributed under the MIT license.

## How to cite

If you use this work, please cite the paper:

```bibtex
@misc{yao2026orthogonalvectors,
  author        = {Yao, Zhihao and Wang, Zhiwen and Liu, Sichao},
  title         = {Deterministic Algorithms for {Orthogonal Vectors} via a Tradeoff Between Gate Count and Degree},
  year          = {2026},
  eprint        = {2612.21252},
  archivePrefix = {arXiv},
  primaryClass  = {cs.DS},
  url           = {https://arxiv.org/abs/2612.21252}
}
```
