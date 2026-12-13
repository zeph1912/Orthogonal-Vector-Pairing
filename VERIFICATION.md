# Verification record

The reference run on December 12, 2026 used CPython 3.12.16, Lean 4.16.0 for Linux x86-64 (commit 128a1e6b0a82), and SymPy 1.14.0 for the optional algebra checks. The proof files import Std and have no dependency on Mathlib. The SHA-256 of the upstream `lean-4.16.0-linux.tar.zst` archive used for this run was `cdd31f1064783fff163be53e285722102f16767e65e6fb7f7cb1c232514e0c3a`. The archive contains no third-party binaries.

## Replay

Run `make all` at the top level to verify the file manifest, recompute the examples and table, run the test suites and compare the transcripts. Individual formal checks can be run from the same directory.

```sh
lean --version
lean -DwarningAsError=true lean/Merge.lean
lean -DwarningAsError=true lean/Balance.lean
lean -DwarningAsError=true lean/Size.lean
lean -DwarningAsError=true lean/Numerics.lean
```

The corresponding files in `results/` record the output of `#print axioms`. The named numerical statements use no axioms. For the remaining printed statements the listed dependencies are drawn from Lean's standard `propext`, `Classical.choice` and `Quot.sound`. No file declares an axiom or uses an admitted proof or native decision procedure.

## From the proofs to the algorithm

1. In `PrefixOV.counting` and `PrefixOV.decision`, the state at the current node supplies a list of gates. A gate contains a left predicate, a right predicate and the next state. The input alphabet and depth are arbitrary. The recursive call at a gate fixes the entire prefix, so it merges equal suffixes within that call. `Local` requires the number of gates accepting a block pair to equal its indicator for counting, or to have the same positivity for decision. `counting_two` and `decision_two` discharge this condition for two concrete policies. `counter_bound` bounds a counter by the input length.
2. `owned_entry` computes the number of meetings after pulling gates back under two maps and restricting each right mask to its owner. The bucket identifiers must be distinct. `owned_local` proves the counting hypothesis if every right mask has an owner and the child test agrees with the parent relation on all projected pairs assigned to that owner. `mask_restriction` proves the bitwise identity for restricting a mask to coordinates containing the right mask. The correspondence between integer masks, compressed coordinates and the actual Python tables is tested separately.
3. `OV.Balance.record_bound` takes an emission bound at each round and an encoding of distinct keys into a product of finite ranges. It bounds the key count to power u+v by the product of the degree bound to power u and the address bound to power v. For positive u+v, use θ = v/(u+v). `weighted_paths` takes a local bound on sums of outgoing weights at every node and a list of arithmetic and order laws. `weighted_paths_nat` gives the natural-number instance.
4. `queried_regret` uses integer states scaled by a common denominator M. With M = 2KJ², each increment is twice the difference of the ceiling log numerators. One can take S = M/J and G = 3M/J for the query and increment bounds. Dividing the inequality by 2M²/J yields J/2 + 15j/(2J) after j rounds. Rounding the local logs adds at most j/J. The scaled version of the latter inequality is `rounded_charge`. The paper explains the passage to real logarithms.
5. `OV.Size.sufficient` checks the integer estimate for any M > 1 with 64q ≤ Mp. For a positive allowance p/q this includes M = ⌈64q/p⌉. The call to this estimate assumes the error term of Theorem 5.1. `count_parameters` and `decision_parameters` verify the example sizes and strict margins after adding the indicated slack.
6. `OV.Numerics.tableCount` and `tableDecision` check integer inequalities for each of five prices per task. The definitions perform arithmetic on numerator-denominator pairs with natural subtraction. Appendix C gives the order of the nonnegative differences, the exact series and logarithmic bounds, and the monotonicity that makes a one-sided witness sufficient. The kernel checks the actual integer comparisons. The file does not define real integrals or take derivatives.

## Finite checks

| Program | Coverage |
| --- | --- |
| `test_ov.py` | Counts and next tilts in Figure 1 for J from 2 to 9, repeated steps to both clipping boundaries, and per mode 1,365 ordered singleton pairs in dimensions 0 through 5, 1,296 ordered pairs of size-two multisets in dimension 3, 243 adversarial cases and one seven-bit recursive example. The tests also exercise both outcomes of automatic price selection and three sufficient sizes. |
| `compile/check.py` | Exact support and, in counting mode, uniqueness for 90 compiled blocks through eight coordinates and 504 one-sided steps through six. Two larger layers use probabilities 40/63 and 44/63. The constructor selects 4 of 210 buckets and 22 of 462 cuts, respectively. |
| `prefix/execute.py` | Alternate block generator and join. Per mode it tests all 65,536 ordered subset pairs in dimension 3, all 18,496 ordered pairs of size-two multisets in dimension 4 at each of two block lengths, and the other cases listed in `prefix/execute.txt`. |
| `prefix/roots.py`, `prefix/decision.py` | 43 rational counting brackets and 23 decision evaluations. Only the optional proposal routines use floating point. The table reads the checked JSON witnesses. |
| `barrier/endpoint.py`, `barrier/convexity.py` | Rational root bracket, endpoint derivative and reciprocal. The separate interval sweep covers 128 cells using 164 terms. It is redundant for the analytic convexity proof. |
| `review/compare.py`, `review/decision-comparison.py` | Lower witnesses for the diagonal comparison expressions, using rational enclosures for the elementary functions. |
| `prefix/alman_li.py` | Every entry of a two-bit partition and its product with the transpose, log-degree polynomials and first-success histories with up to eight trials. |
| Optional SymPy checks | Selected derivatives and identities in the counting recurrence, integral and projection formulas, and finite families of rational test points. `verify.py` lists the exact script and transcript pairs. |

The finite tests do not evaluate a large enough block to witness the asymptotic exponents directly. Their purpose is to check the construction and evaluator on inputs where the entire disjointness relation or the exact answer can be computed separately.

## Source versions

The baseline calculations use Alman and Li, arXiv:2509.14489v1, Corollary 6.3, Section 7 and Appendix C. The counting comparison uses Ye, arXiv:2612.05835v1, Section 7, including Theorem 7.7 and Proposition 7.12. The earlier signed construction is in Ye, arXiv:2603.15565v2. The comparison by weight uses the trimmed transform of Björklund, Husfeldt, Kaski and Koivisto, arXiv:0904.3093v1, Theorem 1. For the block-label formulation see Nederlof and Węgrzycki, arXiv:2010.08576v2, Lemma 6.5 and Algorithm 4. The large-dimension comparison uses Chan and Williams, *Deterministic APSP, Orthogonal Vectors, and More*, full version, Theorem 1.3. These references identify the statements used. This release does not replay external proof repositories.
