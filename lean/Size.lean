import Std

/-!
Explicit size in Theorem 5.1. This file concerns the arithmetic after the
finite-block estimate. For K > 0, ceilLog2 (K+1) is K.log2 + 1.
For a rational local allowance p/q, M can be any integer at least 64q/p.
-/
namespace OV.Size

def ceilLog2 (n : Nat) := (n-1).log2 + 1
def side (M : Nat) := M * ceilLog2 M
def block (M : Nat) := side M ^ 2

theorem log_bounds {n : Nat} (hn : 1 < n) :
    2 ^ ((ceilLog2 n) - 1) < n ∧ n ≤ 2 ^ ceilLog2 n := by
  have h₀ := Nat.log2_self_le (n := n-1) (by omega)
  have h₁ := Nat.lt_log2_self (n := n-1)
  unfold ceilLog2
  simp only [Nat.add_sub_cancel]
  omega

theorem block_positive {M : Nat} (h : 1 < M) : 0 < block M := by
  have pos : 0 < side M := Nat.mul_pos (by omega) (Nat.succ_pos _)
  exact Nat.pow_pos pos

theorem length_estimate {M : Nat} (h : 1 < M) :
    10 * ceilLog2 (block M + 1) + 8 ≤ 64 * ceilLog2 M := by
  let L := ceilLog2 M
  have hl : 1 ≤ L := Nat.succ_pos _
  have hM : M ≤ 2 ^ L := (log_bounds h).2
  have hm : M * L < 2 ^ (L + L) := by
    rw [Nat.pow_add]
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right L hM)
      (Nat.mul_lt_mul_of_pos_left (Nat.lt_two_pow_self) (Nat.pow_pos (by decide)))
  have hk : block M < 2 ^ ((L + L) + (L + L)) := by
    unfold block side
    rw [Nat.pow_two, Nat.pow_add 2 (L+L)]
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.le_of_lt hm))
      (Nat.mul_lt_mul_of_pos_left hm (Nat.pow_pos (by decide)))
  have hlog := (Nat.log2_lt (Nat.ne_of_gt (block_positive h))).mpr hk
  change 10 * ((block M + 1 - 1).log2 + 1) + 8 ≤ 64 * L
  rw [Nat.add_sub_cancel]
  omega

/-- K = m^2. After multiplying by q, the total excess m(10 log + 8)
    is at most K times the local allowance p/q. -/
theorem sufficient {M p q : Nat} (h : 1 < M) (hξ : 64*q ≤ M*p) :
    side M * (10 * ceilLog2 (block M + 1) + 8) * q ≤ block M * p := by
  have a := Nat.mul_le_mul_right q (length_estimate h)
  have b := Nat.mul_le_mul_right (ceilLog2 M) hξ
  rw [Nat.mul_right_comm 64, block, Nat.pow_two] at a
  rw [Nat.mul_right_comm M] at b
  rw [Nat.mul_assoc, block, Nat.pow_two, Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (Nat.le_trans a b)

/-- The fixed-price instantiation with local allowance 1/J. -/
theorem local_allowance {J : Nat} (h : 0 < J) :
    let K := block (64*J)
    side (64*J) * (10 * ceilLog2 (K+1) + 8) * J ≤ K := by
  have claim := sufficient (M:=64*J) (p:=1) (q:=J) (by omega) (by omega)
  simpa only [Nat.mul_one] using claim

/-- The combined overhead (1 + 17/2)/J is strictly below p/q
    if p,q are positive and J is at least 10q/p. -/
theorem total_slack {p q J : Nat} (hq : 0 < q) (h : 10*q ≤ J*p) :
    19*q < 2*(J*p) := by omega

theorem evaluate_block {M l : Nat} (hM : 1 < M)
    (hl : 2^l < M) (hu : M ≤ 2^(l+1)) :
    block M = (M * (l+1))^2 := by
  have hn : M-1 ≠ 0 := by omega
  have lo : ¬ (M-1).log2 < l := fun h => by
    have hh := (Nat.log2_lt hn).mp h
    omega
  have hi : (M-1).log2 < l+1 := (Nat.log2_lt hn).mpr (by omega)
  have e : ceilLog2 M = l+1 := by unfold ceilLog2; omega
  unfold block side
  rw [e]

theorem worked_example : block (64*100) = 6922240000 :=
  evaluate_block (M:=64*100) (l:=12) (by decide) (by decide) (by decide)

/-- Fixed choices for the two headline bounds. The margin inequalities are
    in units of 10^(-10), before the polynomial factors are absorbed. -/
theorem count_parameters :
    block (64*10000000000) = 65536 * 10^22 ∧
    2 * 13471129970 + 3 * 10 < 2 * 13471130000 := by
  constructor
  · exact evaluate_block (M:=64*10000000000) (l:=39) (by decide) (by decide) (by decide)
  · decide +kernel

theorem decision_parameters :
    block (64*50000000) = 1048576 * 10^16 ∧
    2 * 12624796030 + 3 * 2000 < 2 * 12624800000 := by
  constructor
  · exact evaluate_block (M:=64*50000000) (l:=31) (by decide) (by decide) (by decide)
  · decide +kernel

#print axioms count_parameters
#print axioms decision_parameters
#print axioms log_bounds
#print axioms length_estimate
#print axioms sufficient
#print axioms local_allowance
#print axioms total_slack
#print axioms worked_example
end OV.Size
