import Std

/-!
# Projected tilts and the weighted color tree

Proofs for the prefix bound, using only the Lean standard library.

Multiply the tilts, comparator and increments by any positive common
denominator M.  In the application the increments are the rational numbers
η (l̄ᵢ - r̄ᵢ) and the initial tilt is 1/2.  Dividing the resulting integer
inequality by 2 M² η recovers the projected update estimate in the paper.
The list of increments is arbitrary.  In particular, any prefix of any
realized adaptive sequence is allowed.
-/

namespace OV.Balance

/-- Projection to [0,M] in the scaled coordinates. -/
def clip (M z : Int) : Int :=
  if z < 0 then 0 else if M < z then M else z

theorem clip_bounds {M : Int} (hM : 0 ≤ M) (z : Int) :
    0 ≤ clip M z ∧ clip M z ≤ M := by
  unfold clip
  split
  · omega
  split <;> omega

private theorem square_mono {a b : Int} (ha : 0 ≤ a) (hab : a ≤ b) :
    a*a ≤ b*b :=
  Int.mul_le_mul hab hab ha (Int.le_trans ha hab)

private theorem square_flip (x y : Int) : (x-y)*(x-y) = (y-x)*(y-x) := by
  have eq : x-y = -(y-x) := by omega
  rw [eq, Int.neg_mul_neg]

private theorem square_nonneg (x : Int) : 0 ≤ x*x := by
  by_cases hx : 0 ≤ x
  · exact Int.mul_nonneg hx hx
  · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)

/-- Projection cannot increase the squared distance to any feasible comparator. -/
theorem clip_distance {M T : Int} (ht : 0 ≤ T) (hT : T ≤ M) (z : Int) :
    (T - clip M z)*(T - clip M z) ≤ (T-z)*(T-z) := by
  unfold clip
  split
  · exact square_mono (by omega) (by omega)
  split
  · rw [square_flip T M, square_flip T z]
    exact square_mono (by omega) (by omega)
  · exact Int.le_refl _

private theorem expansion (d g : Int) :
    (d-g)*(d-g) + 2*(d*g) = d*d + g*g := by
  rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm g d]
  omega

/-- One projected step including its full terminal potential. -/
theorem step {M T : Int} (ht : 0 ≤ T) (hT : T ≤ M) (x g : Int) :
    2*((T-x)*g) + (T-clip M (x+g))*(T-clip M (x+g)) ≤
      (T-x)*(T-x) + g*g := by
  have proj := clip_distance ht hT (x+g)
  rw [← Int.sub_sub T x g] at proj
  have eq := expansion (T-x) g
  omega

/-- Sum of the comparator's advantages against the pre-update tilt. -/
def regret (M T x : Int) : List Int → Int
  | [] => 0
  | g :: gs => (T-x)*g + regret M T (clip M (x+g)) gs

def finalTilt (M x : Int) : List Int → Int
  | [] => x
  | g :: gs => finalTilt M (clip M (x+g)) gs

def energy (gs : List Int) : Int := (gs.map fun g => g*g).sum

/-- The telescoping estimate retains the nonnegative final square. -/
theorem potential {M T : Int} (ht : 0 ≤ T) (hT : T ≤ M)
    (x : Int) (gs : List Int) :
    2 * regret M T x gs + (T-finalTilt M x gs)*(T-finalTilt M x gs) ≤
      (T-x)*(T-x) + energy gs := by
  induction gs generalizing x with
  | nil =>
    simp [regret, finalTilt, energy]
  | cons g gs ih =>
    have hs := step ht hT x g
    have hi := ih (clip M (x+g))
    have ee : energy (g::gs) = g*g + energy gs := by
      simp [energy]
    rw [regret, finalTilt, ee]
    omega

theorem projected_regret {M T : Int} (ht : 0 ≤ T) (hT : T ≤ M)
    (x : Int) (gs : List Int) :
    2 * regret M T x gs ≤ (T-x)*(T-x) + energy gs := by
  have hp := potential ht hT x gs
  have hn := square_nonneg (T-finalTilt M x gs)
  omega

private theorem square_bound {x G : Int} (hx : -G ≤ x) (hX : x ≤ G) :
    x*x ≤ G*G := by
  by_cases h : 0 ≤ x
  · exact square_mono h hX
  · rw [← Int.neg_mul_neg x x]
    exact square_mono (by omega) (by omega)

private theorem energy_bound {G : Int} {gs : List Int}
    (hg : ∀ g ∈ gs, -G ≤ g ∧ g ≤ G) :
    energy gs ≤ (gs.length : Int) * (G*G) := by
  induction gs with
  | nil => simp [energy]
  | cons g gs ih =>
    have eg := hg g (by simp)
    have h := square_bound eg.1 eg.2
    have hi := ih (by
      intro w hw
      exact hg w (List.mem_cons_of_mem _ hw))
    have ee : energy (g::gs) = g*g + energy gs := by simp [energy]
    rw [ee, List.length_cons, Int.ofNat_add, Int.add_mul]
    simp only [Int.ofNat_one, Int.one_mul]
    omega

/-- A convenient bound when each scaled increment has absolute value at most G. -/
theorem bounded_regret {M T x G : Int} {gs : List Int}
    (ht : 0 ≤ T) (hT : T ≤ M) (hx : 0 ≤ x) (hX : x ≤ M)
    (hg : ∀ g ∈ gs, -G ≤ g ∧ g ≤ G) :
    2 * regret M T x gs ≤ M*M + (gs.length : Int) * (G*G) :=
  Int.le_trans (projected_regret ht hT x gs)
    (Int.add_le_add (square_bound (by omega) (by omega)) (energy_bound hg))

#print axioms projected_regret
#print axioms bounded_regret

/-!
## The finite net

A trace contains pairs (q,g) of queried tilt and signed increment. Both
entries are scaled by M. At each step the tilt q must lie in [0,M] and
differ by at most S from the projected internal state. No restriction is
placed on the dependence between queries and previous observations.
-/

def followsNet (M S x : Int) : List (Int × Int) → Prop
  | [] => True
  | (q,g) :: rest =>
    0 ≤ q ∧ q ≤ M ∧ -S ≤ x-q ∧ x-q ≤ S ∧ followsNet M S (clip M (x+g)) rest

def queriedRegret (T : Int) (trace : List (Int × Int)) : Int :=
  (trace.map (fun e => (T-e.1)*e.2)).sum

private theorem product_bound {a b A B : Int}
    (ha : -A ≤ a) (ha' : a ≤ A) (hb : -B ≤ b) (hb' : b ≤ B) :
    a*b ≤ A*B := by
  by_cases hn : 0 ≤ b
  · exact Int.mul_le_mul ha' hb' hn (by omega)
  · rw [← Int.neg_mul_neg a b]
    exact Int.mul_le_mul (by omega) (by omega) (by omega) (by omega)

private theorem charge_queries {M S G x : Int} (T : Int)
    {trace : List (Int × Int)}
    (hq : followsNet M S x trace)
    (hg : ∀ g ∈ trace.map Prod.snd, -G ≤ g ∧ g ≤ G) :
    queriedRegret T trace ≤ regret M T x (trace.map Prod.snd) +
      (trace.length : Int) * (S*G) := by
  induction trace generalizing x with
  | nil => simp [queriedRegret, regret]
  | cons e es ih =>
    obtain ⟨q,g⟩ := e
    obtain ⟨_,_,hl,hu,hnext⟩ := hq
    have eg := hg g (by simp)
    have term := product_bound hl hu eg.1 eg.2
    have recBound := ih hnext (by
      intro u hu
      apply hg u
      rw [List.map_cons]
      exact List.mem_cons_of_mem _ hu)
    have splitCharge : (T-q)*g = (T-x)*g + (x-q)*g := by
      rw [← Int.add_mul]
      congr 1
      omega
    have qe : queriedRegret T ((q,g)::es) = (T-q)*g + queriedRegret T es := by
      simp [queriedRegret]
    rw [qe, splitCharge, List.map_cons, regret, List.length_cons,
      Int.ofNat_add, Int.add_mul, Int.ofNat_one, Int.one_mul]
    simp only [Prod.snd]
    omega

/--
Take M clearing the denominators of every rational tilt, of ξ and 3η,
and of every η (l̄ᵢ - r̄ᵢ). Take G = 3 M η and S = M ξ. Dividing by 2 M² η
yields the projected estimate with 3 ξ extra per step for the net.
-/
theorem queried_regret {M T x S G : Int} {trace : List (Int × Int)}
    (ht : 0 ≤ T) (hT : T ≤ M) (hx : 0 ≤ x) (hX : x ≤ M)
    (hq : followsNet M S x trace)
    (hg : ∀ g ∈ trace.map Prod.snd, -G ≤ g ∧ g ≤ G) :
    2 * queriedRegret T trace ≤ M*M + (trace.length : Int) * (G*G + 2*(S*G)) := by
  have raw := bounded_regret ht hT hx hX hg
  rw [List.length_map] at raw
  have net := charge_queries T hq hg
  rw [Int.mul_add (trace.length : Int), ← Int.mul_assoc (trace.length : Int) 2,
      Int.mul_comm (trace.length : Int) 2, Int.mul_assoc 2]
  omega

/--
One-sided log rounding. Weights have denominator M and the four log values
have another common denominator. The excess cost of switching back from
upper-rounded log degrees is at most one rounding error.
This inequality also holds for real log values by the same algebra.
-/
theorem rounded_charge {M T q l r l' r' E : Int}
    (ht : 0 ≤ T) (hT : T ≤ M) (hq : 0 ≤ q) (hQ : q ≤ M)
    (hl : l ≤ l') (hL : l' ≤ l + E) (hr : r ≤ r') (hR : r' ≤ r + E) :
    T*l + (M-T)*r - (q*l + (M-q)*r) ≤ (T-q)*(l'-r') + M*E := by
  have h₁ := Int.mul_le_mul_of_nonneg_left hl ht
  have h₂ := Int.mul_le_mul_of_nonneg_left hr (Int.sub_nonneg_of_le hT)
  have h₃ := Int.mul_le_mul_of_nonneg_left hL hq
  have h₄ := Int.mul_le_mul_of_nonneg_left hR (Int.sub_nonneg_of_le hQ)
  simp only [Int.sub_mul, Int.mul_sub, Int.mul_add] at h₂ h₃ h₄ ⊢
  omega

#print axioms queried_regret
#print axioms rounded_charge


/-!
## Active records on one color path

Encode a record as a list of natural numbers. Its first coordinate is
the remaining suffix, and each further coordinate is a gate index among
the gates of its chosen color. Multiplicities are not part of the key.
-/

section Records

/-- Product of integer capacities, with the empty product equal to one. -/
def capacity : List Nat → Nat
  | [] => 1
  | w::ws => w * capacity ws

/-- All coordinates are in the indicated ranges, with exactly one coordinate per bound. -/
def validKey : List Nat → List Nat → Prop
  | [], [] => True
  | w::ws, x::xs => x < w ∧ validKey ws xs
  | _, _ => False

/-- Each step emits at most d children per record. Equal keys may then be merged. -/
def generated : List Nat → List (List Nat) → List (List Nat) → Prop
  | [], input, output => output = input
  | d::ds, input, output =>
    ∃ (emit : List Nat → List (List Nat)) (next : List (List Nat)),
      (∀ k ∈ input, (emit k).length ≤ d) ∧
      next.Nodup ∧ (∀ k ∈ next, k ∈ input.flatMap emit) ∧ generated ds next output

private theorem count_subset {a b : List (List Nat)}
    (hn : a.Nodup) (hsub : ∀ k ∈ a, k ∈ b) : a.length ≤ b.length := by
  induction a generalizing b with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨hnot, htail⟩ := List.nodup_cons.mp hn
    have hx := hsub x (by simp)
    have hpos := List.length_pos_of_mem hx
    have hinc : ∀ k ∈ xs, k ∈ b.erase x := by
      intro k hk
      have hne : k ≠ x := by
        intro eq
        exact hnot (eq ▸ hk)
      exact (List.mem_erase_of_ne hne).mpr (hsub k (List.mem_cons_of_mem _ hk))
    have h := ih htail hinc
    rw [List.length_erase_of_mem hx] at h
    rw [List.length_cons]
    omega

private theorem count_emitted {A B : Type} (f : A → List B) (xs : List A) (d : Nat)
    (h : ∀ x ∈ xs, (f x).length ≤ d) :
    (xs.flatMap f).length ≤ xs.length * d := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hh := h x (by simp)
    have ht := ih (fun u hu => h u (List.mem_cons_of_mem _ hu))
    rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
    omega

theorem count_by_degree {ds : List Nat} {input output : List (List Nat)}
    (hg : generated ds input output) :
    output.length ≤ input.length * capacity ds := by
  induction ds generalizing input with
  | nil =>
    change output = input at hg
    simp [hg, capacity]
  | cons d ds ih =>
    obtain ⟨emit, next, hl, hn, hsub, hnext⟩ := hg
    have hsize := Nat.le_trans (count_subset hn hsub) (count_emitted emit input d hl)
    have hb := Nat.le_trans (ih hnext) (Nat.mul_le_mul_right (capacity ds) hsize)
    rw [capacity, ← Nat.mul_assoc]
    exact hb

private def allKeys : List Nat → List (List Nat)
  | [] => [[]]
  | w::ws => (List.range w).flatMap (fun i => (allKeys ws).map (fun l => i::l))

private theorem contains_key {ws k : List Nat} (h : validKey ws k) : k ∈ allKeys ws := by
  induction ws generalizing k with
  | nil =>
    cases k with
    | nil => simp [allKeys]
    | cons => exact False.elim h
  | cons w ws ih =>
    cases k with
    | nil => exact False.elim h
    | cons x xs =>
      obtain ⟨hx, tail⟩ := h
      rw [allKeys, List.mem_flatMap]
      exact ⟨x, List.mem_range.mpr hx, List.mem_map.mpr ⟨xs, ih tail, rfl⟩⟩

private theorem count_keys (ws : List Nat) : (allKeys ws).length ≤ capacity ws := by
  induction ws with
  | nil => simp [allKeys, capacity]
  | cons w ws ih =>
    rw [allKeys, capacity]
    have h := count_emitted (fun i : Nat => (allKeys ws).map (fun l => i::l))
      (List.range w) (capacity ws) (by
        intro i _
        rw [List.length_map]
        exact ih)
    rw [List.length_range] at h
    exact h

theorem count_by_width {ws : List Nat} {output : List (List Nat)}
    (hn : output.Nodup) (hw : ∀ k ∈ output, validKey ws k) :
    output.length ≤ capacity ws :=
  Nat.le_trans (count_subset hn (fun k hk => contains_key (hw k hk))) (count_keys ws)

/--
Take suffixCount = 2^(number of remaining bits). The nonnegative integers
u,v represent 1-θ and θ after multiplication by a common denominator.
An exact integer comparison avoids taking a fractional root in Lean.
-/
theorem record_bound {ds widths : List Nat} {input output : List (List Nat)}
    {suffixCount : Nat} (hg : generated ds input output)
    (hn : output.Nodup) (hw : ∀ k ∈ output, validKey (suffixCount::widths) k)
    (u v : Nat) :
    output.length ^ (u+v) ≤
      (input.length * capacity ds)^u * (suffixCount * capacity widths)^v := by
  have hd := count_by_degree hg
  have hb := count_by_width hn hw
  rw [capacity] at hb
  rw [Nat.pow_add]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left hd u) (Nat.pow_le_pow_left hb v)

#print axioms count_by_degree
#print axioms count_by_width
#print axioms record_bound

end Records

/-!
## An adaptive tree with nonnegative weights

States may encode complete color prefixes. Each outgoing list stores the
local weight of a color and the state reached along that color. Paths are
lists, so two distinct colors of equal weight still contribute separately.

We state the arithmetic laws explicitly to avoid a dependency on a real
number library. The theorem only requires a preorder, additive identity and
associativity, distributivity, absorbing zero, a designated one, and
monotonicity of both operations. All weights are in the nonnegative cone.
-/

section ColorTree

variable {R S : Type} [Zero R] [OfNat R 1] [Add R] [Mul R] [LE R]

/-- The elementary laws of nonnegative weights used in the path calculation. -/
structure WeightLaws (R : Type) [Zero R] [OfNat R 1] [Add R] [Mul R] [LE R] : Prop where
  refl (x : R) : x ≤ x
  trans {x y z : R} : x ≤ y → y ≤ z → x ≤ z
  add_le {x y u v : R} : x ≤ y → u ≤ v → x + u ≤ y + v
  mul_le_left (w : R) {x y : R} : x ≤ y → w*x ≤ w*y
  mul_le_right (w : R) {x y : R} : x ≤ y → x*w ≤ y*w
  add_assoc (x y z : R) : (x+y)+z = x+(y+z)
  zero_add (x : R) : 0+x = x
  add_zero (x : R) : x+0 = x
  zero_mul (x : R) : 0*x = 0
  mul_zero (x : R) : x*0 = 0
  add_mul (x y z : R) : (x+y)*z = x*z + y*z
  mul_add (x y z : R) : x*(y+z) = x*y + x*z

/-- List every sequence of weights, with multiplicity, on a path of length n. -/
def paths (edges : S → List (R × S)) (s : S) : Nat → List (List R)
  | 0 => [[]]
  | n+1 => (edges s).flatMap (fun e =>
      (paths edges e.2 n).map (fun p => e.1 :: p))

def productWeights (ws : List R) : R := ws.foldr (· * ·) 1

def mass (ps : List (List R)) : R := (ps.map productWeights).sum

def localMass (es : List (R × S)) : R := (es.map Prod.fst).sum

def power (H : R) : Nat → R
  | 0 => 1
  | n+1 => H * power H n

private theorem mass_append (law : WeightLaws R) (ps qs : List (List R)) :
    mass (ps ++ qs) = mass ps + mass qs := by
  induction ps with
  | nil =>
    simp [mass, law.zero_add]
  | cons p ps ih =>
    have add_cons (ps : List (List R)) :
        mass (p::ps) = productWeights p + mass ps := by simp [mass]
    rw [List.cons_append, add_cons, ih, add_cons, law.add_assoc]

private theorem mass_prefix (law : WeightLaws R) (x : R) (ps : List (List R)) :
    mass (ps.map (fun p => x::p)) = x * mass ps := by
  induction ps with
  | nil =>
    simp [mass, law.mul_zero]
  | cons p ps ih =>
    have add_cons (w : List R) (l : List (List R)) :
        mass (w::l) = productWeights w + mass l := by simp [mass]
    have add_head : productWeights (x::p) = x * productWeights p := rfl
    rw [List.map_cons, add_cons, ih, add_cons p ps, add_head, law.mul_add]

private theorem mass_children (law : WeightLaws R) (es : List (R × S))
    (ps : S → List (List R)) (L : R) (h : ∀ s, mass (ps s) ≤ L) :
    mass (es.flatMap (fun e => (ps e.2).map (fun p => e.1::p))) ≤
      localMass es * L := by
  induction es with
  | nil =>
    simp only [List.flatMap_nil, mass, List.map_nil, List.sum_nil, localMass, law.zero_mul]
    exact law.refl _
  | cons e es ih =>
    have local_cons : localMass (e::es) = e.1 + localMass es := by simp [localMass]
    rw [List.flatMap_cons, mass_append law, mass_prefix law, local_cons, law.add_mul]
    exact law.add_le (law.mul_le_left _ (h _)) ih

/-- If every state has branch sum at most H, path products sum to at most H^n. -/
theorem weighted_paths (law : WeightLaws R) (edges : S → List (R × S)) (H : R)
    (h : ∀ s, localMass (edges s) ≤ H) (s : S) (n : Nat) :
    mass (paths edges s n) ≤ power H n := by
  induction n generalizing s with
  | zero =>
    simp only [paths, mass, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, law.add_zero, productWeights, List.foldr_nil, power]
    exact law.refl _
  | succ n ih =>
    rw [paths, power]
    exact law.trans (mass_children law (edges s) (fun t => paths edges t n)
      (power H n) ih) (law.mul_le_right _ (h s))

/-- A fully instantiated form for integral edge weights. -/
theorem weighted_paths_nat (edges : S → List (Nat × S)) (H : Nat)
    (h : ∀ s, localMass (edges s) ≤ H) (s : S) (n : Nat) :
    mass (paths edges s n) ≤ H^n := by
  have law : WeightLaws Nat := {
    refl := Nat.le_refl
    trans := Nat.le_trans
    add_le := Nat.add_le_add
    mul_le_left := fun w _ _ hxy => Nat.mul_le_mul_left w hxy
    mul_le_right := fun w _ _ hxy => Nat.mul_le_mul_right w hxy
    add_assoc := Nat.add_assoc
    zero_add := Nat.zero_add
    add_zero := Nat.add_zero
    zero_mul := Nat.zero_mul
    mul_zero := Nat.mul_zero
    add_mul := Nat.add_mul
    mul_add := Nat.mul_add
  }
  have heq (d : Nat) : power H d = H^d := by
    induction d with
    | zero => rfl
    | succ k ih => rw [power, ih, Nat.pow_succ, Nat.mul_comm]
  rw [← heq]
  exact weighted_paths law edges H h s n

#print axioms weighted_paths
#print axioms weighted_paths_nat

end ColorTree
end OV.Balance
