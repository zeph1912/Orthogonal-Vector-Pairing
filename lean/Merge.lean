import Std

/-!
A gate is identified by its position in the current state's gate list.
A recursive call fixes the gate prefix, so within that call a record needs only
the suffix and its multiplicity.  The state transition may depend on the gate
and thus on its color.  No particular tilt policy is assumed.
-/

namespace PrefixOV

abbrev Rows (A : Type) := List (A × Nat)

variable {A B C S : Type}

def total : Rows A → (A → Nat) → Nat
  | [], _ => 0
  | (x,w)::xs, f => w * f x + total xs f

def indices (xs : List A) : Rows A := xs.map (fun x => (x,1))

theorem total_zero (xs : Rows A) : total xs (fun _ => 0) = 0 := by
  induction xs with
  | nil => rfl
  | cons z xs ih => simp [total, ih]

theorem total_add (xs : Rows A) (f g : A → Nat) :
    total xs (fun x => f x + g x) = total xs f + total xs g := by
  induction xs with
  | nil => rfl
  | cons z xs ih =>
    simp only [total, Nat.mul_add, ih]
    omega

theorem total_scale (xs : Rows A) (n : Nat) (f : A → Nat) :
    total xs (fun x => n * f x) = n * total xs f := by
  induction xs with
  | nil => simp [total]
  | cons z xs ih =>
    simp only [total, ih, Nat.mul_add]
    rw [Nat.mul_left_comm z.2 n]

theorem swap_total (xs : Rows A) (ys : Rows B) (f : A → B → Nat) :
    total xs (fun x => total ys (f x)) =
    total ys (fun y => total xs (fun x => f x y)) := by
  induction xs with
  | nil => simp [total, total_zero]
  | cons z xs ih =>
    simp only [total, total_add, total_scale, ih]

theorem positive_total (xs : Rows A) (f : A → Nat) :
    0 < total xs f ↔ ∃ z ∈ xs, 0 < z.2 ∧ 0 < f z.1 := by
  induction xs with
  | nil => simp [total]
  | cons z xs ih =>
    have mul : 0 < z.2 * f z.1 ↔ 0 < z.2 ∧ 0 < f z.1 := by
      constructor
      · intro h
        by_cases hz : z.2 = 0
        · simp [hz] at h
        by_cases hf : f z.1 = 0
        · simp [hf] at h
        exact ⟨Nat.pos_of_ne_zero hz, Nat.pos_of_ne_zero hf⟩
      · exact fun h => Nat.mul_pos h.1 h.2
    have plus (a b : Nat) : 0 < a+b ↔ 0 < a ∨ 0 < b := by omega
    simp only [total, plus, mul, ih, List.mem_cons]
    constructor
    · rintro (h | ⟨q,hq,hq'⟩)
      · exact ⟨z, Or.inl rfl,h⟩
      · exact ⟨q, Or.inr hq,hq'⟩
    · rintro ⟨q,rfl|hq,hq'⟩
      · exact Or.inl hq'
      · exact Or.inr ⟨q,hq,hq'⟩

def insert [DecidableEq A] (x : A) (w : Nat) : Rows A → Rows A
  | [] => [(x,w)]
  | (y,v)::xs =>
      if x = y then (y,v+w)::xs else (y,v)::insert x w xs

def merge [DecidableEq A] : Rows A → Rows A
  | [] => []
  | (x,w)::xs => insert x w (merge xs)

theorem total_insert [DecidableEq A] (x : A) (w : Nat) (xs : Rows A) (f : A → Nat) :
    total (insert x w xs) f = w * f x + total xs f := by
  induction xs with
  | nil => rfl
  | cons z xs ih =>
    rcases z with ⟨y,v⟩
    by_cases h : x = y
    · simp only [insert, h, if_true, total, Nat.add_mul]
      omega
    · simp only [insert, h, if_false, total, ih]
      omega

/-- Combining identical suffixes preserves every weighted continuation. -/
theorem merge_total [DecidableEq A] (xs : Rows A) (f : A → Nat) :
    total (merge xs) f = total xs f := by
  induction xs with
  | nil => rfl
  | cons z xs ih => simp only [merge, total, total_insert, ih]

theorem mem_insert [DecidableEq A] (x : A) (w : Nat) (xs : Rows A) (a : A) :
    a ∈ (insert x w xs).map Prod.fst ↔ a = x ∨ a ∈ xs.map Prod.fst := by
  induction xs with
  | nil => simp [insert]
  | cons z xs ih =>
    rcases z with ⟨y,v⟩
    by_cases h : x = y
    · simp [h, insert]
    · simp only [insert, h, if_false, List.map_cons, List.mem_cons, ih]
      exact or_left_comm

theorem nodup_insert [DecidableEq A] (x : A) (w : Nat) (xs : Rows A)
    (h : (xs.map Prod.fst).Nodup) : ((insert x w xs).map Prod.fst).Nodup := by
  induction xs with
  | nil => simp [insert]
  | cons z xs ih =>
    rcases z with ⟨y,v⟩
    simp only [List.map_cons, List.nodup_cons] at h
    by_cases e : x = y
    · simpa [e, insert] using h
    · simp only [insert, e, if_false, List.map_cons, List.nodup_cons, mem_insert]
      exact ⟨fun u => u.elim (fun f => e f.symm) h.1, ih h.2⟩

theorem merge_unique [DecidableEq A] (xs : Rows A) :
    ((merge xs).map Prod.fst).Nodup := by
  induction xs with
  | nil => simp [merge]
  | cons z xs ih => exact nodup_insert z.1 z.2 _ ih

def compress [DecidableEq A] (decision : Bool) (xs : Rows A) : Rows A :=
  if decision then (merge xs).map fun z => (z.1,min 1 z.2) else merge xs

theorem compress_unique [DecidableEq A] (mode : Bool) (xs : Rows A) :
    ((compress mode xs).map Prod.fst).Nodup := by
  cases mode <;> simpa [compress, List.map_map, Function.comp_def] using merge_unique xs

theorem compress_exact [DecidableEq A] (xs : Rows A) (f : A → Nat) :
    total (compress false xs) f = total xs f := merge_total xs f

theorem compress_positive [DecidableEq A] (xs : Rows A) (f : A → Nat) :
    0 < total (compress true xs) f ↔ 0 < total xs f := by
  rw [← merge_total xs f]
  simp only [compress, if_true, positive_total]
  constructor
  · rintro ⟨z,hz,hw,hf⟩
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hz
    exact ⟨q,hq,by dsimp at hw; omega,hf⟩
  · rintro ⟨z,hz,hw,hf⟩
    exact ⟨(z.1,min 1 z.2),List.mem_map_of_mem (fun q => (q.1,min 1 q.2)) hz,by dsimp; omega,hf⟩

def dispatch : Rows (A × B) → (A → Bool) → Rows B
  | [], _ => []
  | ((x,t),w)::xs, side =>
      if side x then (t,w)::dispatch xs side else dispatch xs side

theorem dispatch_total (xs : Rows (A × B)) (side : A → Bool) (f : B → Nat) :
    total (dispatch xs side) f =
    total xs (fun x => if side x.1 then f x.2 else 0) := by
  induction xs with
  | nil => rfl
  | cons z xs ih =>
    rcases z with ⟨⟨x,t⟩,w⟩
    cases h : side x <;> simp [dispatch, h, total, ih]

/-- A word is a sequence of blocks. The depth fixes the suffix length. -/
def Word (A : Type) : Nat → Type
  | 0 => Unit
  | n+1 => A × Word A n

instance wordEq [DecidableEq A] (n : Nat) : DecidableEq (Word A n) := by
  induction n with
  | zero => exact inferInstanceAs (DecidableEq Unit)
  | succ n ih =>
    letI := ih
    exact inferInstanceAs (DecidableEq (A × Word A n))

structure Gate (A S : Type) where
  left : A → Bool
  right : A → Bool
  next : S

abbrev Policy (A S : Type) := S → List (Gate A S)

def hit (g : Gate A S) (x y : A) : Nat :=
  if g.left x then if g.right y then 1 else 0 else 0

def compat (R : A → A → Bool) : (n : Nat) → Word A n → Word A n → Nat
  | 0, _, _ => 1
  | n+1, (x,xs), (y,ys) => if R x y then compat R n xs ys else 0

def pairs (xs : Rows A) (ys : Rows B) (f : A → B → Nat) :=
  total xs (fun x => total ys (f x))

/-- A leaf joins the two multiplicities. The recursion sums the contributions
    of the child gates. For covers only positivity of this sum matters. -/
def evaluate [DecidableEq A] (mode : Bool) (P : Policy A S) :
    (n : Nat) → S → Rows (Word A n) → Rows (Word A n) → Nat
  | 0, _, xs, ys => total xs (fun _ => 1) * total ys (fun _ => 1)
  | n+1, s, xs, ys =>
    total (indices (P s)) (fun g =>
      evaluate mode P n g.next
        (compress mode (dispatch xs g.left))
        (compress mode (dispatch ys g.right)))

/-- Exact multiplicities for partitions, support equality for covers. -/
def Same : Bool → Nat → Nat → Prop
  | false, u, v => u = v
  | true, u, v => (0 < u ↔ 0 < v)

theorem identical (mode : Bool) (x : Nat) : Same mode x x := by
  cases mode <;> simp [Same]

theorem Same.trans {mode : Bool} {x y z : Nat} (h : Same mode x y) (k : Same mode y z) :
    Same mode x z := by
  cases mode
  · exact Eq.trans h k
  · exact Iff.trans h k

theorem Same.mul {mode : Bool} {x y : Nat} (h : Same mode x y) (a : Nat) :
    Same mode (a*x) (a*y) := by
  cases mode
  · change x = y at h
    rw [h]
    rfl
  · cases a with
    | zero => simp [Same]
    | succ n =>
      simp only [Same, Nat.mul_pos_iff_of_pos_left (Nat.succ_pos n)]
      exact h

theorem same_total {mode : Bool} (xs : Rows A) (f g : A → Nat)
    (h : ∀ x, Same mode (f x) (g x)) :
    Same mode (total xs f) (total xs g) := by
  cases mode
  · have : f = g := funext h
    rw [this]
    rfl
  · simp only [Same, positive_total]
    exact exists_congr (fun z => and_congr_right fun _ =>
      and_congr_right fun _ => h z.1)

theorem compress_same [DecidableEq A] (mode : Bool) (xs : Rows A) (f : A → Nat) :
    Same mode (total (compress mode xs) f) (total xs f) := by
  cases mode
  · exact compress_exact xs f
  · exact compress_positive xs f

theorem pairs_compress [DecidableEq A] [DecidableEq B]
    (mode : Bool) (xs : Rows A) (ys : Rows B) (f : A → B → Nat) :
    Same mode (pairs (compress mode xs) (compress mode ys) f) (pairs xs ys f) :=
  (compress_same mode xs (fun x => total (compress mode ys) (f x))).trans
    (same_total xs _ _ (fun x => compress_same mode ys (f x)))

theorem pairs_dispatch (xs ys : Rows (A × B)) (g : Gate A S) (f : B → B → Nat) :
    pairs (dispatch xs g.left) (dispatch ys g.right) f =
      pairs xs ys (fun x y => f x.2 y.2 * hit g x.1 y.1) := by
  unfold pairs
  rw [dispatch_total]
  apply congrArg (total xs)
  funext x
  rw [dispatch_total]
  cases h : g.left x.1 with
  | false => simp [hit, h, total_zero]
  | true =>
    simp only [h, if_true]
    apply congrArg (total ys)
    funext y
    cases k : g.right y.1 <;> simp [hit, h, k]

theorem pairs_swap (gs : Rows C) (xs : Rows A) (ys : Rows B) (f : C → A → B → Nat) :
    total gs (fun g => pairs xs ys (f g)) =
    pairs xs ys (fun x y => total gs (fun g => f g x y)) := by
  unfold pairs
  rw [swap_total gs xs]
  apply congrArg (total xs)
  funext x
  exact swap_total gs ys (fun g y => f g x y)

theorem pairs_leaf (xs : Rows A) (ys : Rows B) :
    total xs (fun _ => 1) * total ys (fun _ => 1) = pairs xs ys (fun _ _ => 1) := by
  unfold pairs
  rw [Nat.mul_comm, ← total_scale]
  simp

/-- The sole local correctness hypothesis. Its left-hand side counts all
    gates accepting the pair at this state, including any repeated gates. -/
def Local (mode : Bool) (P : Policy A S) (R : A → A → Bool) : Prop :=
  ∀ s x y, Same mode (total (indices (P s)) (fun g => hit g x y)) (if R x y then 1 else 0)

theorem evaluate_spec [DecidableEq A] {mode : Bool} {P : Policy A S} {R : A → A → Bool}
    (h : Local mode P R) (n : Nat) (s : S) (xs ys : Rows (Word A n)) :
    Same mode (evaluate mode P n s xs ys) (pairs xs ys (compat R n)) := by
  induction n generalizing s with
  | zero =>
    rw [evaluate, pairs_leaf]
    exact identical mode _
  | succ n ih =>
    rw [evaluate]
    let headPairs := fun g : Gate A S =>
      pairs xs ys (fun x y => compat R n x.2 y.2 * hit g x.1 y.1)
    apply Same.trans (y := total (indices (P s)) headPairs)
    · apply same_total
      intro g
      have current := ih g.next
        (compress mode (dispatch xs g.left)) (compress mode (dispatch ys g.right))
      have child := current.trans (pairs_compress mode _ _ _)
      rw [pairs_dispatch] at child
      exact child
    · unfold headPairs
      rw [pairs_swap]
      apply same_total
      intro x
      apply same_total
      intro y
      dsimp only
      rw [total_scale]
      have step := (h s x.1 y.1).mul (compat R n x.2 y.2)
      rcases x with ⟨a,u⟩
      rcases y with ⟨b,v⟩
      cases r : R a b <;> simpa [compat,r] using step

/-- Assign a separate unit weight to each list occurrence, then merge at
    the root. This covers input lists containing repetitions. -/
def run [DecidableEq A] (mode : Bool) (P : Policy A S) (n : Nat)
    (s : S) (xs ys : List (Word A n)) : Nat :=
  evaluate mode P n s (compress mode (indices xs)) (compress mode (indices ys))

theorem run_spec [DecidableEq A] {mode : Bool} {P : Policy A S} {R : A → A → Bool}
    (h : Local mode P R) (n : Nat) (s : S) (xs ys : List (Word A n)) :
    Same mode (run mode P n s xs ys) (pairs (indices xs) (indices ys) (compat R n)) :=
  (evaluate_spec h n s _ _).trans (pairs_compress mode _ _ _)

theorem total_indices (xs : List A) (f : A → Nat) :
    total (indices xs) f = (xs.map f).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    unfold indices at *
    simp [total, ih]

/-- Exact number of compatible ordered cross-list pairs. The two input
    lists may have different lengths. All repetitions count. -/
theorem counting [DecidableEq A] {P : Policy A S} {R : A → A → Bool}
    (h : Local false P R) (n : Nat) (s : S) (xs ys : List (Word A n)) :
    run false P n s xs ys =
      (xs.map fun x => (ys.map fun y => compat R n x y).sum).sum := by
  have hs := run_spec h n s xs ys
  simpa only [Same, pairs, total_indices] using hs

def everyBlock (R : A → A → Bool) : (n : Nat) → Word A n → Word A n → Prop
  | 0, _, _ => True
  | n+1, (x,xs), (y,ys) => R x y = true ∧ everyBlock R n xs ys

theorem compat_iff (R : A → A → Bool) (n : Nat) (x y : Word A n) :
    0 < compat R n x y ↔ everyBlock R n x y := by
  induction n with
  | zero => simp [compat, everyBlock]
  | succ n ih =>
    rcases x with ⟨a,u⟩
    rcases y with ⟨b,v⟩
    cases h : R a b <;> simp [h, compat, everyBlock, ih]

theorem positive_indices (xs : List A) (f : A → Nat) :
    0 < total (indices xs) f ↔ ∃ x ∈ xs, 0 < f x := by
  rw [positive_total]
  constructor
  · rintro ⟨z,h,_,hz⟩
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h
    exact ⟨x,hx,hz⟩
  · rintro ⟨x,hx,hf⟩
    exact ⟨(x,1),List.mem_map_of_mem (fun t => (t,1)) hx,Nat.zero_lt_succ _,hf⟩

/-- Decision only asks whether a common leaf exists. Overlapping local
    covers are allowed. At each node the retained multiplicities are bits. -/
theorem decision [DecidableEq A] {P : Policy A S} {R : A → A → Bool}
    (h : Local true P R) (n : Nat) (s : S) (xs ys : List (Word A n)) :
    0 < run true P n s xs ys ↔ ∃ x ∈ xs, ∃ y ∈ ys, everyBlock R n x y := by
  have hs := run_spec h n s xs ys
  simpa only [Same, pairs, positive_indices, compat_iff] using hs

/-! Concrete two-bit examples. State false uses the four rectangles of
Alman and Li, state true uses their transposes. Child states vary with the gate.
The second policy uses all cuts and has overlaps. -/

abbrev Mask := Fin 4

def disjoint (x y : Mask) : Bool := (x.val &&& y.val) == 0

def seed : List (Gate Mask Bool) :=
  [⟨fun _ => true, fun y => y == 0, true⟩,
   ⟨fun x => x == 0, fun y => y != 0, false⟩,
   ⟨fun x => x == 1, fun y => y == 2, true⟩,
   ⟨fun x => x == 2, fun y => y == 1, false⟩]

def partition : Policy Mask Bool
  | false => seed
  | true => seed.map (fun g => ⟨g.right, g.left, !g.next⟩)

def cuts : Policy Mask Bool := fun s =>
  ([0,1,2,3] : List Mask).map (fun w =>
    ⟨fun x => (x.val &&& w.val) == x.val,
     fun y => disjoint w y, !s⟩)

theorem partition_two : Local false partition disjoint := by
  unfold Local Same
  decide

theorem cover_two : Local true cuts disjoint := by
  unfold Local Same
  decide

theorem counting_two (n : Nat) (s : Bool) (xs ys : List (Word Mask n)) :
    run false partition n s xs ys =
      (xs.map fun x => (ys.map fun y => compat disjoint n x y).sum).sum :=
  counting partition_two n s xs ys

theorem decision_two (n : Nat) (s : Bool) (xs ys : List (Word Mask n)) :
    0 < run true cuts n s xs ys ↔ ∃ x ∈ xs, ∃ y ∈ ys, everyBlock disjoint n x y :=
  decision cover_two n s xs ys

#print axioms merge_total
#print axioms compress_unique
#print axioms evaluate_spec
#print axioms counting
#print axioms decision
#print axioms counting_two
#print axioms decision_two

end PrefixOV

namespace PrefixOV
variable {A B : Type}

/-- Total multiplicity under one fixed gate prefix. -/
def mass (xs : Rows A) := total xs (fun _ => 1)

theorem entry_bound (xs : Rows A) (q : A × Nat) (h : q ∈ xs) :
    q.2 ≤ mass xs := by
  induction xs with
  | nil => simp at h
  | cons z xs ih =>
    rw [List.mem_cons] at h
    have step : mass (z::xs) = z.2 + mass xs := by simp [mass,total]
    rw [step]
    rcases h with rfl|h
    · omega
    · have := ih h
      omega

theorem mass_cap (xs : Rows A) :
    mass (xs.map (fun z => (z.1,min 1 z.2))) ≤ mass xs := by
  unfold mass
  induction xs with
  | nil => exact Nat.le_refl _
  | cons z xs ih =>
    simp only [List.map_cons, total, Nat.mul_one]
    omega

theorem mass_compress [DecidableEq A] (mode : Bool) (xs : Rows A) :
    mass (compress mode xs) ≤ mass xs := by
  have h : mass (merge xs) = mass xs := merge_total xs _
  cases mode
  · exact Nat.le_of_eq h
  · exact Nat.le_trans (mass_cap (merge xs)) (Nat.le_of_eq h)

theorem mass_dispatch (xs : Rows (A × B)) (side : A → Bool) :
    mass (dispatch xs side) ≤ mass xs := by
  unfold mass
  induction xs with
  | nil => exact Nat.le_refl _
  | cons z xs ih =>
    rcases z with ⟨⟨x,t⟩,w⟩
    cases h : side x <;> simp only [dispatch, h, total, Nat.mul_one, if_true,
      Bool.false_eq_true, if_false] <;> omega

/-- A path is any sequence of side predicates read from successive gates.
    A path of length j in a word of j + k blocks leaves k blocks. -/
def follow [DecidableEq A] (mode : Bool) (k : Nat) :
    (path : List (A → Bool)) → Rows (Word A (k + path.length)) → Rows (Word A k)
  | [], xs => xs
  | p::ps, xs => follow mode k ps (compress mode (dispatch xs p))

theorem follow_bound [DecidableEq A] (mode : Bool) (k : Nat)
    (path : List (A → Bool)) (xs : Rows (Word A (k + path.length))) :
    mass (follow mode k path xs) ≤ mass xs := by
  induction path with
  | nil => exact Nat.le_refl _
  | cons p ps ih =>
    rw [follow]
    exact Nat.le_trans (ih _) (Nat.le_trans (mass_compress mode _) (mass_dispatch xs p))

theorem mass_indices (xs : List A) : mass (indices xs) = xs.length := by
  unfold mass indices
  induction xs with
  | nil => rfl
  | cons z xs ih =>
    simp only [List.map_cons, total, Nat.mul_one, ih, List.length_cons]
    omega

theorem counter_bound [DecidableEq A] (mode : Bool) (k : Nat)
    (path : List (A → Bool)) (xs : List (Word A (k + path.length)))
    (q : Word A k × Nat) (h : q ∈ follow mode k path (compress mode (indices xs))) :
    q.2 ≤ xs.length :=
  Nat.le_trans (entry_bound _ q h) (Nat.le_trans (follow_bound mode k path _)
     (Nat.le_trans (mass_compress mode _) (Nat.le_of_eq (mass_indices xs))))

#print axioms counter_bound
end PrefixOV

/-!
The counting construction, one step. A right vector y has one designated
owner. Each child is used only in its own copy. The maps row and col may
compress the bits differently in each copy. The child family can already
include a split by weight.
-/
namespace PrefixOV

variable {A B I S : Type} [DecidableEq I]

def meetings (gates : List (Gate A S)) (x y : A) :=
  total (indices gates) (fun g => hit g x y)

theorem meetings_append (g f : List (Gate A S)) (x y : A) :
    meetings (g ++ f) x y = meetings g x y + meetings f x y := by
  unfold meetings indices
  induction g with
  | nil => simp [total]
  | cons a g ih => simp only [List.cons_append, List.map_cons, total, ih, Nat.add_assoc]

def copyGate (owner : A → I) (row col : I → A → B) (i : I) (g : Gate B S) :
    Gate A S :=
  ⟨fun x => g.left (row i x),
   fun y => if owner y = i then g.right (col i y) else false, g.next⟩

theorem copy_meetings (owner : A → I) (row col : I → A → B) (i : I)
    (child : List (Gate B S)) (x y : A) :
    meetings (child.map (copyGate owner row col i)) x y =
      if owner y = i then meetings child (row i x) (col i y) else 0 := by
  unfold meetings indices
  induction child with
  | nil => simp [total]
  | cons g gs ih =>
    simp only [List.map_cons, total, ih]
    by_cases h : owner y = i <;> simp [copyGate, h, hit]

/-- Exact entry of the pulled-back matrix, even on a partial list of owners. -/
theorem owned_entry (ids : List I) (owner : A → I) (row col : I → A → B)
    (family : I → List (Gate B S)) (x y : A) (hn : ids.Nodup) :
    meetings (ids.flatMap (fun i => (family i).map (copyGate owner row col i))) x y =
      if owner y ∈ ids then
        meetings (family (owner y)) (row (owner y) x) (col (owner y) y)
      else 0 := by
  induction ids with
  | nil => simp [meetings,indices,total]
  | cons i rest ih =>
    have h := List.nodup_cons.mp hn
    rw [List.flatMap_cons, meetings_append, copy_meetings, ih h.2]
    by_cases e : owner y = i
    · simp [e,h.1]
    · simp [List.mem_cons,e]

/-- The local hypothesis used in counting. The child must be correct only
    on projections of all pairs assigned to its own copy. -/
theorem owned_local (ids : List I) (owner : A → I) (row col : I → A → B)
    (family : S → I → List (Gate B S)) (R : A → A → Bool)
    (hn : ids.Nodup) (covers : ∀ y, owner y ∈ ids)
    (child : ∀ s i x y, owner y = i →
        meetings (family s i) (row i x) (col i y) = (if R x y then 1 else 0)) :
    Local false (fun s => ids.flatMap (fun i =>
      (family s i).map (copyGate owner row col i))) R := by
  intro s x y
  change meetings _ x y = _
  rw [owned_entry ids owner row col (family s) x y hn, if_pos (covers y)]
  exact child s (owner y) x y rfl

/-- Restriction to a set of coordinates that contains all one-bits of y. -/
theorem mask_restriction (x y w : Nat) (hy : w &&& y = y) :
    (x &&& w) &&& y = x &&& y := by
  rw [Nat.and_assoc, hy]

#print axioms owned_entry
#print axioms owned_local
#print axioms mask_restriction
end PrefixOV
