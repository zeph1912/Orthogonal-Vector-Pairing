import Std

/-!
Finite inequalities for the OV exponents. A pair of naturals represents its
numerator and denominator. Subtraction is internal to Nat and is used only in
the displayed order with a nonnegative difference. No floating point arithmetic,
external decision procedure, or native code evaluation enters these proofs.

The paper supplies the analytic meaning of the bounds. In particular, Lean
checks these finite inequalities, not the infinite series identities.
-/

set_option maxRecDepth 50000
set_option maxHeartbeats 8000000
namespace OV.Numerics

abbrev Fr := Nat × Nat

def mul (x y : Fr) : Fr := (x.1*y.1, x.2*y.2)
def add (x y : Fr) : Fr := (x.1*y.2+y.1*x.2, x.2*y.2)
def sub (x y : Fr) : Fr := (x.1*y.2-y.1*x.2, x.2*y.2)
def one : Fr := (1,1)
def rev (x : Fr) : Fr := (x.2,x.1)
def lt (x y : Fr) : Bool := x.2 > 0 && y.2 > 0 && x.1*y.2 < y.1*x.2
def pow (x : Fr) (n : Nat) : Fr := (x.1^n,x.2^n)
def twice (x : Fr) : Fr := (2*x.1,x.2)

-- Horner form of the sum, with a geometric upper tail if upper = true.
def poly (x theta : Fr) (upper : Bool) : Nat → Nat → Fr
  | 0, _ => if upper then rev (sub one x) else one
  | k+1, j =>
    let p := theta.1
    let q := theta.2
    let r : Fr := ((q*(j+1)-p)*(2*q*j-(p+q)),
                   q*(j+1)*(2*q*(j+1)-(p+q)))
    add one (mul (mul x r) (poly x theta upper k (j+1)))

def series (x theta : Fr) (upper : Bool) (terms : Nat) : Fr :=
  mul (mul (add one theta) x) (poly x theta upper (terms-1) 1)

-- Bound ln(x) with x ≥ 1. Keep n odd powers and bound the tail as a geometric sum.
def logPoly (r : Fr) (upper : Bool) : Nat → Nat → Fr
  | 0, j => if upper then mul (1,2*j+1) (rev (sub one r)) else (0,1)
  | k+1, j => add (1,2*j+1) (mul r (logPoly r upper k (j+1)))

def logB (x : Fr) (upper : Bool) : Fr :=
  let z : Fr := (x.1-x.2,x.1+x.2)
  mul (twice z) (logPoly (mul z z) upper 36 0)

def log2Upper (x : Fr) := mul (logB x true) (rev (logB (2,1) false))
def log2Lower (x : Fr) := mul (logB x false) (rev (logB (2,1) true))

def xCount : Fr := (61735567592451,10^14)
def priceC : Fr := (3655,10000)
def priceD : Fr := (3034,10000)
def zUp : Fr := (27336716231370,10^14)
def countRate : Fr := mul (13655,20000) (log2Upper (rev xCount))
def decisionRate : Fr :=
  sub (13034,20000) (mul (6966,20000) (log2Lower (sub (2,1) zUp)))

def atThreeHalves (theta e : Fr) : Fr :=
  add (sub one theta) (mul (3,2) e)

theorem countSum : lt (series xCount priceC true 92) one = true := by decide +kernel
theorem countPrice : lt countRate (4750753305,10^10) = true := by decide +kernel
theorem countExample :
    lt (atThreeHalves priceC countRate) (1347112997,10^9) = true := by decide +kernel

-- The next power comparison proves zUp > 2^(-6517/3483).
theorem decisionRoot :
    lt (1,2^6517) (pow zUp 3483) = true := by decide +kernel
theorem decisionPrice :
    lt decisionRate (3772530683,10^10) = true := by decide +kernel
theorem decisionExample :
    lt (atThreeHalves priceD decisionRate) (1262479603,10^9) = true := by decide +kernel

#print axioms countSum
#print axioms countPrice
#print axioms countExample
#print axioms decisionRoot
#print axioms decisionPrice
#print axioms decisionExample
end OV.Numerics

namespace OV.Numerics

-- Endpoint derivative. The coefficient at 1 is -2. Sum the positive part
-- (j = 2,...,164) separately. h is H_{j-1} at the start of each call.
def posPart (x : Fr) : Nat → Nat → Fr → Fr
  | 0, _, _ => (0,1)
  | n+1, j, h =>
    let hj := add h (1,j)
    let coeff := mul (2,2*j-1) (sub (sub hj one) (1,2*j-1))
    add coeff (mul x (posPart x n (j+1) hj))

def pos (x : Fr) := mul (mul x x) (posPart x 163 2 one)
def xL : Fr := (694816538053796613561489,10^24)
def xU : Fr := (694816538053796613579007,10^24)
def posHi := add (pos xU) (mul (twice (pow xU 165)) (rev (sub one xU)))
def negLo := sub (twice xL) posHi
def negHi := sub (twice xU) (pos xL)
def slopeLo := mul (add (logB (rev xU) false) (mul (sub one xU) negLo))
  (rev (twice (logB (2,1) true)))
def slopeHi := mul (add (logB (rev xL) true) (mul (sub one xL) negHi))
  (rev (twice (logB (2,1) false)))
theorem leftBracket : lt (series xL (0,1) true 164) one = true := by decide +kernel
theorem rightBracket : lt one (series xU (0,1) false 164) = true := by decide +kernel
theorem signedOrder : lt posHi (twice xL) = true := by decide +kernel
theorem countCrossLo :
    lt (201171881786664637693,10^20) (rev slopeHi) = true := by decide +kernel
theorem countCrossHi :
    lt (rev slopeLo) (201171881786664637727,10^20) = true := by decide +kernel

def decSlope (lower : Bool) := sub
  (mul (1,2) (if lower then log2Lower (3,1) else log2Upper (3,1))) (1,3)
theorem decCrossLo :
    lt (21779473736,10^10) (rev (decSlope false)) = true := by decide +kernel
theorem decCrossHi :
    lt (rev (decSlope true)) (21779473737,10^10) = true := by decide +kernel

#print axioms leftBracket
#print axioms rightBracket
#print axioms signedOrder
#print axioms countCrossLo
#print axioms countCrossHi
#print axioms decCrossLo
#print axioms decCrossHi
end OV.Numerics

namespace OV.Numerics

-- Each witness uses c = c100/100. Price numerators have denominator 10000.
-- Each last column bounds the limiting power of N in millionths.
def countRow (c100 t x goal : Nat) : Bool :=
  let theta : Fr := (t,10000)
  let u : Fr := (x,10^14)
  let rate := mul (10000+t,20000) (log2Upper (rev u))
  t < 10000 && 0 < x && x < 10^14 && lt (series u theta true 142) one &&
    lt (add (sub one theta) (mul (c100,100) rate)) (goal,10^6)

def decRow (c100 t z goal : Nat) : Bool :=
  let theta : Fr := (t,10000)
  let y : Fr := (z,10^14)
  let rate := sub (10000+t,20000)
    (mul (10000-t,20000) (log2Lower (sub (2,1) y)))
  t < 10000 && 0 < z && z < 10^14 &&
    lt (1,2^(10000+t)) (pow y (10000-t)) &&
    lt (add (sub one theta) (mul (c100,100) rate)) (goal,10^6)

theorem tableCount :
    countRow 125 6357 56530145161689 1205569 = true ∧
    countRow 135 5179 58754662537884 1268186 = true ∧
    countRow 150 3655 61735567592451 1347113 = true ∧
    countRow 175 1624 65922071882107 1449047 = true ∧
    countRow 200 64 69337308507841 1525278 = true := by decide +kernel

theorem tableDecision :
    decRow 125 4746 14292958491192 1153777 = true ∧
    decRow 135 3996 19873080267264 1201051 = true ∧
    decRow 150 3034 27336716231370 1262480 = true ∧
    decRow 175 1717 37511787383123 1345961 = true ∧
    decRow 200 648 45420642439901 1412370 = true := by decide +kernel

#print axioms tableCount
#print axioms tableDecision
end OV.Numerics
