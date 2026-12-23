import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Exact and approximate arithmetic in a number field with a chosen complex root

An element of `ℤ[u]` is the list of its coefficients, lowest first, and is reduced by
`u ^ d = ∑ rel k * u ^ k`.  The root `u` is located by a ball with integer data in units of
`2 ^ (-prec)`.  Balls give signs of real and imaginary parts and, by repeated squaring, upper
bounds on arguments.  All functions here compute in the kernel.

## Main definitions

* `VolumeConjecture.Expansion.RootData`: the relation and the ball.
* `VolumeConjecture.Expansion.RootData.IsRoot`: the number satisfies both.
* `VolumeConjecture.Expansion.Ball.argBound`: an upper bound on the argument in units of
  `π / 2 ^ j`.
-/

open scoped ComplexConjugate Real

namespace VolumeConjecture.Expansion

/-! ### Coefficient lists

The kernel pays for every unfolding of an instance or of a compiled recursion, so the operations
on coefficient lists and on balls are given by recursors. -/

/-- The product of two integers, by cases. -/
noncomputable def intMul (x y : ℤ) : ℤ :=
  Int.rec (motive := fun _ => ℤ)
    (fun m => Int.rec (motive := fun _ => ℤ) (fun n => .ofNat (Nat.mul m n))
      (fun n => Nat.rec (motive := fun _ => ℤ) (.ofNat 0) (fun k _ => .negSucc k)
        (Nat.mul m (Nat.succ n))) y)
    (fun m => Int.rec (motive := fun _ => ℤ)
      (fun n => Nat.rec (motive := fun _ => ℤ) (.ofNat 0) (fun k _ => .negSucc k)
        (Nat.mul (Nat.succ m) n))
      (fun n => .ofNat (Nat.mul (Nat.succ m) (Nat.succ n))) y) x

/-- The sum of two integers, by cases. -/
noncomputable def intAdd (x y : ℤ) : ℤ :=
  Int.rec (motive := fun _ => ℤ)
    (fun m => Int.rec (motive := fun _ => ℤ) (fun n => .ofNat (Nat.add m n)) (fun n =>
      Bool.rec (motive := fun _ => ℤ) (.ofNat (Nat.sub m (Nat.succ n)))
        (.negSucc (Nat.sub n m)) (Nat.ble m n)) y)
    (fun m => Int.rec (motive := fun _ => ℤ) (fun n =>
      Bool.rec (motive := fun _ => ℤ) (.ofNat (Nat.sub n (Nat.succ m)))
        (.negSucc (Nat.sub m n)) (Nat.ble n m))
      (fun n => .negSucc (Nat.succ (Nat.add m n))) y) x

/-- The difference of two integers, by cases. -/
noncomputable def intSub (x y : ℤ) : ℤ :=
  intAdd x (intMul (.negSucc 0) y)

/-- The absolute value, by cases. -/
noncomputable def intAbs (x : ℤ) : ℕ :=
  Int.rec (motive := fun _ => ℕ) (fun n => n) (fun n => Nat.succ n) x

/-- The quotient by a natural number, by cases. -/
noncomputable def intDiv (x : ℤ) (S : ℕ) : ℤ :=
  Int.rec (motive := fun _ => ℤ) (fun m => .ofNat (Nat.div m S))
    (fun m => Nat.rec (motive := fun _ => ℤ) (.ofNat 0) (fun _ _ => .negSucc (Nat.div m S)) S) x

theorem intMul_eq (x y : ℤ) : intMul x y = x * y := by
  have e : ∀ n : ℕ, (Nat.rec (motive := fun _ => ℤ) (.ofNat 0) (fun k _ => .negSucc k) n : ℤ) =
      Int.negOfNat n := fun n => by cases n <;> rfl
  cases x <;> cases y <;> simp only [intMul, e] <;> rfl

theorem intAdd_eq (x y : ℤ) : intAdd x y = x + y := by
  rcases x with m | m <;> rcases y with n | n <;> simp only [intAdd]
  · rfl
  · rcases h : Nat.ble m n <;> simp only [Nat.sub_eq, Int.negSucc_eq, Int.ofNat_eq_natCast]
    · have := Nat.not_le_of_not_ble_eq_true (by rw [h]; decide)
      omega
    · have := Nat.le_of_ble_eq_true h
      omega
  · rcases h : Nat.ble n m <;> simp only [Nat.sub_eq, Int.negSucc_eq, Int.ofNat_eq_natCast]
    · have := Nat.not_le_of_not_ble_eq_true (by rw [h]; decide)
      omega
    · have := Nat.le_of_ble_eq_true h
      omega
  · rfl

theorem intSub_eq (x y : ℤ) : intSub x y = x - y := by
  rw [intSub, intAdd_eq, intMul_eq, Int.negSucc_eq]
  ring

theorem intAbs_eq (x : ℤ) : intAbs x = x.natAbs := by
  cases x <;> rfl

theorem intDiv_eq (x : ℤ) (S : ℕ) : intDiv x S = x / (S : ℤ) := by
  rcases x with m | m <;> cases S <;> rfl

/-- The sum of a multiple of a coefficient list and a coefficient list. -/
noncomputable def axpyCoeffs (c : ℤ) (p : List ℤ) : List ℤ → List ℤ :=
  List.rec (fun q => q)
    (fun a _ ih q => List.rec (motive := fun _ => List ℤ) (intMul c a :: ih [])
      (fun b q _ => intAdd (intMul c a) b :: ih q) q) p

/-- The sum of two coefficient lists. -/
noncomputable def addCoeffs (p q : List ℤ) : List ℤ :=
  axpyCoeffs 1 p q

/-- The multiple of a coefficient list by an integer. -/
def smulCoeffs (c : ℤ) (p : List ℤ) : List ℤ :=
  p.map fun a => c * a

/-- The value of a coefficient list at a number. -/
def coeffValue (u : ℂ) (p : List ℤ) : ℂ :=
  p.foldr (fun a acc => (a : ℂ) + u * acc) 0

variable (u : ℂ)

@[simp]
theorem coeffValue_nil : coeffValue u [] = 0 := rfl

@[simp]
theorem coeffValue_cons (a : ℤ) (p : List ℤ) :
    coeffValue u (a :: p) = a + u * coeffValue u p := rfl

/-- The value of the sum of a multiple of a list and a list. -/
theorem coeffValue_axpyCoeffs (c : ℤ) : ∀ p q,
    coeffValue u (axpyCoeffs c p q) = c * coeffValue u p + coeffValue u q
  | [], q => by simp [axpyCoeffs]
  | a :: p, [] => by
    show coeffValue u (intMul c a :: axpyCoeffs c p []) = _
    simp [coeffValue_axpyCoeffs c p, intMul_eq]
    ring
  | a :: p, b :: q => by
    show coeffValue u (intAdd (intMul c a) b :: axpyCoeffs c p q) = _
    simp [coeffValue_axpyCoeffs c p q, intAdd_eq, intMul_eq]
    ring

/-- The value of a sum of lists. -/
theorem coeffValue_addCoeffs (p q : List ℤ) :
    coeffValue u (addCoeffs p q) = coeffValue u p + coeffValue u q := by
  simp [addCoeffs, coeffValue_axpyCoeffs]

/-- The value of a multiple of a list. -/
theorem coeffValue_smulCoeffs (c : ℤ) :
    ∀ p, coeffValue u (smulCoeffs c p) = c * coeffValue u p
  | [] => by simp [smulCoeffs]
  | a :: p => by
    show coeffValue u (c * a :: smulCoeffs c p) = _
    simp [coeffValue_smulCoeffs c p]
    ring

/-- The number of coefficients, by a recursor. -/
noncomputable def numCoeffs (p : List ℤ) : ℕ :=
  List.rec 0 (fun _ _ n => Nat.succ n) p

/-- All coefficients but the last. -/
noncomputable def initCoeffs (p : List ℤ) : List ℤ :=
  List.rec [] (fun a p ih =>
    List.rec (motive := fun _ => List ℤ) [] (fun _ _ _ => a :: ih) p) p

/-- The last coefficient, zero when there is none. -/
noncomputable def lastCoeff (p : List ℤ) : ℤ :=
  List.rec (fun d => d) (fun a _ ih _ => ih a) p 0

theorem numCoeffs_eq : ∀ p, numCoeffs p = p.length
  | [] => rfl
  | _ :: p => congrArg Nat.succ (numCoeffs_eq p)

theorem initCoeffs_eq : ∀ p, initCoeffs p = p.dropLast
  | [] => rfl
  | [_] => rfl
  | a :: b :: p => congrArg (a :: ·) (initCoeffs_eq (b :: p))

theorem lastCoeff_eq (p : List ℤ) : lastCoeff p = p.getLastD 0 := by
  have : ∀ (p : List ℤ) d, List.rec (motive := fun _ => ℤ → ℤ) (fun d => d)
      (fun a _ ih _ => ih a) p d = p.getLastD d := fun p => by
    induction p with
    | nil => exact fun _ => rfl
    | cons a p ih => exact fun d => (ih a).trans (List.getLastD_cons ..).symm
  exact this p 0

/-- A multiple has as many coefficients as the list. -/
@[simp]
theorem length_smulCoeffs (c : ℤ) : ∀ p, (smulCoeffs c p).length = p.length
  | [] => rfl
  | _ :: p => congrArg Nat.succ (length_smulCoeffs c p)

/-- The value of two lists one after the other. -/
theorem coeffValue_append :
    ∀ p q, coeffValue u (p ++ q) = coeffValue u p + u ^ p.length * coeffValue u q
  | [], q => by simp
  | a :: p, q => by
    simp [coeffValue_append p q, pow_succ]
    ring

/-- All coefficients are zero. -/
noncomputable def isZeroCoeffs (p : List ℤ) : Bool :=
  List.rec true (fun a _ ih => Int.rec (motive := fun _ => Bool)
    (fun n => Bool.rec (motive := fun _ => Bool) false ih (Nat.beq n 0)) (fun _ => false) a) p

/-- A list of zeros has value zero. -/
theorem coeffValue_eq_zero : ∀ {p : List ℤ}, isZeroCoeffs p = true → coeffValue u p = 0
  | [], _ => rfl
  | .ofNat n :: p, h => by
    change Bool.rec (motive := fun _ => Bool) false (isZeroCoeffs p) (Nat.beq n 0) = true at h
    obtain ⟨h1, h2⟩ : Nat.beq n 0 = true ∧ isZeroCoeffs p = true := by
      cases h1 : Nat.beq n 0 <;> rw [h1] at h
      exacts [absurd h Bool.false_ne_true, ⟨rfl, h⟩]
    simp [Nat.eq_of_beq_eq_true h1, coeffValue_eq_zero h2]
  | .negSucc _ :: p, h => absurd h Bool.false_ne_true

/-- The value of a list as a sum over its indices. -/
theorem coeffValue_eq_sum :
    ∀ p : List ℤ, coeffValue u p = ∑ k : Fin p.length, (p[(k : ℕ)] : ℂ) * u ^ (k : ℕ)
  | [] => by simp
  | a :: p => by
    show _ = ∑ k : Fin (p.length + 1), _
    rw [Fin.sum_univ_succ, coeffValue_cons, coeffValue_eq_sum p, Finset.mul_sum]
    simp [pow_succ]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring

/-! ### Balls -/

/-- A ball in units of the precision: the centre `re + im i` and the radius. -/
structure Ball where
  /-- The real part of the centre. -/
  re : ℤ
  /-- The imaginary part of the centre. -/
  im : ℤ
  /-- The radius. -/
  rad : ℕ

namespace Ball

/-- The number `z`, measured in units of `1 / S`, lies in the ball. -/
def Contains (S : ℕ) (b : Ball) (z : ℂ) : Prop :=
  ‖z * (S : ℂ) - ((b.re : ℂ) + (b.im : ℂ) * Complex.I)‖ ≤ b.rad

/-- The ball of an integer. -/
def ofInt (S : ℕ) (a : ℤ) : Ball :=
  ⟨a * S, 0, 0⟩

/-- The sum of two balls. -/
def add (a b : Ball) : Ball :=
  ⟨a.re + b.re, a.im + b.im, a.rad + b.rad⟩

/-- The opposite ball. -/
def neg (a : Ball) : Ball :=
  ⟨-a.re, -a.im, a.rad⟩

/-- The conjugate ball. -/
def star (a : Ball) : Ball :=
  ⟨a.re, -a.im, a.rad⟩

/-- A ball that holds the products. -/
noncomputable def mul (S : ℕ) (a b : Ball) : Ball :=
  Ball.rec (motive := fun _ => Ball) (fun x y r =>
    Ball.rec (motive := fun _ => Ball) (fun x' y' r' =>
    ⟨intDiv (intSub (intMul x x') (intMul y y')) S, intDiv (intAdd (intMul x y') (intMul y x')) S,
      Nat.add (Nat.div (Nat.add (Nat.add (Nat.mul (Nat.add (intAbs x) (intAbs y)) r')
        (Nat.mul (Nat.add (intAbs x') (intAbs y')) r)) (Nat.mul r r')) S) 3⟩) b) a

/-- The parts of the ball of products. -/
theorem mul_def (S : ℕ) (a b : Ball) : mul S a b =
    ⟨(a.re * b.re - a.im * b.im) / (S : ℤ), (a.re * b.im + a.im * b.re) / (S : ℤ),
      ((a.re.natAbs + a.im.natAbs) * b.rad + (b.re.natAbs + b.im.natAbs) * a.rad + a.rad * b.rad)
        / S + 3⟩ := by
  simp only [mul, intDiv_eq, intSub_eq, intMul_eq, intAdd_eq, intAbs_eq]
  rfl

/-- All of the ball is in the right half-plane. -/
def rePos (a : Ball) : Bool :=
  decide ((a.rad : ℤ) < a.re)

/-- All of the ball is in the left half-plane. -/
def reNeg (a : Ball) : Bool :=
  decide (a.re + (a.rad : ℤ) < 0)

/-- All of the ball is in the upper half-plane. -/
def imPos (a : Ball) : Bool :=
  decide ((a.rad : ℤ) < a.im)

/-- All of the ball is in the lower half-plane. -/
def imNeg (a : Ball) : Bool :=
  decide (a.im + (a.rad : ℤ) < 0)

/-- The ball of the value of a coefficient list at a number in the ball. -/
noncomputable def horner (S : ℕ) (b : Ball) (p : List ℤ) : Ball :=
  List.rec ⟨0, 0, 0⟩ (fun a _ acc => Ball.rec (motive := fun _ => Ball)
    (fun x y r => ⟨intAdd (intMul a (Int.ofNat S)) x, y, r⟩) (b.mul S acc)) p

/-- Horner's rule, one coefficient at a time. -/
theorem horner_cons (S : ℕ) (b : Ball) (a : ℤ) (p : List ℤ) :
    b.horner S (a :: p) = (ofInt S a).add (b.mul S (b.horner S p)) := by
  show (⟨intAdd (intMul a (Int.ofNat S)) (b.mul S (b.horner S p)).re,
    (b.mul S (b.horner S p)).im, (b.mul S (b.horner S p)).rad⟩ : Ball) = _
  simp [ofInt, add, intAdd_eq, intMul_eq]

/-- A ball that holds the difference quotient of a coefficient list at two numbers of the ball. -/
noncomputable def hornerDiff (S : ℕ) (b : Ball) : List ℤ → Ball
  | [] => ⟨0, 0, 0⟩
  | _ :: p => (b.horner S p).add (b.mul S (hornerDiff S b p))

/-- Zero is not in the ball. -/
def neZero (a : Ball) : Bool :=
  a.rePos || a.reNeg || a.imPos || a.imNeg

/-- The square, in the unit in which the centre has absolute value about one: it holds positive
multiples of the squares. -/
noncomputable def scaledSquare (b : Ball) : Ball :=
  Ball.rec (motive := fun _ => Ball)
    (fun x y r => mul (Nat.add (intAbs x) (intAbs y)) ⟨x, y, r⟩ ⟨x, y, r⟩) b

theorem scaledSquare_def (b : Ball) :
    b.scaledSquare = b.mul (b.re.natAbs + b.im.natAbs) b := by
  simp only [scaledSquare, intAbs_eq]
  rfl

/-- A function at a natural number, applied once that is a literal. -/
noncomputable def forceNat {α : Type} (n : ℕ) (k : ℕ → α) : α :=
  Nat.rec (motive := fun _ => α) (k 0) (fun m _ => k (Nat.succ m)) n

theorem forceNat_eq {α : Type} (n : ℕ) (k : ℕ → α) : forceNat n k = k n := by
  cases n <;> rfl

/-- A function of the parts of a ball, applied once they are literals. -/
noncomputable def forceParts {α : Type} (b : Ball) (k : ℤ → ℤ → ℕ → α) : α :=
  Ball.rec (motive := fun _ => α) (fun x y r => forceNat r fun r =>
    Int.rec (motive := fun _ => α)
      (fun m => forceNat m fun m => Int.rec (motive := fun _ => α)
        (fun n => forceNat n fun n => k (.ofNat m) (.ofNat n) r)
        (fun n => forceNat n fun n => k (.ofNat m) (.negSucc n) r) y)
      (fun m => forceNat m fun m => Int.rec (motive := fun _ => α)
        (fun n => forceNat n fun n => k (.negSucc m) (.ofNat n) r)
        (fun n => forceNat n fun n => k (.negSucc m) (.negSucc n) r) y) x) b

theorem forceParts_eq {α : Type} (b : Ball) (k : ℤ → ℤ → ℕ → α) :
    forceParts b k = k b.re b.im b.rad := by
  rcases b with ⟨x | x, y | y, r⟩ <;> simp [forceParts, forceNat_eq]

/-- An integer is negative. -/
noncomputable def intIsNeg (x : ℤ) : Bool :=
  Int.rec (motive := fun _ => Bool) (fun _ => false) (fun _ => true) x

theorem intIsNeg_eq (x : ℤ) : intIsNeg x = decide (x < 0) := by
  rcases x with n | n <;> simp [intIsNeg]

/-- An upper bound, in units of `π / 2 ^ j`, on the argument of a number of the upper half-plane
in the ball. -/
noncomputable def argBound (j : ℕ) : Ball → ℕ :=
  Nat.rec (motive := fun _ => Ball → ℕ) (fun _ => 1)
    (fun j ih b => forceParts b fun x y r => Bool.rec (motive := fun _ => ℕ)
      (Bool.rec (motive := fun _ => ℕ) (Nat.pow 2 (Nat.succ j))
        (Nat.add (Nat.pow 2 j)
          (ih (scaledSquare ⟨x, y, r⟩).neg)) (intIsNeg (intAdd x (.ofNat r))))
      (ih (scaledSquare ⟨x, y, r⟩)) (intIsNeg (intSub (.ofNat r) x))) j

theorem argBound_zero (b : Ball) : argBound 0 b = 1 := rfl

/-- One halving in the bound on arguments. -/
theorem argBound_succ (j : ℕ) (b : Ball) : argBound (j + 1) b =
    if b.rePos then argBound j b.scaledSquare
    else if b.reNeg then 2 ^ j + argBound j b.scaledSquare.neg
    else 2 ^ (j + 1) := by
  simp only [argBound, forceParts_eq]
  simp only [intIsNeg_eq, intAdd_eq, intSub_eq, rePos, reNeg, Int.ofNat_eq_natCast, sub_neg]
  cases decide ((b.rad : ℤ) < b.re) <;> cases decide (b.re + (b.rad : ℤ) < 0) <;> rfl

variable {S : ℕ} {a b : Ball} {z w : ℂ}

/-- An integer lies in its ball. -/
theorem contains_ofInt (n : ℤ) : (ofInt S n).Contains S n := by
  simp [Contains, ofInt]

/-- Sums lie in the sum of the balls. -/
theorem Contains.add (hz : a.Contains S z) (hw : b.Contains S w) :
    (a.add b).Contains S (z + w) := by
  refine le_trans (le_of_eq_of_le (congrArg norm ?_) (norm_add_le_of_le hz hw)) (by simp [Ball.add])
  simp [Ball.add]
  ring

/-- Opposites lie in the opposite ball. -/
theorem Contains.neg (hz : a.Contains S z) : a.neg.Contains S (-z) := by
  refine le_of_eq_of_le ?_ hz
  rw [← norm_neg]
  congr 1
  simp [Ball.neg]
  ring

/-- Conjugates lie in the conjugate ball. -/
theorem Contains.star (hz : a.Contains S z) : a.star.Contains S (conj z) := by
  refine le_of_eq_of_le ?_ hz
  rw [← Complex.norm_conj]
  congr 1
  simp [Ball.star]

/-- The norm of the centre is at most the sum of the absolute values of its parts. -/
theorem norm_centre_le (a : Ball) :
    ‖(a.re : ℂ) + (a.im : ℂ) * Complex.I‖ ≤ ((a.re.natAbs + a.im.natAbs : ℕ) : ℝ) := by
  refine (norm_add_le _ _).trans ?_
  simp [Nat.cast_natAbs]

/-- The integer quotient of a division by a natural number is within one of the quotient. -/
theorem abs_div_sub_le (hS : 0 < S) (x : ℤ) : |(x : ℝ) / S - ((x / (S : ℤ) : ℤ) : ℝ)| ≤ 1 := by
  have hS' : (0 : ℝ) < S := by exact_mod_cast hS
  have e : (x : ℝ) = (x % (S : ℤ) : ℤ) + (S : ℝ) * ((x / (S : ℤ) : ℤ) : ℝ) := by
    exact_mod_cast (Int.emod_add_mul_ediv x (S : ℤ)).symm
  have h0 : (0 : ℝ) ≤ ((x % (S : ℤ) : ℤ) : ℝ) := by
    exact_mod_cast Int.emod_nonneg x (Int.natCast_ne_zero.2 hS.ne')
  have h1 : ((x % (S : ℤ) : ℤ) : ℝ) ≤ S := by
    exact_mod_cast (Int.emod_lt_of_pos x (Int.natCast_pos.2 hS)).le
  rw [e, add_div, mul_div_cancel_left₀ _ hS'.ne', add_sub_cancel_right,
    abs_of_nonneg (by positivity), div_le_one hS']
  exact h1

/-- Products lie in the product of the balls. -/
theorem Contains.mul (hS : 0 < S) (hz : a.Contains S z) (hw : b.Contains S w) :
    (a.mul S b).Contains S (z * w) := by
  have hS' : (0 : ℝ) < S := by exact_mod_cast hS
  have hSc : (S : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hS.ne'
  set A : ℂ := (a.re : ℂ) + (a.im : ℂ) * Complex.I with hA
  set B : ℂ := (b.re : ℂ) + (b.im : ℂ) * Complex.I with hB
  set δ := z * (S : ℂ) - A with hδ
  set ε := w * (S : ℂ) - B with hε
  set na := a.re.natAbs + a.im.natAbs
  set nb := b.re.natAbs + b.im.natAbs
  set X := na * b.rad + nb * a.rad + a.rad * b.rad with hX
  have h1 : ‖(A * ε + B * δ + δ * ε) / (S : ℂ)‖ ≤ ((X / S : ℕ) : ℝ) + 1 := by
    rw [norm_div, Complex.norm_natCast, div_le_iff₀ hS']
    refine le_trans ?_ (show (X : ℝ) ≤ _ from ?_)
    · push_cast [hX]
      refine norm_add_le_of_le (norm_add_le_of_le ?_ ?_) ?_ <;> rw [norm_mul]
      · exact mul_le_mul (norm_centre_le a) hw (norm_nonneg _) (Nat.cast_nonneg _)
      · exact mul_le_mul (norm_centre_le b) hz (norm_nonneg _) (Nat.cast_nonneg _)
      · exact mul_le_mul hz hw (norm_nonneg _) (Nat.cast_nonneg _)
    · exact_mod_cast ((Nat.lt_mul_div_succ X hS).le.trans_eq (Nat.mul_comm _ _))
  have h2 : ‖A * B / (S : ℂ) -
      (((a.mul S b).re : ℂ) + ((a.mul S b).im : ℂ) * Complex.I)‖ ≤ 2 := by
    have e : A * B / (S : ℂ) - (((a.mul S b).re : ℂ) + ((a.mul S b).im : ℂ) * Complex.I) =
        (((((a.re * b.re - a.im * b.im : ℤ) : ℝ) / S - ((a.mul S b).re : ℝ) : ℝ)) : ℂ) +
          (((((a.re * b.im + a.im * b.re : ℤ) : ℝ) / S - ((a.mul S b).im : ℝ) : ℝ)) : ℂ) *
            Complex.I := by
      simp only [mul_def]
      push_cast
      field_simp
      linear_combination (a.im * b.im : ℂ) * Complex.I_sq
    rw [e]
    refine (norm_add_le _ _).trans ?_
    simp only [mul_def, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    refine (add_le_add (abs_div_sub_le hS (a.re * b.re - a.im * b.im))
      (abs_div_sub_le hS (a.re * b.im + a.im * b.re))).trans (by norm_num)
  refine le_of_eq_of_le (congrArg norm ?_) ((norm_add_le_of_le h1 h2).trans ?_)
  · rw [hδ, hε]
    field_simp
    ring
  · simp only [mul_def]
    push_cast
    linarith

/-- Values of coefficient lists lie in the balls found by Horner's rule. -/
theorem Contains.horner (hS : 0 < S) (hz : a.Contains S z) :
    ∀ p, (a.horner S p).Contains S (coeffValue z p)
  | [] => by simp [Ball.horner, Contains]
  | n :: p => horner_cons S a n p ▸ (contains_ofInt n).add (hz.mul hS (hz.horner hS p))

/-- Difference quotients at two numbers of a ball lie in the ball of the difference quotient. -/
theorem Contains.hornerDiff (hS : 0 < S) (hz : a.Contains S z) (hw : a.Contains S w) :
    ∀ p, ∃ q, (a.hornerDiff S p).Contains S q ∧ coeffValue z p - coeffValue w p = (z - w) * q
  | [] => ⟨0, by simp [Ball.hornerDiff, Contains], by simp⟩
  | n :: p => by
    obtain ⟨q, hq, he⟩ := hz.hornerDiff hS hw p
    refine ⟨coeffValue z p + w * q, (hz.horner hS p).add (hw.mul hS hq), ?_⟩
    simp only [coeffValue_cons]
    linear_combination w * he

/-- The parts of a number differ from those of the centre by at most the radius. -/
theorem Contains.abs_re_im (hz : a.Contains S z) :
    |z.re * S - a.re| ≤ a.rad ∧ |z.im * S - a.im| ≤ a.rad := by
  constructor
  · refine le_trans (le_of_eq ?_) ((Complex.abs_re_le_norm _).trans hz)
    simp
  · refine le_trans (le_of_eq ?_) ((Complex.abs_im_le_norm _).trans hz)
    simp

/-- The real part is positive where the test says so. -/
theorem Contains.re_pos (hz : a.Contains S z) (h : a.rePos = true) : 0 < z.re := by
  have h' : (a.rad : ℝ) < a.re := by exact_mod_cast of_decide_eq_true h
  have := abs_le.1 hz.abs_re_im.1
  exact pos_of_mul_pos_left (show 0 < z.re * S by linarith) (Nat.cast_nonneg _)

/-- The real part is negative where the test says so. -/
theorem Contains.re_neg (hz : a.Contains S z) (h : a.reNeg = true) : z.re < 0 := by
  have h' : (a.re : ℝ) + a.rad < 0 := by exact_mod_cast of_decide_eq_true h
  have := abs_le.1 hz.abs_re_im.1
  exact neg_of_mul_neg_left (show z.re * S < 0 by linarith) (Nat.cast_nonneg _)

/-- The imaginary part is positive where the test says so. -/
theorem Contains.im_pos (hz : a.Contains S z) (h : a.imPos = true) : 0 < z.im := by
  have h' : (a.rad : ℝ) < a.im := by exact_mod_cast of_decide_eq_true h
  have := abs_le.1 hz.abs_re_im.2
  exact pos_of_mul_pos_left (show 0 < z.im * S by linarith) (Nat.cast_nonneg _)

/-- The imaginary part is negative where the test says so. -/
theorem Contains.im_neg (hz : a.Contains S z) (h : a.imNeg = true) : z.im < 0 := by
  have h' : (a.im : ℝ) + a.rad < 0 := by exact_mod_cast of_decide_eq_true h
  have := abs_le.1 hz.abs_re_im.2
  exact neg_of_mul_neg_left (show z.im * S < 0 by linarith) (Nat.cast_nonneg _)

/-- A number in a ball without zero is not zero. -/
theorem Contains.ne_zero (hz : a.Contains S z) (h : a.neZero = true) : z ≠ 0 := by
  intro h0
  simp only [neZero, Bool.or_eq_true] at h
  rcases h with ((h | h) | h) | h
  · simpa [h0] using hz.re_pos h
  · simpa [h0] using hz.re_neg h
  · simpa [h0] using hz.im_pos h
  · simpa [h0] using hz.im_neg h

/-- A change of the unit multiplies the number by a positive factor. -/
theorem Contains.rescale (hz : a.Contains S z) {m : ℕ} (hm : 0 < m) :
    a.Contains m (z * ((S : ℂ) / m)) := by
  refine le_of_eq_of_le ?_ hz
  rw [mul_assoc, div_mul_cancel₀ _ (Nat.cast_ne_zero.2 hm.ne' : (m : ℂ) ≠ 0)]

/-- The bound on arguments is one. -/
theorem arg_lt_argBound :
    ∀ (j : ℕ) (S : ℕ) (b : Ball) (w : ℂ), 0 < S → b.Contains S w → 0 < w.im →
      w.arg < (argBound j b : ℝ) * π / 2 ^ j := by
  intro j
  induction j with
  | zero =>
    intro S b w _ _ him
    simpa [argBound_zero] using lt_of_le_of_ne w.arg_le_pi
      fun h => him.ne' (Complex.arg_eq_pi_iff.1 h).2
  | succ j ih =>
    intro S b w hS hb him
    have h0 : 0 < w.arg := lt_of_le_of_ne (Complex.arg_nonneg_iff.2 him.le)
      fun h => him.ne' (Complex.arg_eq_zero_iff.1 h.symm).2
    have hπ := Real.pi_pos
    have hlt : w.arg < π :=
      lt_of_le_of_ne w.arg_le_pi fun h => him.ne' (Complex.arg_eq_pi_iff.1 h).2
    rw [argBound_succ]
    set m := b.re.natAbs + b.im.natAbs with hm'
    -- where the real part is off zero, the centre is not zero and the number may be rescaled
    have scaled : 0 < m → ∃ v : ℂ, b.scaledSquare.Contains m (v * v) ∧ v.arg = w.arg ∧ v ≠ 0 ∧
        v.im * w.re = v.re * w.im ∧ 0 < v.im := by
      intro hm
      obtain ⟨r, hr, he⟩ : ∃ r : ℝ, 0 < r ∧ (r : ℂ) = (S : ℂ) / m :=
        ⟨(S : ℝ) / m, div_pos (Nat.cast_pos.2 hS) (Nat.cast_pos.2 hm), by push_cast; rfl⟩
      have hw : w * ((S : ℂ) / m) = (r : ℂ) * w := by rw [he, mul_comm]
      refine ⟨_, scaledSquare_def b ▸ (hb.rescale hm).mul hm (hb.rescale hm), ?_, ?_, ?_, ?_⟩ <;>
        rw [hw]
      · exact Complex.arg_real_mul _ hr
      · exact mul_ne_zero (Complex.ofReal_ne_zero.2 hr.ne') fun h => by simp [h] at him
      · simp [mul_assoc, mul_comm w.im]
      · simpa using mul_pos hr him
    have hcentre : b.rePos = true ∨ b.reNeg = true → 0 < m := fun h => by
      simp only [rePos, reNeg, decide_eq_true_eq] at h
      omega
    split_ifs with hp hn
    · have hre := hb.re_pos hp
      obtain ⟨v, hv, hva, hv0, hdir, hvi⟩ := scaled (hcentre (Or.inl hp))
      have hhalf : w.arg < π / 2 := (le_abs_self _).trans_lt
        (Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl hre))
      have harg : (v * v).arg = v.arg + v.arg :=
        Complex.arg_mul hv0 hv0 ⟨by linarith, by linarith⟩
      have hvr : 0 < v.re := pos_of_mul_pos_left (hdir ▸ mul_pos hvi hre) him.le
      have := ih m _ (v * v) (hcentre (Or.inl hp)) hv
        (by simp only [Complex.mul_im]; nlinarith)
      rw [harg, hva] at this
      rw [pow_succ]
      field_simp at this ⊢
      nlinarith
    · have hre := hb.re_neg hn
      obtain ⟨v, hv, hva, hv0, hdir, hvi⟩ := scaled (hcentre (Or.inr hn))
      have hneg : (-v).arg = v.arg - π := Complex.arg_neg_eq_arg_sub_pi_of_im_pos hvi
      have hhalf : π / 2 < w.arg := by
        by_contra hc
        push Not at hc
        rcases Complex.arg_le_pi_div_two_iff.1 hc with h | h <;> linarith
      have harg : (v * -v).arg = v.arg + (-v).arg :=
        Complex.arg_mul hv0 (neg_ne_zero.2 hv0) ⟨by linarith, by linarith⟩
      have hmem : b.scaledSquare.neg.Contains m (v * -v) := by
        rw [mul_neg]
        exact hv.neg
      have hvr : v.re < 0 := neg_of_mul_neg_left (hdir ▸ mul_neg_of_pos_of_neg hvi hre) him.le
      have := ih m _ (v * -v) (hcentre (Or.inr hn)) hmem
        (by simp only [mul_neg, Complex.neg_im, Complex.mul_im]; nlinarith)
      rw [harg, hneg, hva] at this
      push_cast
      rw [pow_succ]
      field_simp at this ⊢
      nlinarith
    · push_cast
      rw [mul_div_assoc, mul_div_cancel₀ _ (by positivity)]
      exact hlt

end Ball

/-! ### Fractions -/

/-- The value of a fraction of two coefficient lists. -/
noncomputable def fracValue (u : ℂ) (x : List ℤ × List ℤ) : ℂ :=
  coeffValue u x.1 / coeffValue u x.2

/-- A quotient is a positive multiple of the product with the conjugate. -/
theorem exists_div_eq {z w : ℂ} (hw : w ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ z / w = (r : ℂ) * (z * conj w) := by
  refine ⟨(Complex.normSq w)⁻¹, inv_pos.2 (Complex.normSq_pos.2 hw), ?_⟩
  rw [Complex.ofReal_inv, ← Complex.mul_conj]
  have hw' : conj w ≠ 0 := by simpa using hw
  field_simp

/-! ### The root -/

/-- A relation `u ^ d = ∑ rel k * u ^ k` and a ball for the root, in units of `2 ^ (-prec)`. -/
structure RootData where
  /-- The coefficients of `u ^ d`. -/
  rel : List ℤ
  /-- The precision. -/
  prec : ℕ
  /-- The centre of the ball of the root. -/
  centre : ℤ × ℤ
  /-- The radius of the ball of the root. -/
  radius : ℕ

namespace RootData

variable (R : RootData)

/-- The unit of the balls is the inverse of this. -/
def scale : ℕ :=
  2 ^ R.prec

/-- The unit is positive. -/
theorem scale_pos : 0 < R.scale :=
  Nat.two_pow_pos _

/-- The ball of the root. -/
def rootBall : Ball :=
  ⟨R.centre.1, R.centre.2, R.radius⟩

/-- The number satisfies the relation and lies in the ball. -/
structure IsRoot (R : RootData) (u : ℂ) : Prop where
  rel_eq : u ^ R.rel.length = coeffValue u R.rel
  mem : R.rootBall.Contains R.scale u

/-- The list of `u` times an element, reduced by the relation. -/
noncomputable def shift (q : List ℤ) : List ℤ :=
  bif Nat.beq (numCoeffs q) (numCoeffs R.rel) then
    axpyCoeffs (lastCoeff q) R.rel (0 :: initCoeffs q)
  else 0 :: q

/-- A list with evaluated numbers, by the recursors. -/
noncomputable def forceCoeffs (p : List ℤ) : (List ℤ → List ℤ) → List ℤ :=
  List.rec (motive := fun _ => (List ℤ → List ℤ) → List ℤ) (fun k => k [])
    (fun a _ ih k => Int.rec (motive := fun _ => List ℤ)
      (fun n => Nat.rec (motive := fun _ => List ℤ) (ih fun r => k (.ofNat 0 :: r))
        (fun m _ => ih fun r => k (.ofNat (Nat.succ m) :: r)) n)
      (fun n => Nat.rec (motive := fun _ => List ℤ) (ih fun r => k (.negSucc 0 :: r))
        (fun m _ => ih fun r => k (.negSucc (Nat.succ m) :: r)) n) a) p

/-- Evaluation changes nothing. -/
theorem forceCoeffs_eq : ∀ p k, forceCoeffs p k = k p
  | [], _ => rfl
  | (.ofNat 0) :: p, _ => forceCoeffs_eq p _
  | (.ofNat (_ + 1)) :: p, _ => forceCoeffs_eq p _
  | (.negSucc 0) :: p, _ => forceCoeffs_eq p _
  | (.negSucc (_ + 1)) :: p, _ => forceCoeffs_eq p _

/-- The list of a product, reduced by the relation. -/
noncomputable def mulElt (p q : List ℤ) : List ℤ :=
  forceCoeffs p fun p => forceCoeffs q fun q =>
    forceCoeffs (List.rec [] (fun a _ acc => axpyCoeffs a q (R.shift acc)) p) fun r => r

/-- The list of a difference. -/
noncomputable def subElt (p q : List ℤ) : List ℤ :=
  axpyCoeffs (-1) q p

/-- Two elements have the same list. -/
noncomputable def eqElt (p q : List ℤ) : Bool :=
  isZeroCoeffs (subElt p q)

/-- The ball of the value of a list. -/
noncomputable def eltBall (p : List ℤ) : Ball :=
  R.rootBall.horner R.scale p

/-- The test that the ball holds one root at most. -/
noncomputable def rootUnique : Bool :=
  (R.rootBall.hornerDiff R.scale (smulCoeffs (-1) R.rel ++ [1])).neZero

/-- The bound on the value of the relation at the centre that yields a root in the ball. -/
noncomputable def hasRoot : Bool :=
  let v := (⟨R.centre.1, R.centre.2, 0⟩ : Ball).horner R.scale (smulCoeffs (-1) R.rel ++ [1])
  decide (0 < R.rel.length) &&
    decide ((v.re.natAbs + v.im.natAbs + v.rad) * R.scale ^ (R.rel.length - 1)
      ≤ R.radius ^ R.rel.length)

variable {R} {u : ℂ}

/-- The value of a shifted list. -/
theorem IsRoot.coeffValue_shift (h : R.IsRoot u) (q : List ℤ) :
    coeffValue u (R.shift q) = u * coeffValue u q := by
  simp only [shift, Bool.cond_eq_ite, Nat.beq_eq, numCoeffs_eq, initCoeffs_eq, lastCoeff_eq]
  split_ifs with hq
  · rcases q.eq_nil_or_concat with rfl | ⟨l, t, rfl⟩
    · have : R.rel = [] := List.length_eq_zero_iff.1 hq.symm
      simp [this, coeffValue_axpyCoeffs]
    · rw [coeffValue_axpyCoeffs, ← h.rel_eq, ← hq]
      simp [coeffValue_append, pow_succ]
      ring
  · simp

/-- The value of a product of lists. -/
theorem IsRoot.coeffValue_mulElt (h : R.IsRoot u) :
    ∀ p q, coeffValue u (R.mulElt p q) = coeffValue u p * coeffValue u q
  | [], q => by simp [mulElt, forceCoeffs_eq]
  | a :: p, q => by
    have ih := h.coeffValue_mulElt p q
    simp only [mulElt, forceCoeffs_eq] at ih ⊢
    simp [coeffValue_axpyCoeffs, h.coeffValue_shift, ih]
    ring

/-- The value of a difference of lists. -/
theorem coeffValue_subElt (p q : List ℤ) :
    coeffValue u (subElt p q) = coeffValue u p - coeffValue u q := by
  simp [subElt, coeffValue_axpyCoeffs, sub_eq_add_neg, add_comm]

/-- Lists found equal have equal values. -/
theorem coeffValue_eq_of_eqElt {p q : List ℤ} (h : eqElt p q = true) :
    coeffValue u p = coeffValue u q :=
  sub_eq_zero.1 ((coeffValue_subElt p q).symm.trans (coeffValue_eq_zero u h))

/-- The value of a list lies in its ball. -/
theorem IsRoot.contains_eltBall (h : R.IsRoot u) (p : List ℤ) :
    (R.eltBall p).Contains R.scale (coeffValue u p) :=
  h.mem.horner R.scale_pos p

/-- The ball with the signs and the argument of a fraction. -/
noncomputable def fracBall (R : RootData) (x : List ℤ × List ℤ) : Ball :=
  (R.eltBall x.1).mul R.scale (R.eltBall x.2).star

/-- The number that the ball of a fraction holds. -/
theorem IsRoot.contains_fracBall (h : R.IsRoot u) (x : List ℤ × List ℤ) :
    (R.fracBall x).Contains R.scale (coeffValue u x.1 * conj (coeffValue u x.2)) :=
  (h.contains_eltBall x.1).mul R.scale_pos (h.contains_eltBall x.2).star

/-- Where the ball of a fraction is off the real axis, the denominator is not zero. -/
theorem IsRoot.den_ne_zero (h : R.IsRoot u) {x : List ℤ × List ℤ}
    (hb : (R.fracBall x).imPos = true ∨ (R.fracBall x).imNeg = true) : coeffValue u x.2 ≠ 0 :=
  fun h0 => by
    rcases hb with hb | hb
    · simpa [h0] using (h.contains_fracBall x).im_pos hb
    · simpa [h0] using (h.contains_fracBall x).im_neg hb

/-- Where the ball of a fraction is off the real axis, so is the fraction. -/
theorem IsRoot.im_fracValue (h : R.IsRoot u) (x : List ℤ × List ℤ) :
    ((R.fracBall x).imPos = true → 0 < (fracValue u x).im) ∧
      ((R.fracBall x).imNeg = true → (fracValue u x).im < 0) := by
  refine ⟨fun hp => ?_, fun hn => ?_⟩
  · obtain ⟨r, hr, he⟩ := exists_div_eq (z := coeffValue u x.1) (h.den_ne_zero (.inl hp))
    rw [fracValue, he, Complex.im_ofReal_mul]
    exact mul_pos hr ((h.contains_fracBall x).im_pos hp)
  · obtain ⟨r, hr, he⟩ := exists_div_eq (z := coeffValue u x.1) (h.den_ne_zero (.inr hn))
    rw [fracValue, he, Complex.im_ofReal_mul]
    exact mul_neg_of_pos_of_neg hr ((h.contains_fracBall x).im_neg hn)

/-- A ball that passes the test holds one root at most. -/
theorem IsRoot.eq (h : R.IsRoot u) {v : ℂ} (hv : R.IsRoot v) (hR : R.rootUnique = true) :
    u = v := by
  obtain ⟨q, hq, he⟩ :=
    h.mem.hornerDiff R.scale_pos hv.mem (smulCoeffs (-1) R.rel ++ [1])
  have hval : ∀ x, R.IsRoot x → coeffValue x (smulCoeffs (-1) R.rel ++ [1]) = 0 := fun x hx => by
    rw [coeffValue_append, coeffValue_smulCoeffs]
    simp [hx.rel_eq]
  rw [hval u h, hval v hv, sub_zero, eq_comm, mul_eq_zero] at he
  exact sub_eq_zero.1 (he.resolve_right (hq.ne_zero hR))

/-- A ball with a small value of the relation at its centre has a root. -/
theorem exists_isRoot (h : R.hasRoot = true) : ∃ u, R.IsRoot u := by
  simp only [hasRoot, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hn, hb⟩ := h
  set n := R.rel.length with hn'
  set S := R.scale
  have hS : (0 : ℝ) < S := by exact_mod_cast R.scale_pos
  set p := smulCoeffs (-1) R.rel ++ [1] with hp
  have hval : ∀ x, coeffValue x p = x ^ n - coeffValue x R.rel := fun x => by
    rw [hp, coeffValue_append, coeffValue_smulCoeffs]
    simp [hn']
    ring
  -- the monic polynomial of the relation
  let P : Polynomial ℂ := Polynomial.X ^ n -
    ∑ k : Fin n, Polynomial.C (R.rel[(k : ℕ)] : ℂ) * Polynomial.X ^ (k : ℕ)
  have hdeg : (∑ k : Fin n, Polynomial.C (R.rel[(k : ℕ)] : ℂ) *
      Polynomial.X ^ (k : ℕ)).degree < (n : WithBot ℕ) :=
    Polynomial.degree_sum_fin_lt _
  have hmon : P.Monic := Polynomial.monic_X_pow_sub hdeg
  have heval : ∀ x, P.eval x = x ^ n - coeffValue x R.rel := fun x => by
    simp only [P, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C]
    rw [coeffValue_eq_sum]
  set c : ℂ := ((R.centre.1 : ℂ) + (R.centre.2 : ℂ) * Complex.I) / (S : ℂ)
  have hc : (⟨R.centre.1, R.centre.2, 0⟩ : Ball).Contains S c := by
    have : (S : ℂ) ≠ 0 := Nat.cast_ne_zero.2 R.scale_pos.ne'
    simp [Ball.Contains, c, div_mul_cancel₀ _ this]
  set v := (⟨R.centre.1, R.centre.2, 0⟩ : Ball).horner S p
  have hv : v.Contains S (coeffValue c p) := hc.horner R.scale_pos p
  have hbound : ‖P.eval c‖ * (S : ℝ) ^ n ≤ (R.radius : ℝ) ^ n := by
    have h1 : ‖P.eval c * (S : ℂ)‖ ≤ ((v.re.natAbs + v.im.natAbs : ℕ) : ℝ) + v.rad := by
      rw [heval, ← hval]
      refine le_trans ?_ (add_le_add (Ball.norm_centre_le v) hv)
      exact norm_le_norm_add_norm_sub' _ _
    rw [norm_mul, Complex.norm_natCast] at h1
    have h2 : (((v.re.natAbs + v.im.natAbs : ℕ) : ℝ) + v.rad) * (S : ℝ) ^ (n - 1) ≤
        (R.radius : ℝ) ^ n := by exact_mod_cast hb
    refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_right h1 (by positivity)).trans h2)
    rw [mul_assoc, ← pow_succ', Nat.sub_add_cancel hn]
  have hsplit : P.Splits := IsAlgClosed.splits P
  have hcard : P.roots.card = n := by
    rw [← hsplit.natDegree_eq_card_roots]
    exact Polynomial.natDegree_eq_of_degree_eq_some
      ((Polynomial.degree_sub_eq_left_of_degree_lt (by simpa using hdeg)).trans (by simp))
  obtain ⟨r, hr, hrc⟩ : ∃ r ∈ P.roots, ‖c - r‖ * S ≤ R.radius := by
    by_contra! hall
    have key : ∀ m : Multiset ℂ, (∀ r ∈ m, (R.radius : ℝ) < ‖c - r‖ * S) → 0 < Multiset.card m →
        (R.radius : ℝ) ^ Multiset.card m <
          ‖(m.map fun r => c - r).prod‖ * (S : ℝ) ^ Multiset.card m := by
      intro m
      induction m using Multiset.induction with
      | empty => simp
      | cons r m ih =>
        intro hm _
        obtain ⟨hr, hm⟩ := Multiset.forall_mem_cons.1 hm
        simp only [Multiset.card_cons, Multiset.map_cons, Multiset.prod_cons, norm_mul]
        rcases (Multiset.card m).eq_zero_or_pos with h0 | h0
        · simpa [h0, Multiset.card_eq_zero.1 h0] using hr
        · rw [pow_succ', pow_succ', mul_mul_mul_comm]
          exact mul_lt_mul'' hr (ih hm h0) (Nat.cast_nonneg _) (by positivity)
    have := key P.roots hall (by omega)
    rw [← hsplit.eval_eq_prod_roots_of_monic hmon, hcard] at this
    linarith
  refine ⟨r, ⟨?_, ?_⟩⟩
  · exact sub_eq_zero.1 ((heval r).symm.trans (Polynomial.isRoot_of_mem_roots hr))
  · refine le_of_eq_of_le ?_ hrc
    have : (S : ℂ) ≠ 0 := Nat.cast_ne_zero.2 R.scale_pos.ne'
    rw [show r * (R.scale : ℂ) - ((R.rootBall.re : ℂ) + (R.rootBall.im : ℂ) * Complex.I) =
      -((c - r) * (S : ℂ)) by simp [c, rootBall, sub_mul, div_mul_cancel₀ _ this, S],
      norm_neg, norm_mul, Complex.norm_natCast]

end RootData

end VolumeConjecture.Expansion
