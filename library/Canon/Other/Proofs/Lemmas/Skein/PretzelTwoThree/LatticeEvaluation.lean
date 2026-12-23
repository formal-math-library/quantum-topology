import Canon.Other.Proofs.Lemmas.Skein.PretzelTwoThree.LatticeValues

/-!
# The lattices and their relations with all loops trivial

In the three-sphere the loops `x`, `y` and `z` are trivial and take the value `δ = -A² - A⁻²`.
With these values the curves of the graph lattice are unknots with the framing of their turns,
those of the meridian lattice are unknots, and both families of relations vanish. So a relation
known up to a framing factor has it equal to `1`.

## Main definitions

* `Canon.PretzelTwoThree.loopEvaluation`

## Main results

* `Canon.PretzelTwoThree.loopEvaluation_graphBeside`
* `Canon.PretzelTwoThree.loopEvaluation_meridianBeside`
* `Canon.PretzelTwoThree.loopEvaluation_bandRelation`
* `Canon.PretzelTwoThree.loopEvaluation_meridianRelation`
-/

noncomputable section

open Polynomial
open Canon.Polynomial

namespace Canon.PretzelTwoThree

variable {R : Type*} [CommRing R] (A : Rˣ)

/-- Both variables set to the value of a trivial loop. -/
def loopEvaluation : R[X][X] →ₐ[R] R :=
  aevalTower (aeval (-(A : R) ^ 2 - (↑A⁻¹ : R) ^ 2)) (-(A : R) ^ 2 - (↑A⁻¹ : R) ^ 2)

@[simp] theorem loopEvaluation_X : loopEvaluation A X = (-(A : R) ^ 2 - (↑A⁻¹ : R) ^ 2) :=
  aevalTower_X _ _

@[simp] theorem loopEvaluation_C_X : loopEvaluation A (C X) = (-(A : R) ^ 2 - (↑A⁻¹ : R) ^ 2) :=
  (aevalTower_C _ _ _).trans (aeval_X _)

@[simp] theorem loopEvaluation_C_C (c : R) : loopEvaluation A (C (C c)) = c :=
  (aevalTower_C _ _ _).trans (aeval_C _ _)

@[simp] theorem loopEvaluation_monomialPair (a b : ℕ) :
    loopEvaluation A (monomialPair R a b) = (-(A : R) ^ 2 - (↑A⁻¹ : R) ^ 2) ^ (a + b) := by
  rw [monomialPair, map_mul, map_pow C, map_pow, map_pow, loopEvaluation_C_X, loopEvaluation_X,
    pow_add]

/-- A graph curve is an unknot with one kink for each turn. -/
theorem loopEvaluation_graphValue (i j : ℤ) :
    loopEvaluation A (graphValue A (-(A : R) ^ 2 - (↑A⁻¹ : R) ^ 2) i j) =
        (-(A : R) ^ 2 - (↑A⁻¹ : R) ^ 2) * ↑((-A ^ 3 : Rˣ) ^ (i + j)) := by
  set u : Rˣ := -A ^ 3 with hu
  have e : (↑A⁻¹ : R) * ↑(u ^ (1 : ℤ)) + (A : R) * ↑(u ^ (-1 : ℤ)) =
      (-(A : R) ^ 2 - (↑A⁻¹ : R) ^ 2) := by
    simp [hu, mul_neg]
    linear_combination (-(A : R) ^ 2) * A.inv_mul - (↑A⁻¹ : R) ^ 2 * A.mul_inv
  have hA : (A : R) ^ 2 * (↑A⁻¹ : R) ^ 2 = 1 := by rw [← mul_pow, A.mul_inv, one_pow]
  have step : ∀ k : ℤ, (-(A : R) ^ 2 - (↑A⁻¹ : R) ^ 2) *
      ((-(A : R) ^ 2 - (↑A⁻¹ : R) ^ 2) * ↑(u ^ k)) =
      (↑A⁻¹ : R) * ((-(A : R) ^ 2 - (↑A⁻¹ : R) ^ 2) * ↑(u ^ (k + 1))) + (A : R) *
        ((-(A : R) ^ 2 - (↑A⁻¹ : R) ^ 2) * ↑(u ^ (k - 1))) := fun k => by
    rw [zpow_add, zpow_sub, Units.val_mul, Units.val_mul]
    simp only [zpow_neg_one, zpow_one] at e
    simp only [zpow_one]
    linear_combination (-((-(A : R) ^ 2 - (↑A⁻¹ : R) ^ 2) * ↑(u ^ k))) * e
  have key := eq_mul_graphValue (A := A) (x := (-(A : R) ^ 2 - (↑A⁻¹ : R) ^ 2))
      (loopEvaluation A).toLinearMap
    (fun i j a b => (-(A : R) ^ 2 - (↑A⁻¹ : R) ^ 2) ^ (a + b) *
      ((-(A : R) ^ 2 - (↑A⁻¹ : R) ^ 2) * ↑(u ^ (i + j))))
    (fun i j a b => by
      simp only [smul_eq_mul, show i + 1 + j = i + j + 1 by ring,
        show i - 1 + j = i + j - 1 by ring, show a + 1 + b = a + b + 1 by ring, pow_succ]
      linear_combination (-(A : R) ^ 2 - (↑A⁻¹ : R) ^ 2) ^ (a + b) * step (i + j))
    (fun i j a b => by
      simp only [smul_eq_mul, ← add_assoc, ← add_sub_assoc, pow_succ]
      linear_combination (-(A : R) ^ 2 - (↑A⁻¹ : R) ^ 2) ^ (a + b) * step (i + j))
    (fun a b => by
      simp [graphValue, latticeSeq_zero, loopValue])
    (fun a b => by
      simp [graphValue, latticeSeq_zero, latticeSeq_one, loopValue, hu]
      ring)
    (fun a b => by
      simp [graphValue, latticeSeq_zero, latticeSeq_one, loopValue, hu]
      ring)
    (fun a b => by
      simp [graphValue, latticeSeq_one, hu, zpow_ofNat, sq]
      linear_combination
          ((-(A : R) ^ 2 - (↑A⁻¹ : R) ^ 2) ^ a * (-(A : R) ^ 2 - (↑A⁻¹ : R) ^ 2) ^ b *
          ((A : R) ^ 2 * (↑A⁻¹ : R) ^ 2 + (A : R) ^ 4)) * hA)
    i j 0 0
  simpa [monomialPair_zero] using key.symm

/-- An inner core changes the turns by one in either direction with the opposite weights. -/
theorem loopEvaluation_graphBeside (v : ℤ × ℤ) (a b : ℕ) :
    loopEvaluation A (graphBeside A (-(A : R) ^ 2 - (↑A⁻¹ : R) ^ 2) v (monomialPair R a b)) =
      (-(A : R) ^ 2 - (↑A⁻¹ : R) ^ 2) * ↑((-A ^ 3 : Rˣ) ^ (v.1 + v.2)) *
        (-(A : R) ^ 4 - (↑A⁻¹ : R) ^ 4) ^ (a + b) := by
  set u : Rˣ := -A ^ 3 with hu
  set e := -(A : R) ^ 4 - (↑A⁻¹ : R) ^ 4 with he
  have step : ∀ k : ℤ, e * ((-(A : R) ^ 2 - (↑A⁻¹ : R) ^ 2) * ↑(u ^ k)) =
      (A : R) * ((-(A : R) ^ 2 - (↑A⁻¹ : R) ^ 2) * ↑(u ^ (k + 1))) + (↑A⁻¹ : R) *
        ((-(A : R) ^ 2 - (↑A⁻¹ : R) ^ 2) * ↑(u ^ (k - 1))) := fun k => by
    rw [zpow_add, zpow_sub, Units.val_mul, Units.val_mul]
    simp [hu, he]
    ring
  refine (eq_graphBeside (A := A) (x := (-(A : R) ^ 2 - (↑A⁻¹ : R) ^ 2))
      (loopEvaluation A).toLinearMap
    (fun i j a b => (-(A : R) ^ 2 - (↑A⁻¹ : R) ^ 2) * ↑(u ^ (i + j)) * e ^ (a + b))
    (fun i j a b => by
      simp only [smul_eq_mul, show i + 1 + j = i + j + 1 by ring,
        show i - 1 + j = i + j - 1 by ring, show a + 1 + b = a + b + 1 by ring, pow_succ]
      linear_combination e ^ (a + b) * step (i + j))
    (fun i j a b => by
      simp only [smul_eq_mul, ← add_assoc, ← add_sub_assoc, pow_succ]
      linear_combination e ^ (a + b) * step (i + j))
    (fun i j => by simpa using (loopEvaluation_graphValue A i j).symm) v.1 v.2 a b).symm

/-- The band relation vanishes with all loops trivial. -/
theorem loopEvaluation_bandRelation (n : ℤ) (f : R[X][X]) :
    loopEvaluation A (bandRelation A (-(A : R) ^ 2 - (↑A⁻¹ : R) ^ 2) n f) = 0 := by
  rw [eq_sum_monomialPair f]
  simp only [map_sum, map_smul]
  refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun a _ => ?_
  simp only [bandRelation, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply, map_sub,
    map_add, map_smul, loopEvaluation_graphBeside, smul_eq_mul]
  rw [show n - 1 + 1 = n by ring, show n - 2 + 2 = n by ring, show n - 3 + 2 = n - 1 by ring,
    zpow_sub, Units.val_mul]
  simp
  ring_nf
  linear_combination ((f.coeff b).coeff a * ↑((-A ^ 3 : Rˣ) ^ n) *
    (-(↑A⁻¹ : R) ^ 4 - (A : R) ^ 4) ^ a * (-(↑A⁻¹ : R) ^ 4 - (A : R) ^ 4) ^ b *
      ((A : R) ^ 3 + (↑A⁻¹ : R) ^ 2 * A)) * A.mul_inv

theorem loopEvaluation_pairValue (k : ℤ) :
    loopEvaluation A (pairValue (-(A : R) ^ 2 - (↑A⁻¹ : R) ^ 2) k) = 2 *
        (-(A : R) ^ 2 - (↑A⁻¹ : R) ^ 2) ^ 2 := by
  unfold pairValue
  split_ifs <;> simp [map_mul C, map_add C] <;> ring

/-- A meridian curve is an unknot. -/
theorem loopEvaluation_meridianValue (k : ℤ) : loopEvaluation A
    (meridianValue A (-(A : R) ^ 2 - (↑A⁻¹ : R) ^ 2) k) = (-(A : R) ^ 2 - (↑A⁻¹ : R) ^ 2) := by
  have hA : (A : R) ^ 2 * (↑A⁻¹ : R) ^ 2 = 1 := by rw [← mul_pow, A.mul_inv, one_pow]
  have hs := fun k => congrArg (loopEvaluation A)
      (meridianValue_succ (A := A) (x := (-(A : R) ^ 2 - (↑A⁻¹ : R) ^ 2)) k)
  simp only [map_mul, map_sub, loopEvaluation_C_C, loopEvaluation_X, loopEvaluation_pairValue] at hs
  refine forall_of_consecutive
      (p := fun k => loopEvaluation A (meridianValue A (-(A : R) ^ 2 - (↑A⁻¹ : R) ^ 2) k) =
      (-(A : R) ^ 2 - (↑A⁻¹ : R) ^ 2)) (-3)
    ?_ ?_ (fun k hm hk => ?_) (fun k hp' hk => ?_) k
  · exact loopEvaluation_C_C A (-(A : R) ^ 2 - (↑A⁻¹ : R) ^ 2)
  · rw [show meridianValue A (-(A : R) ^ 2 - (↑A⁻¹ : R) ^ 2) (-3 + 1) =
      C (C (-(A : R) ^ 4)) * X + C (C (-(A : R) ^ 2 * (-(A : R) ^ 2 - (↑A⁻¹ : R) ^ 2)) * X) from
          rfl, map_add, map_mul,
      map_mul C, map_mul, loopEvaluation_C_C, loopEvaluation_C_C, loopEvaluation_X,
      loopEvaluation_C_X]
    linear_combination (-(A : R) ^ 2 - (↑A⁻¹ : R) ^ 2) * hA
  · rw [hs, hm, hk]
    linear_combination (-(A : R) ^ 2 - (↑A⁻¹ : R) ^ 2) * hA
  · have h := hs k
    rw [hk, hp'] at h
    calc loopEvaluation A (meridianValue A (-(A : R) ^ 2 - (↑A⁻¹ : R) ^ 2) (k - 1))
        = loopEvaluation A (meridianValue A (-(A : R) ^ 2 - (↑A⁻¹ : R) ^ 2) (k - 1)) *
            ((A : R) ^ 2 * (↑A⁻¹ : R) ^ 2) ^ 2 := by
          rw [hA, one_pow, mul_one]
      _ = (-(A : R) ^ 2 - (↑A⁻¹ : R) ^ 2) := by
          linear_combination ((↑A⁻¹ : R) ^ 2) ^ 2 * h + (-(A : R) ^ 2 * ((A : R) ^ 2 *
            (↑A⁻¹ : R) ^ 2 + 1) - 2 * (↑A⁻¹ : R) ^ 2 * ((A : R) ^ 2 * (↑A⁻¹ : R) ^ 2 + 1) -
              (↑A⁻¹ : R) ^ 6 + (↑A⁻¹ : R) ^ 2) * hA

/-- A meridian curve and inner cores are split with all loops trivial. -/
theorem loopEvaluation_meridianBeside (k : ℤ) (b : ℕ) :
    loopEvaluation A (meridianBeside A (-(A : R) ^ 2 - (↑A⁻¹ : R) ^ 2) k b) =
        (-(A : R) ^ 2 - (↑A⁻¹ : R) ^ 2) ^ (b + 1) := by
  induction b generalizing k with
  | zero => rw [meridianBeside, loopEvaluation_meridianValue, zero_add, pow_one]
  | succ b ih =>
    simp only [meridianBeside, map_add, map_mul, map_pow, loopEvaluation_C_C, loopEvaluation_X, ih,
      loopEvaluation_pairValue]
    ring

/-- The meridian relation vanishes with all loops trivial. -/
theorem loopEvaluation_meridianRelation (b : ℕ) :
    loopEvaluation A (meridianRelation A (-(A : R) ^ 2 - (↑A⁻¹ : R) ^ 2) b) = 0 := by
  rw [meridianRelation, map_sub, loopEvaluation_meridianBeside, map_mul, map_pow,
    loopEvaluation_C_C, loopEvaluation_X, pow_succ']
  exact sub_self _

end Canon.PretzelTwoThree

end
