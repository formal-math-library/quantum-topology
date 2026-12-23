import Mathlib.Algebra.Algebra.Hom
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Tactic.FinCases

/-!
# The defining relations of the unrolled quantum group of `sl₂` at a root of unity

For a natural number `r` put `q ^ x = exp (π i x / r)`. The restricted unrolled quantum group has
generators `E`, `F`, `H`, `K`, `K⁻¹` in which `H` behaves as a logarithm of `K` and the `r`-th powers
of `E` and `F` vanish.

## Main definitions

* `Canon.qPow`, `Canon.qBracket`: the complex numbers `q ^ x` and `{x} = q ^ x - q ^ (-x)`.
* `Canon.UnrolledQuantumGroup.Rel`: the defining relations, read in any complex algebra.
-/

noncomputable section

open Complex

namespace Canon

/-- The complex power `q ^ x = exp (π i x / r)` of the root of unity `q = exp (π i / r)`.


-/
def qPow (r : ℕ) (x : ℂ) : ℂ := exp (Real.pi * I * x / r)

/-- The bracket `{x} = q ^ x - q ^ (-x)`.


-/
def qBracket (r : ℕ) (x : ℂ) : ℂ := qPow r x - qPow r (-x)

lemma qPow_ne_zero (r : ℕ) (x : ℂ) : qPow r x ≠ 0 := exp_ne_zero _

@[simp] lemma qPow_zero (r : ℕ) : qPow r 0 = 1 := by simp [qPow]

lemma qPow_add (r : ℕ) (x y : ℂ) : qPow r (x + y) = qPow r x * qPow r y := by
  rw [qPow, qPow, qPow, ← exp_add]; ring_nf

lemma qPow_neg (r : ℕ) (x : ℂ) : qPow r (-x) = (qPow r x)⁻¹ := by
  rw [qPow, qPow, ← exp_neg]; ring_nf

namespace UnrolledQuantumGroup

/-- The defining relations, read at elements `e`, `f`, `h`, `κ`, `κ'` of a complex algebra: the
pairs of a left-hand and a right-hand side.


-/
inductive Rel (r : ℕ) {A : Type*} [Ring A] [Algebra ℂ A] (e f h κ κ' : A) : A → A → Prop
  | K_mul_Kinv : Rel r e f h κ κ' (κ * κ') 1
  | Kinv_mul_K : Rel r e f h κ κ' (κ' * κ) 1
  | H_mul_K : Rel r e f h κ κ' (h * κ) (κ * h)
  | H_mul_Kinv : Rel r e f h κ κ' (h * κ') (κ' * h)
  | H_E : Rel r e f h κ κ' (h * e - e * h) ((2 : ℂ) • e)
  | H_F : Rel r e f h κ κ' (h * f - f * h) (-((2 : ℂ) • f))
  | K_E : Rel r e f h κ κ' (κ * e * κ') (qPow r 2 • e)
  | K_F : Rel r e f h κ κ' (κ * f * κ') (qPow r (-2) • f)
  | E_F : Rel r e f h κ κ' (e * f - f * e) ((qBracket r 1)⁻¹ • (κ - κ'))
  | E_pow : Rel r e f h κ κ' (e ^ r) 0
  | F_pow : Rel r e f h κ κ' (f ^ r) 0

lemma Rel.map {r : ℕ} {A B : Type*} [Ring A] [Algebra ℂ A] [Ring B] [Algebra ℂ B]
    (φ : A →ₐ[ℂ] B) {e f h κ κ' a b : A} (hab : Rel r e f h κ κ' a b) :
    Rel r (φ e) (φ f) (φ h) (φ κ) (φ κ') (φ a) (φ b) := by
  cases hab <;> simp only [map_mul, map_sub, map_neg, map_smul, map_pow, map_one, map_zero] <;>
    constructor

end UnrolledQuantumGroup

end Canon
