import Canon.Other.Proofs.Lemmas.QuantumInvariant.TwistMonodromy.TorusPair
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-!
# Raising and lowering operators of the punctured torus

Let `q = A²`. For a pair satisfying the relations of the punctured torus with the loop round the
puncture acting by `-(q⁴ + q⁻⁴)`, the second element maps the eigenspace of the first at the label
`k`, eigenvalue `-(qᵏ + q⁻ᵏ)`, into those at the labels `k + 1` and `k - 1`.

## Main results

* `Canon.TwistMonodromy.IsTorusPair.smul_step_step`: up and back down is an explicit scalar;
* `Canon.TwistMonodromy.IsTorusPair.smul_eq_zero_of_step_neg`: a constraint on an eigenvector
  that has no step down.
-/

noncomputable section

namespace Canon.TwistMonodromy

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {A : ℂˣ} {e : ℂ} {k : ℤ}

/-- The difference `q ^ k - q ^ -k`, with `q = A²`. -/
def labelBracket (A : ℂˣ) (k : ℤ) : ℂ :=
  ((A : ℂ) ^ 2) ^ k - ((A : ℂ) ^ 2) ^ (-k)

/-- The eigenvalue `-(q ^ k + q ^ -k)` of the label `k`, with `q = A²`. -/
def labelEigenvalue (A : ℂˣ) (k : ℤ) : ℂ :=
  -(((A : ℂ) ^ 2) ^ k + ((A : ℂ) ^ 2) ^ (-k))

theorem labelBracket_neg (A : ℂˣ) (k : ℤ) : labelBracket A (-k) = -labelBracket A k := by
  simp [labelBracket]

theorem labelEigenvalue_neg (A : ℂˣ) (k : ℤ) : labelEigenvalue A (-k) = labelEigenvalue A k := by
  simp [labelEigenvalue, add_comm]

theorem labelBracket_one (A : ℂˣ) : labelBracket A 1 = (A : ℂ) ^ 2 - ((A : ℂ) ^ 2)⁻¹ := by
  simp [labelBracket]

/-- The eigenvalues at two labels two apart differ by a product of brackets. -/
theorem labelEigenvalue_sub (A : ℂˣ) (k : ℤ) :
    labelEigenvalue A (k + 1) - labelEigenvalue A (k - 1) =
      -(labelBracket A k * labelBracket A 1) := by
  have hq : (A : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 A.ne_zero
  simp only [labelEigenvalue, labelBracket, zpow_neg, zpow_add_one₀ hq, zpow_sub_one₀ hq,
    zpow_one]
  have := zpow_ne_zero k hq
  field_simp
  ring

/-- The step from the label `k` to the label `k + 1`. -/
def labelStep (A : ℂˣ) (a b : Module.End ℂ V) (k : ℤ) : Module.End ℂ V :=
  (-(labelBracket A k * labelBracket A 1))⁻¹ • (a * b - labelEigenvalue A (k - 1) • b)

variable {a b : Module.End ℂ V} {v : V}

/-- The second element is the sum of the steps up and down. -/
theorem labelStep_add_labelStep_neg (hk : labelBracket A k * labelBracket A 1 ≠ 0) :
    labelStep A a b k v + labelStep A a b (-k) v = b v := by
  have hc : (-(labelBracket A k * labelBracket A 1))⁻¹ *
      (labelEigenvalue A (k + 1) - labelEigenvalue A (k - 1)) = 1 := by
    rw [labelEigenvalue_sub, inv_mul_cancel₀ (neg_ne_zero.2 hk)]
  simp only [labelStep, LinearMap.smul_apply, LinearMap.sub_apply, Module.End.mul_apply,
    labelBracket_neg, show -k - 1 = -(k + 1) by ring, labelEigenvalue_neg, neg_mul, inv_neg,
    neg_neg] at hc ⊢
  linear_combination (norm := module) hc • b v

section Relations

variable {B : Type*} [Ring B] [Algebra ℂ B]

/-- The bracket as a commutator relation. -/
theorem smul_torusBracket (hD : labelBracket A 1 ≠ 0) (x y : B) :
    (A : ℂ) • (x * y) - (A : ℂ)⁻¹ • (y * x) = labelBracket A 1 • torusBracket A x y := by
  rw [labelBracket_one] at hD ⊢
  simp only [torusBracket, Units.val_inv_eq_inv_val, inv_pow, smul_inv_smul₀ hD]

variable {x y : B}

/-- The relation that gives the first element. -/
theorem IsTorusPair.smul_first (h : IsTorusPair A e x y) (hD : labelBracket A 1 ≠ 0) :
    (A : ℂ) • (y * torusBracket A x y) - (A : ℂ)⁻¹ • (torusBracket A x y * y) =
      labelBracket A 1 • x := by
  conv_rhs => rw [← h.bracket_second]
  exact smul_torusBracket hD _ _

/-- The relation that gives the second element. -/
theorem IsTorusPair.smul_second (h : IsTorusPair A e x y) (hD : labelBracket A 1 ≠ 0) :
    (A : ℂ) • (torusBracket A x y * x) - (A : ℂ)⁻¹ • (x * torusBracket A x y) =
      labelBracket A 1 • y := by
  conv_rhs => rw [← h.bracket_first]
  exact smul_torusBracket hD _ _

/-- The long relation. -/
theorem IsTorusPair.long_relation (h : IsTorusPair A e x y) :
    (A : ℂ) ^ 2 • (x * x) + ((A : ℂ) ^ 2)⁻¹ • (y * y) +
        (A : ℂ) ^ 2 • (torusBracket A x y * torusBracket A x y) -
        (A : ℂ) • (x * y * torusBracket A x y) =
      ((A : ℂ) ^ 2 + ((A : ℂ) ^ 2)⁻¹ - e) • 1 := by
  rw [sub_smul _ e, ← h.boundary_eq, torusBoundary]
  simp only [Units.val_inv_eq_inv_val, inv_pow, sq (torusBracket A x y), sq x, sq y]
  module

end Relations

namespace IsTorusPair

/-- The first element on the second applied to an eigenvector satisfies a quadratic. -/
theorem apply_apply_apply (h : IsTorusPair A e a b) (hD : labelBracket A 1 ≠ 0)
    (hv : a v = labelEigenvalue A k • v) :
    a (a (b v)) = (labelEigenvalue A (k + 1) + labelEigenvalue A (k - 1)) • a (b v) -
      (labelEigenvalue A (k + 1) * labelEigenvalue A (k - 1)) • b v := by
  have e1 := LinearMap.congr_fun (smul_torusBracket hD a b) v
  have e3 := LinearMap.congr_fun (h.smul_second hD) v
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.mul_apply, hv, map_smul]
    at e1 e3
  have e1' := congrArg a e1
  simp only [map_sub, map_smul] at e1'
  have hA : (A : ℂ) ≠ 0 := A.ne_zero
  have hq : (A : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 hA
  have hX : ((A : ℂ) ^ 2) ^ k ≠ 0 := zpow_ne_zero _ hq
  simp only [labelEigenvalue, labelBracket, zpow_one, zpow_neg, zpow_add_one₀ hq,
    zpow_sub_one₀ hq] at e1 e1' e3 ⊢
  linear_combination (norm := (match_scalars <;> field_simp <;> ring))
    (A : ℂ)⁻¹ • e1' + ((A : ℂ) * (((A : ℂ) ^ 2) ^ k + (((A : ℂ) ^ 2) ^ k)⁻¹)) • e1 -
      ((A : ℂ) ^ 2 - ((A : ℂ) ^ 2)⁻¹) • e3

/-- The step up has the eigenvalue of the next label. -/
theorem apply_labelStep (h : IsTorusPair A e a b) (hD : labelBracket A 1 ≠ 0)
    (hv : a v = labelEigenvalue A k • v) :
    a (labelStep A a b k v) = labelEigenvalue A (k + 1) • labelStep A a b k v := by
  simp only [labelStep, LinearMap.smul_apply, LinearMap.sub_apply, Module.End.mul_apply,
    map_smul, map_sub, h.apply_apply_apply hD hv]
  module

/-- The step down has the eigenvalue of the previous label. -/
theorem apply_labelStep_neg (h : IsTorusPair A e a b) (hD : labelBracket A 1 ≠ 0)
    (hv : a v = labelEigenvalue A k • v) :
    a (labelStep A a b (-k) v) = labelEigenvalue A (k - 1) • labelStep A a b (-k) v := by
  rw [h.apply_labelStep hD (k := -k) (by rwa [labelEigenvalue_neg]),
    show -k + 1 = -(k - 1) by ring, labelEigenvalue_neg]

/-- The third element in terms of the two steps. -/
theorem torusBracket_apply (h : IsTorusPair A e a b)
    (hk : labelBracket A k * labelBracket A 1 ≠ 0) (hv : a v = labelEigenvalue A k • v) :
    torusBracket A a b v = -((A : ℂ) * ((A : ℂ) ^ 2) ^ k) • labelStep A a b k v +
      -((A : ℂ) * ((A : ℂ) ^ 2) ^ (-k)) • labelStep A a b (-k) v := by
  have hD : labelBracket A 1 ≠ 0 := right_ne_zero_of_mul hk
  have e1 := LinearMap.congr_fun (smul_torusBracket hD a b) v
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.mul_apply, hv, map_smul]
    at e1
  rw [← labelStep_add_labelStep_neg hk (a := a) (b := b) (v := v), map_add,
    h.apply_labelStep hD hv, h.apply_labelStep_neg hD hv] at e1
  have hA : (A : ℂ) ≠ 0 := A.ne_zero
  have hq : (A : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 hA
  have hX := zpow_ne_zero k hq
  refine smul_right_injective V hD ?_
  show labelBracket A 1 • _ = labelBracket A 1 • _
  rw [← e1]
  simp only [labelEigenvalue, labelBracket, zpow_one, zpow_neg, zpow_add_one₀ hq,
    zpow_sub_one₀ hq]
  match_scalars <;> field_simp <;> ring

/-- A step up followed by the step down is a scalar. -/
theorem smul_step_step (h : IsTorusPair A e a b)
    (he : e = -(((A : ℂ) ^ 2) ^ 4 + (((A : ℂ) ^ 2) ^ 4)⁻¹))
    (hk : ∀ i ∈ ({k - 1, k, k + 1} : Set ℤ), labelBracket A i * labelBracket A 1 ≠ 0)
    (hv : a v = labelEigenvalue A k • v) :
    (labelBracket A k * labelBracket A (k + 1)) •
        labelStep A a b (-(k + 1)) (labelStep A a b k v) =
      (((A : ℂ) ^ 2) ^ (2 * k + 1) + ((A : ℂ) ^ 2) ^ (-(2 * k + 1)) -
        (((A : ℂ) ^ 2) ^ 4 + (((A : ℂ) ^ 2) ^ 4)⁻¹)) • v := by
  have hkm := hk (k - 1) (by simp)
  have hk0 := hk k (by simp)
  have hkp := hk (k + 1) (by simp)
  have hD : labelBracket A 1 ≠ 0 := right_ne_zero_of_mul hk0
  set U := labelStep A a b k v with hU
  set W := labelStep A a b (-k) v with hW
  have aU := h.apply_labelStep hD hv
  have aW := h.apply_labelStep_neg hD hv
  rw [← hU] at aU
  rw [← hW] at aW
  have dv := h.torusBracket_apply hk0 hv
  have bv := labelStep_add_labelStep_neg hk0 (a := a) (b := b) (v := v)
  rw [← hU, ← hW] at dv bv
  have bU := labelStep_add_labelStep_neg hkp (a := a) (b := b) (v := U)
  have bW := labelStep_add_labelStep_neg hkm (a := a) (b := b) (v := W)
  have dU := h.torusBracket_apply hkp aU
  have dW := h.torusBracket_apply hkm aW
  have aU1 := h.apply_labelStep hD aU
  have aU2 := h.apply_labelStep_neg hD aU
  have aW1 := h.apply_labelStep hD aW
  have aW2 := h.apply_labelStep_neg hD aW
  rw [add_sub_cancel_right] at aU2
  rw [sub_add_cancel] at aW1
  have e2 := LinearMap.congr_fun (h.smul_first hD) v
  have e4 := LinearMap.congr_fun h.long_relation v
  simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply,
    Module.End.mul_apply, Module.End.one_apply, hv, dv, ← bv, map_add, map_smul, dU, dW, ← bU,
    ← bW, aU1, aU2, aW1, aW2] at e2 e4
  have hA : (A : ℂ) ≠ 0 := A.ne_zero
  have hq : (A : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 hA
  have hX := zpow_ne_zero k hq
  simp only [labelEigenvalue, labelBracket, zpow_one, zpow_neg, two_mul, zpow_add₀ hq,
    zpow_sub_one₀ hq, he] at e2 e4 ⊢
  linear_combination (norm := (match_scalars <;> field_simp <;> ring))
    (((A : ℂ) ^ 2) ^ k)⁻¹ • e2 - e4

/-- An eigenvector without a step down is killed by the scalar of the step down and back up. -/
theorem smul_eq_zero_of_step_neg (h : IsTorusPair A e a b)
    (he : e = -(((A : ℂ) ^ 2) ^ 4 + (((A : ℂ) ^ 2) ^ 4)⁻¹))
    (hk : ∀ i ∈ ({k, k + 1} : Set ℤ), labelBracket A i * labelBracket A 1 ≠ 0)
    (hv : a v = labelEigenvalue A k • v) (hW : labelStep A a b (-k) v = 0) :
    (((A : ℂ) ^ 2) ^ (2 * k - 1) + ((A : ℂ) ^ 2) ^ (-(2 * k - 1)) -
      (((A : ℂ) ^ 2) ^ 4 + (((A : ℂ) ^ 2) ^ 4)⁻¹)) • v = 0 := by
  have hk0 := hk k (by simp)
  have hkp := hk (k + 1) (by simp)
  have hD : labelBracket A 1 ≠ 0 := right_ne_zero_of_mul hk0
  set U := labelStep A a b k v with hU
  have aU := h.apply_labelStep hD hv
  rw [← hU] at aU
  have dv := h.torusBracket_apply hk0 hv
  have bv := labelStep_add_labelStep_neg hk0 (a := a) (b := b) (v := v)
  rw [← hU, hW, add_zero] at bv
  rw [← hU, hW, smul_zero, add_zero] at dv
  have bU := labelStep_add_labelStep_neg hkp (a := a) (b := b) (v := U)
  have dU := h.torusBracket_apply hkp aU
  have aU1 := h.apply_labelStep hD aU
  have aU2 := h.apply_labelStep_neg hD aU
  rw [add_sub_cancel_right] at aU2
  have e2 := LinearMap.congr_fun (h.smul_first hD) v
  have e4 := LinearMap.congr_fun h.long_relation v
  simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply,
    Module.End.mul_apply, Module.End.one_apply, hv, dv, ← bv, map_add, map_smul, dU, ← bU,
    aU1, aU2] at e2 e4
  have hA : (A : ℂ) ≠ 0 := A.ne_zero
  have hq : (A : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 hA
  have hX := zpow_ne_zero k hq
  simp only [labelEigenvalue, labelBracket, zpow_one, zpow_neg, two_mul, zpow_add₀ hq,
    zpow_sub_one₀ hq, he] at e2 e4 ⊢
  linear_combination (norm := (match_scalars <;> field_simp <;> ring))
    e4 - ((A : ℂ) ^ 2) ^ k • e2

end IsTorusPair

end Canon.TwistMonodromy

end
