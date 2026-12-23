/-
Tests for valuations with one-dimensional leaves.
-/
import Canon.Published3.Algebra.OneDimensionalLeaves
import Mathlib.Analysis.Complex.Basic
import Mathlib.FieldTheory.RatFunc.Valuation
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition
import Mathlib.NumberTheory.Padics.PadicNumbers

/-!
# Tests for `Published3.HasOneDimensionalLeaves`

* Only `0` has the value `0`.
* The leaves have dimension at most one.
* Two nonzero elements with different values are linearly independent.
* Example: the degree of polynomials in one variable has one-dimensional leaves; but not the degree
  of complex polynomials over the real numbers.
* The dyadic valuation of the rational numbers sees scalars.
-/

namespace Published3
namespace OneDimensionalLeavesSanity

variable {A Γ₀ : Type*} [Ring A] [LinearOrderedCommMonoidWithZero Γ₀] {k : Type*} [Field k]
  [Algebra k A] {v : Valuation A Γ₀}

/-- Only `0` has the value `0`. -/
theorem eq_zero (h : HasOneDimensionalLeaves k v) {f : A} (hf : v f = 0) : f = 0 := by
  by_contra h0
  obtain ⟨c, hc⟩ := h.exists_lt f f h0 rfl
  rw [hf] at hc
  exact not_lt_zero hc

/-- Scalars other than `0` do not change values. -/
theorem map_smul (h : HasOneDimensionalLeaves k v) {c : k} (hc : c ≠ 0) (f : A) :
    v (c • f) = v f := by
  rw [Algebra.smul_def, map_mul, h.eq_one c hc, one_mul]

theorem map_smul_le (h : HasOneDimensionalLeaves k v) (c : k) (f : A) : v (c • f) ≤ v f := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  · exact (map_smul h hc f).le

/-- Two elements whose values are different, and not `0`, are linearly independent. -/
theorem linearIndependent (h : HasOneDimensionalLeaves k v) {f g : A} (hf : v f ≠ 0) (hg : v g ≠ 0)
    (hfg : v f ≠ v g) : LinearIndependent k ![f, g] := by
  rw [LinearIndependent.pair_iff]
  intro a b hab
  by_cases ha : a = 0
  · refine ⟨ha, by_contra fun hb => hg ?_⟩
    rw [← map_smul h hb, ← map_zero v, ← hab, ha, zero_smul, zero_add]
  · by_cases hb : b = 0
    · refine absurd ?_ hf
      rw [← map_smul h ha, ← map_zero v, ← hab, hb, zero_smul, add_zero]
    · refine absurd ?_ hfg
      rw [← map_smul h ha, eq_neg_of_add_eq_zero_left hab, Valuation.map_neg, map_smul h hb]

/-- The elements of value at most `γ`. -/
def ball (h : HasOneDimensionalLeaves k v) (γ : Γ₀) : Submodule k A where
  carrier := {f | v f ≤ γ}
  zero_mem' := by simp
  add_mem' hf hg := v.map_add_le hf hg
  smul_mem' c f hf := (map_smul_le h c f).trans hf

/-- The elements of value less than `γ`, among those of value at most `γ`, for `γ ≠ 0`. -/
def openBall (h : HasOneDimensionalLeaves k v) {γ : Γ₀} (hγ : γ ≠ 0) : Submodule k (ball h γ) where
  carrier := {f | v f < γ}
  zero_mem' := by simpa using zero_lt_iff.2 hγ
  add_mem' hf hg := v.map_add_lt hf hg
  smul_mem' c f hf := (map_smul_le h c f).trans_lt hf

/-- The leaf at every value has dimension at most one. -/
theorem rank_leaf_le_one (h : HasOneDimensionalLeaves k v) {γ : Γ₀} (hγ : γ ≠ 0) :
    Module.rank k (ball h γ ⧸ openBall h hγ) ≤ 1 := by
  rw [rank_le_one_iff]
  by_cases hex : ∃ f : A, v f = γ
  · obtain ⟨f, hf⟩ := hex
    refine ⟨Submodule.Quotient.mk ⟨f, hf.le⟩, fun x => ?_⟩
    obtain ⟨⟨g, hg⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    rcases (show v g ≤ γ from hg).lt_or_eq with hlt | heq
    · refine ⟨0, ?_⟩
      rw [zero_smul, eq_comm, Submodule.Quotient.mk_eq_zero]
      exact hlt
    · have hf0 : f ≠ 0 := by
        rintro rfl
        exact hγ (by rw [← hf, map_zero])
      obtain ⟨c, hc⟩ := h.exists_lt f g hf0 (hf.trans heq.symm)
      refine ⟨c, ?_⟩
      rw [← Submodule.Quotient.mk_smul, eq_comm, Submodule.Quotient.eq]
      exact hc.trans_eq heq
  · refine ⟨0, fun x => ⟨0, ?_⟩⟩
    obtain ⟨⟨g, hg⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    rw [smul_zero, eq_comm, Submodule.Quotient.mk_eq_zero]
    exact lt_of_le_of_ne hg fun h => hex ⟨g, h⟩

open Polynomial WithZero

open scoped Classical in
/-- The degree of polynomials in one variable over the field `F`, as a valuation. -/
noncomputable def degreeValuation (F : Type*) [Field F] : Valuation F[X] ℤᵐ⁰ :=
  (RatFunc.inftyValuation F).comap (algebraMap F[X] (RatFunc F))

open scoped Classical in
theorem degreeValuation_apply {F : Type*} [Field F] {p : F[X]} (hp : p ≠ 0) :
    degreeValuation F p = exp (p.natDegree : ℤ) :=
  RatFunc.inftyValuation.polynomial F hp

theorem degreeValuation_lt {F : Type*} [Field F] {p q : F[X]} (hq : q ≠ 0)
    (h : p.degree < q.degree) : degreeValuation F p < degreeValuation F q := by
  rcases eq_or_ne p 0 with rfl | hp
  · rw [map_zero, degreeValuation_apply hq]
    exact exp_pos
  · rw [degreeValuation_apply hq, degreeValuation_apply hp, exp_lt_exp, Nat.cast_lt]
    exact natDegree_lt_natDegree hp h

/-- Example: the degree of polynomials in one variable has one-dimensional leaves. -/
theorem hasOneDimensionalLeaves_degree (F : Type*) [Field F] :
    HasOneDimensionalLeaves F (degreeValuation F) := by
  refine ⟨⟨fun c hc => ?_⟩, fun f g hf hfg => ?_⟩
  · rw [← C_eq_algebraMap, degreeValuation_apply (C_ne_zero.2 hc)]
    simp
  · have hg : g ≠ 0 := by
      rintro rfl
      rw [map_zero, degreeValuation_apply hf] at hfg
      exact exp_ne_zero hfg
    rw [degreeValuation_apply hf, degreeValuation_apply hg, exp_inj, Nat.cast_inj] at hfg
    have hc : g.leadingCoeff / f.leadingCoeff ≠ 0 :=
      div_ne_zero (leadingCoeff_ne_zero.2 hg) (leadingCoeff_ne_zero.2 hf)
    refine ⟨g.leadingCoeff / f.leadingCoeff, degreeValuation_lt hg ?_⟩
    rw [smul_eq_C_mul]
    refine degree_sub_lt_left ?_ hg ?_
    · rw [degree_C_mul hc, degree_eq_natDegree hg, degree_eq_natDegree hf, hfg]
    · rw [leadingCoeff_mul, leadingCoeff_C, div_mul_cancel₀ _ (leadingCoeff_ne_zero.2 hf)]

open scoped Classical in
/-- Example: the degree of complex polynomials has one-dimensional leaves over the complex numbers,
but not over the real numbers: there the constants have dimension two. -/
theorem hasOneDimensionalLeaves_complex :
    HasOneDimensionalLeaves ℂ ((RatFunc.inftyValuation ℂ).comap (algebraMap ℂ[X] (RatFunc ℂ))) ∧
    ¬ HasOneDimensionalLeaves ℝ
      ((RatFunc.inftyValuation ℂ).comap (algebraMap ℂ[X] (RatFunc ℂ))) := by
  refine ⟨hasOneDimensionalLeaves_degree ℂ, fun h => ?_⟩
  obtain ⟨c, hc⟩ := h.exists_lt 1 (C Complex.I) one_ne_zero (by
    change degreeValuation ℂ 1 = degreeValuation ℂ (C Complex.I)
    rw [degreeValuation_apply one_ne_zero, degreeValuation_apply (C_ne_zero.2 Complex.I_ne_zero)]
    simp)
  have hne : Complex.I - c ≠ 0 := fun h0 => by simpa using congrArg Complex.im h0
  have he : C Complex.I - c • (1 : ℂ[X]) = C (Complex.I - c) := by
    rw [C_sub, sub_right_inj, ← C_1, smul_C]
    simp
  change degreeValuation ℂ _ < degreeValuation ℂ _ at hc
  rw [he, degreeValuation_apply (C_ne_zero.2 hne),
    degreeValuation_apply (C_ne_zero.2 Complex.I_ne_zero)] at hc
  simp at hc

/-- The dyadic valuation of the rational numbers does not have one-dimensional leaves over the
rational numbers, as it sees scalars. -/
theorem not_hasOneDimensionalLeaves_padic :
    ¬ HasOneDimensionalLeaves ℚ (Rat.padicValuation 2) := by
  intro h
  have := h.eq_one 2 two_ne_zero
  have h2 : padicValRat 2 2 = 1 := mod_cast padicValRat.self one_lt_two
  simp [Rat.padicValuation, h2] at this

end OneDimensionalLeavesSanity
end Published3
