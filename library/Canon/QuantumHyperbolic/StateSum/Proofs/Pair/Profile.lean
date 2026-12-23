/-
A smooth profile rounding off a corner, and coordinates in which two vectors are symmetric.
-/
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.LocallyConvex.SeparatingDual
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.LinearAlgebra.Dimension.RankNullity

/-!
# Rounding off a corner

A function which is Lipschitz, vanishes off `[-1, 1]` and turns the absolute value into a smooth
function when added to it, and linear coordinates of space in which two vectors, no positive
multiples of each other, are `(-1, δ', 0)` and a positive multiple of `(1, δ', 0)` with `δ'` small.

## Main results

* `SpineCalculus.exists_profile`
* `SpineCalculus.exists_normalForm`
-/

noncomputable section

open Set
open scoped NNReal ContDiff

namespace SpineCalculus

/-- A Lipschitz function vanishing off `[-1, 1]` whose sum with the absolute value is smooth. -/
theorem exists_profile :
    ∃ (k : ℝ → ℝ) (C : ℝ≥0), LipschitzWith C k ∧ (∀ x, 1 ≤ |x| → k x = 0) ∧
      ContDiff ℝ ∞ fun x => k x + |x| := by
  set g : ℝ → ℝ := fun x => x * (2 * Real.smoothTransition ((x + 1) / 2) - 1)
  have hg : ContDiff ℝ ∞ g := contDiff_id.mul ((contDiff_const.mul
    (Real.smoothTransition.contDiff.comp ((contDiff_id.add contDiff_const).div_const 2))).sub
      contDiff_const)
  set k : ℝ → ℝ := fun x => g x - |x|
  have hk : ∀ x, 1 ≤ |x| → k x = 0 := fun x hx => by
    rcases le_total 0 x with h | h
    · rw [abs_of_nonneg h] at hx
      simp only [k, g, Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ (x + 1) / 2),
        abs_of_nonneg h]
      ring
    · rw [abs_of_nonpos h] at hx
      simp only [k, g, Real.smoothTransition.zero_of_nonpos (by linarith : (x + 1) / 2 ≤ 0),
        abs_of_nonpos h]
      ring
  obtain ⟨C, hC⟩ :=
    (hg.of_le (by simp) : ContDiff ℝ 1 g).contDiffOn.exists_lipschitzOnWith one_ne_zero
    (convex_Icc (-1 : ℝ) 1) isCompact_Icc
  refine ⟨k, C + 1, LipschitzWith.of_dist_le_mul fun x y => ?_, hk,
    by simpa [k] using hg⟩
  have hclamp : ∀ x : ℝ, k x = k (projIcc (-1 : ℝ) 1 (by norm_num) x) := fun x => by
    rcases le_total x (-1) with h | h
    · rw [projIcc_of_le_left _ h, hk x (by rw [abs_of_nonpos (by linarith)]; linarith),
        hk _ (by norm_num)]
    rcases le_total 1 x with h' | h'
    · rw [projIcc_of_right_le _ h', hk x (by rw [abs_of_nonneg (by linarith)]; linarith),
        hk _ (by norm_num)]
    rw [projIcc_of_mem _ ⟨h, h'⟩]
  rw [hclamp x, hclamp y]
  set a : Icc (-1 : ℝ) 1 := projIcc (-1 : ℝ) 1 (by norm_num) x
  set b : Icc (-1 : ℝ) 1 := projIcc (-1 : ℝ) 1 (by norm_num) y
  have h1 : dist (g a) (g b) ≤ C * dist (a : ℝ) b := hC.dist_le_mul _ a.2 _ b.2
  have h2 : dist |(a : ℝ)| |(b : ℝ)| ≤ dist (a : ℝ) b := abs_abs_sub_abs_le_abs_sub _ _
  have h3 : dist (a : ℝ) b ≤ dist x y := by
    simpa [Subtype.dist_eq] using (LipschitzWith.projIcc _).dist_le_mul x y
  calc dist (k a) (k b) ≤ dist (g a) (g b) + dist |(a : ℝ)| |(b : ℝ)| := dist_sub_sub_le ..
    _ ≤ (C + 1 : ℝ≥0) * dist (a : ℝ) b := by push_cast; linarith
    _ ≤ (C + 1 : ℝ≥0) * dist x y := mul_le_mul_of_nonneg_left h3 (NNReal.coe_nonneg _)

/-- Euclidean 3-space. -/
private abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

/-- For `s` not zero the vectors `(-1, s, 0)` and `(1, s, 0)` are linearly independent. -/
theorem linearIndependent_pair_single {s : ℝ} (hs : s ≠ 0) :
    LinearIndependent ℝ ![-EuclideanSpace.single (0 : Fin 3) (1 : ℝ) + s • .single 1 1,
      EuclideanSpace.single (0 : Fin 3) (1 : ℝ) + s • .single 1 1] := by
  refine LinearIndependent.pair_iff.2 fun x y h => ?_
  have h0 := congrArg (fun v : R3 => v 0) h
  have h1 := congrArg (fun v : R3 => v 1) h
  simp at h0 h1
  have h1' : (x + y) * s = 0 := by linarith
  have := (mul_eq_zero.1 h1').resolve_right hs
  constructor <;> linarith

/-- Two linearly independent vectors of space go to any two by a linear equivalence. -/
theorem exists_continuousLinearEquiv_apply_pair {a b a' b' : R3}
    (h : LinearIndependent ℝ ![a, b]) (h' : LinearIndependent ℝ ![a', b']) :
    ∃ A : R3 ≃L[ℝ] R3, A a = a' ∧ A b = b' := by
  have hfin : Module.finrank ℝ R3 = 2 + 1 := by simp
  obtain ⟨z, hz⟩ := exists_linearIndependent_snoc_of_lt_finrank h (by omega)
  obtain ⟨z', hz'⟩ := exists_linearIndependent_snoc_of_lt_finrank h' (by omega)
  set v : Fin (2 + 1) → R3 := Fin.snoc ![a, b] z
  set v' : Fin (2 + 1) → R3 := Fin.snoc ![a', b'] z'
  let e := basisOfLinearIndependentOfCardEqFinrank hz (by rw [Fintype.card_fin, hfin])
  let e' := basisOfLinearIndependentOfCardEqFinrank hz' (by rw [Fintype.card_fin, hfin])
  have key : ∀ i, (e.equiv e' (Equiv.refl _)) (v i) = v' i := fun i => by
    have he : e i = v i := congrFun (coe_basisOfLinearIndependentOfCardEqFinrank hz _) i
    have he' : e' i = v' i := congrFun (coe_basisOfLinearIndependentOfCardEqFinrank hz' _) i
    rw [← he, ← he']
    exact e.equiv_apply i e' _
  exact ⟨(e.equiv e' (Equiv.refl _)).toContinuousLinearEquiv, key 0, key 1⟩

/-- Two non-zero vectors, the second no positive multiple of the first, are in suitable linear
coordinates `(-1, δ', 0)` and a positive multiple of `(1, δ', 0)`, with `δ'` no larger than a given
positive number. -/
theorem exists_normalForm {a b : R3} (ha : a ≠ 0) (hb : b ≠ 0)
    (hab : ∀ c : ℝ, 0 < c → b ≠ c • a) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (A : R3 ≃L[ℝ] R3) (δ' c : ℝ), |δ'| ≤ δ ∧ 0 < c ∧
      A a = -EuclideanSpace.single (0 : Fin 3) (1 : ℝ) + δ' • .single 1 1 ∧
      A b = c • (EuclideanSpace.single (0 : Fin 3) (1 : ℝ) + δ' • .single 1 1) := by
  by_cases h : ∃ s : ℝ, b = s • a
  · obtain ⟨s, rfl⟩ := h
    have hs : s < 0 := lt_of_le_of_ne (not_lt.1 fun hs => hab s hs rfl) fun h0 => hb (by simp [h0])
    obtain ⟨A, hA⟩ := SeparatingDual.exists_continuousLinearEquiv_apply_eq (R := ℝ) (x := a)
      (y := -EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) ha fun h0 => by
        simpa using congrArg (fun v : R3 => v 0) h0
    exact ⟨A, 0, -s, by simpa using hδ.le, neg_pos.2 hs, by simp [hA], by simp [hA]⟩
  · push Not at h
    have hli : LinearIndependent ℝ ![a, b] :=
      (LinearIndependent.pair_iff' ha).2 fun s hs => h s hs.symm
    obtain ⟨A, hA, hA'⟩ :=
      exists_continuousLinearEquiv_apply_pair hli (linearIndependent_pair_single hδ.ne')
    exact ⟨A, δ, 1, (abs_of_pos hδ).le, one_pos, hA, by rw [hA', one_smul]⟩

end SpineCalculus

end
