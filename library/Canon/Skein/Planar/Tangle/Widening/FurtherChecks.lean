import Canon.Skein.Planar.Tangle
import Mathlib.Algebra.GroupWithZero.Action.Pointwise.Set
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Complex.ReImTopology
import Mathlib.Topology.Order.DenselyOrdered

open Set Metric
open scoped ContDiff Pointwise

noncomputable section

namespace PlanarAlgebra.Agreement

open PlanarAlgebra

/-- The inverse of an orientation-preserving diffeomorphism of the plane is one
(`IsOrientedDiffeo` of `Canon.Skein.Planar.Tangle`).
Catalogue: qt-def-planar-operad. -/
theorem isOrientedDiffeo_symm {φ : ℂ ≃ₜ ℂ} (h : IsOrientedDiffeo φ) :
    IsOrientedDiffeo φ.symm := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h2, by simpa using h1, fun z => ?_⟩
  have hd1 : DifferentiableAt ℝ φ (φ.symm z) := (h1.differentiable (by simp)).differentiableAt
  have hd2 : DifferentiableAt ℝ φ.symm z := (h2.differentiable (by simp)).differentiableAt
  have hc : HasFDerivAt (φ ∘ φ.symm) ((fderiv ℝ φ (φ.symm z)).comp (fderiv ℝ φ.symm z)) z :=
    hd1.hasFDerivAt.comp z hd2.hasFDerivAt
  have hid : (φ ∘ φ.symm : ℂ → ℂ) = id := funext φ.apply_symm_apply
  rw [hid] at hc
  have hu := hc.unique (hasFDerivAt_id z)
  have hdet : LinearMap.det (fderiv ℝ φ (φ.symm z) : ℂ →ₗ[ℝ] ℂ) *
      LinearMap.det (fderiv ℝ φ.symm z : ℂ →ₗ[ℝ] ℂ) = 1 := by
    rw [← LinearMap.det_comp]
    have hl : (fderiv ℝ φ (φ.symm z) : ℂ →ₗ[ℝ] ℂ) ∘ₗ (fderiv ℝ φ.symm z : ℂ →ₗ[ℝ] ℂ) =
        LinearMap.id := congrArg (fun L : ℂ →L[ℝ] ℂ => (L : ℂ →ₗ[ℝ] ℂ)) hu
    rw [hl, LinearMap.det_id]
  have hpos := h3 (φ.symm z)
  by_contra hneg
  rw [not_lt] at hneg
  nlinarith [mul_nonpos_of_nonneg_of_nonpos hpos.le hneg]

/-- The composite of two orientation-preserving diffeomorphisms of the plane is one
(`IsOrientedDiffeo` of `Canon.Skein.Planar.Tangle`).
Catalogue: qt-def-planar-operad. -/
theorem isOrientedDiffeo_trans {φ ψ : ℂ ≃ₜ ℂ} (hφ : IsOrientedDiffeo φ)
    (hψ : IsOrientedDiffeo ψ) : IsOrientedDiffeo (φ.trans ψ) := by
  obtain ⟨h1, h2, h3⟩ := hφ
  obtain ⟨k1, k2, k3⟩ := hψ
  refine ⟨?_, ?_, fun z => ?_⟩
  · show ContDiff ℝ ∞ (ψ ∘ φ)
    exact k1.comp h1
  · show ContDiff ℝ ∞ (φ.symm ∘ ψ.symm)
    exact h2.comp k2
  have hd1 : DifferentiableAt ℝ φ z := (h1.differentiable (by simp)).differentiableAt
  have hd2 : DifferentiableAt ℝ ψ (φ z) := (k1.differentiable (by simp)).differentiableAt
  have hf : fderiv ℝ (ψ ∘ φ) z = (fderiv ℝ ψ (φ z)).comp (fderiv ℝ φ z) :=
    (hd2.hasFDerivAt.comp z hd1.hasFDerivAt).fderiv
  show 0 < LinearMap.det (fderiv ℝ (ψ ∘ φ) z : ℂ →ₗ[ℝ] ℂ)
  rw [hf]
  show 0 < LinearMap.det ((fderiv ℝ ψ (φ z) : ℂ →ₗ[ℝ] ℂ) ∘ₗ (fderiv ℝ φ z : ℂ →ₗ[ℝ] ℂ))
  rw [LinearMap.det_comp]
  exact mul_pos (k3 _) (h3 _)

/-- Diffeomorphism of tangles (`PlanarTangle.Equiv` of `Canon.Skein.Planar.Tangle`) is
symmetric.
Catalogue: qt-def-planar-operad. -/
theorem equiv_symm {T S : PlanarTangle} (h : T.Equiv S) : S.Equiv T := by
  obtain ⟨φ, hφ, hB, hn, hi, hc, hb⟩ := h
  have key : ∀ {A B : Set ℂ}, φ '' A = B → φ.symm '' B = A := fun hAB => by
    rw [← hAB, Homeomorph.image_symm, Homeomorph.preimage_image]
  refine ⟨φ.symm, isOrientedDiffeo_symm hφ, key hB, hn.symm, fun i j hij => ?_, key hc, key hb⟩
  obtain ⟨h1, h2, h3, h4⟩ := hi j i hij.symm
  exact ⟨key h1, h2.symm, key h3, key h4⟩

/-- Diffeomorphism of tangles (`PlanarTangle.Equiv` of `Canon.Skein.Planar.Tangle`) is
transitive.
Catalogue: qt-def-planar-operad. -/
theorem equiv_trans {T S U : PlanarTangle} (h : T.Equiv S) (h' : S.Equiv U) : T.Equiv U := by
  obtain ⟨φ, hφ, hB, hn, hi, hc, hb⟩ := h
  obtain ⟨ψ, hψ, hB', hn', hi', hc', hb'⟩ := h'
  have key : ∀ A : Set ℂ, (φ.trans ψ) '' A = ψ '' (φ '' A) := fun A =>
    (image_image ψ φ A).symm
  refine ⟨φ.trans ψ, isOrientedDiffeo_trans hφ hψ, by rw [key, hB, hB'], hn.trans hn',
    fun i k hik => ?_, by rw [key, hc, hc'], by rw [key, hb, hb']⟩
  let j : Fin (S.diagram.n + 1) := ⟨i, by have := i.2; omega⟩
  obtain ⟨a1, a2, a3, a4⟩ := hi i j rfl
  obtain ⟨b1, b2, b3, b4⟩ := hi' j k hik
  exact ⟨by rw [key, a1, b1], a2.trans b2, by rw [key, a3, b3], by rw [key, a4, b4]⟩

/-- `PlanarTangle.IsComposite T i S R` of `Canon.Skein.Planar.Tangle` depends on `T` only
through its diffeomorphism class.
Catalogue: qt-con-composition-of-planar-tangles. -/
theorem isComposite_congr_left {T₀ T S R : PlanarTangle} {i : ℕ} (h : T₀.Equiv T) :
    T₀.IsComposite i S R ↔ T.IsComposite i S R := by
  constructor
  · rintro ⟨T', S', ψ, t, hT, hS, rest⟩
    exact ⟨T', S', ψ, t, equiv_trans (equiv_symm h) hT, hS, rest⟩
  · rintro ⟨T', S', ψ, t, hT, hS, rest⟩
    exact ⟨T', S', ψ, t, equiv_trans h hT, hS, rest⟩

/-- `PlanarTangle.IsComposite T i S R` of `Canon.Skein.Planar.Tangle` depends on `S` only
through its diffeomorphism class.
Catalogue: qt-con-composition-of-planar-tangles. -/
theorem isComposite_congr_middle {T S₀ S R : PlanarTangle} {i : ℕ} (h : S₀.Equiv S) :
    T.IsComposite i S₀ R ↔ T.IsComposite i S R := by
  constructor
  · rintro ⟨T', S', ψ, t, hT, hS, rest⟩
    exact ⟨T', S', ψ, t, hT, equiv_trans (equiv_symm h) hS, rest⟩
  · rintro ⟨T', S', ψ, t, hT, hS, rest⟩
    exact ⟨T', S', ψ, t, hT, equiv_trans h hS, rest⟩

/-- The interior of the standard box of `Canon.Skein.Planar.Tangle` is the open rectangle:
`int B_j = (0, j+1) × (0, 1)`.
Catalogue: qt-def-annulus-a-j-k. -/
theorem interior_standardBox (j : ℕ) :
    interior (standardBox j) = {z : ℂ | z.re ∈ Ioo 0 ((j : ℝ) + 1) ∧ z.im ∈ Ioo 0 1} := by
  have h : standardBox j = Complex.reProdIm (Icc 0 ((j : ℝ) + 1)) (Icc 0 1) := rfl
  rw [h, Complex.interior_reProdIm, interior_Icc, interior_Icc]
  rfl

/-- Membership in the scaled translate `(j+2)B_k − (½,½)` of the standard box of
`Canon.Skein.Planar.Tangle`.
Catalogue: qt-def-annulus-a-j-k. -/
theorem mem_scaledBox_iff (j k : ℕ) (z : ℂ) :
    z ∈ ((j : ℝ) + 2) • standardBox k - {(⟨1 / 2, 1 / 2⟩ : ℂ)} ↔
      ((j : ℝ) + 2)⁻¹ • (z + ⟨1 / 2, 1 / 2⟩) ∈ standardBox k := by
  have hj : ((j : ℝ) + 2) ≠ 0 := by positivity
  rw [← mem_smul_set_iff_inv_smul_mem₀ hj, mem_sub]
  constructor
  · rintro ⟨x, hx, y, rfl, rfl⟩
    simpa using hx
  · intro hz
    exact ⟨z + ⟨1 / 2, 1 / 2⟩, hz, ⟨1 / 2, 1 / 2⟩, rfl, by simp⟩

/-- `annulus j k` of `Canon.Skein.Planar.Tangle` is `((j+2)B_k − (½,½)) ∖ int B_j`, with
`int B_j` the topological interior of `standardBox j`.
Catalogue: qt-def-annulus-a-j-k. -/
theorem annulus_eq (j k : ℕ) :
    annulus j k =
      (((j : ℝ) + 2) • standardBox k - {(⟨1 / 2, 1 / 2⟩ : ℂ)}) \ interior (standardBox j) := by
  ext z
  rw [mem_sdiff, mem_scaledBox_iff, interior_standardBox]
  rfl

end PlanarAlgebra.Agreement
