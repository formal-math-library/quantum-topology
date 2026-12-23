/-
Tests for holomorphic families of lines and for their curvature form.
-/
import Canon.Lemmas.Links3.Complex.HolomorphicLine
import Canon.Published3.Complex.HolomorphicLine

/-!
# Tests for `Published3.IsHolomorphicLine`

* A family of lines is holomorphic when the quotients of the homogeneous coordinates are holomorphic
  functions.
* The lines through the values of a holomorphic function without zeros are a holomorphic family.
* The lines `[1 : z]` are a holomorphic family, and the lines `[1 : z̄]` are not.
* The curvature form is given by any holomorphic function whose values span the lines.  It is smooth
  and closed, and on the projective line it is the area form divided by the total area.
-/

namespace Published3

open scoped Manifold ContDiff Topology ComplexConjugate LinearAlgebra.Projectivization
open Complex (I)

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {X : Type*} [TopologicalSpace X]
  [ChartedSpace E X]

/-- **Homogeneous coordinates**: a family of lines in `ℂⁿ` is holomorphic, as a map into projective
space, if and only if the quotients of the homogeneous coordinates are holomorphic functions. -/
theorem isHolomorphicLine_iff_coordinates {n : ℕ} (L : X → ℙ ℂ (Fin n → ℂ)) :
    IsHolomorphicLine E L ↔ ∀ x i j, (L x).rep i ≠ 0 →
      ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, ℂ) ω (fun y => (L y).rep j / (L y).rep i) x :=
  HolomorphicLine.isHolomorphicLine_iff_coordinates L

/-- The lines through the values of a holomorphic function without zeros. -/
theorem isHolomorphicLine_mk {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] {v : X → V}
    (hv : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, V) ω v) (h0 : ∀ x, v x ≠ 0) :
    IsHolomorphicLine E fun x => Projectivization.mk ℂ (v x) (h0 x) := fun x =>
  ⟨v, hv x, .of_forall fun y => Projectivization.submodule_mk (v y) (h0 y)⟩

variable [IsManifold 𝓘(ℂ, E) ω X] {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  {L : X → ℙ ℂ V} (hL : IsHolomorphicLine E L)

include hL in
/-- **Independence of the choice**: the curvature form is the Fubini–Study form of every holomorphic
function whose values span the lines. -/
theorem curvatureForm_eq_fubiniStudyForm {v : X → V} {x : X}
    (hv : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, V) ω v x)
    (h : ∀ᶠ y in 𝓝 x, (L y).submodule = Submodule.span ℂ {v y}) :
    hL.curvatureForm x = fubiniStudyForm E v x :=
  HolomorphicLine.curvatureForm_eq hL hv h

/-- **The curvature form is a smooth form.** -/
theorem isSmoothForm_curvatureForm : Manifold.IsSmoothForm 𝓘(ℝ, E) hL.curvatureForm :=
  HolomorphicLine.isSmoothForm_curvatureForm hL

/-- **The curvature form is closed.** -/
theorem extDeriv_curvatureForm : Manifold.extDeriv 𝓘(ℝ, E) hL.curvatureForm = 0 :=
  HolomorphicLine.extDeriv_curvatureForm hL

end General

section ProjectiveLine

/-- The lines `[1 : z]` depend holomorphically on `z`. -/
theorem isHolomorphicLine_projectiveLine : IsHolomorphicLine ℂ fun z : ℂ =>
    Projectivization.mk ℂ !₂[(1 : ℂ), z] (ComplexForm.line_ne_zero z) :=
  isHolomorphicLine_mk ComplexForm.contDiff_line.contMDiff _

/-- The lines `[1 : z̄]` do not depend holomorphically on `z`. -/
theorem not_isHolomorphicLine_conj : ¬ IsHolomorphicLine ℂ fun z : ℂ =>
    Projectivization.mk ℂ !₂[(1 : ℂ), conj z] (ComplexForm.line_ne_zero _) := by
  intro h
  obtain ⟨v, hv, h⟩ := h 0
  have h₁ : ∀ᶠ y in 𝓝 (0 : ℂ), v y 0 ≠ 0 ∧ conj y = v y 1 / v y 0 := by
    filter_upwards [h] with y hy
    have h₂ : !₂[(1 : ℂ), conj y] ∈ Submodule.span ℂ {v y} := by
      rw [← hy, Projectivization.submodule_mk]
      exact Submodule.mem_span_singleton_self _
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 h₂
    have h₃ : c * v y 0 = 1 := congrArg (fun w => w 0) hc
    have h₄ : c * v y 1 = conj y := congrArg (fun w => w 1) hc
    have h₅ : v y 0 ≠ 0 := right_ne_zero_of_mul_eq_one h₃
    refine ⟨h₅, (eq_div_iff h₅).2 ?_⟩
    rw [← h₄, mul_right_comm, h₃, one_mul]
  have h₆ : ∀ i, DifferentiableAt ℂ (fun y => v y i) 0 := fun i =>
    (EuclideanSpace.proj i : EuclideanSpace ℂ (Fin 2) →L[ℂ] ℂ).differentiableAt.comp 0
      (hv.contDiffAt.differentiableAt (by simp))
  have h₇ : DifferentiableAt ℂ (conj : ℂ → ℂ) 0 :=
    ((h₆ 1).div (h₆ 0) h₁.self_of_nhds.1).congr_of_eventuallyEq (h₁.mono fun y hy => hy.2)
  have h₈ := (h₇.hasFDerivAt.restrictScalars ℝ).unique Complex.conjCLE.hasFDerivAt
  have h₉ : fderiv ℂ (conj : ℂ → ℂ) 0 (I • 1) = conj I := by
    rw [smul_eq_mul, mul_one]
    exact DFunLike.congr_fun h₈ I
  have h₁₀ : fderiv ℂ (conj : ℂ → ℂ) 0 1 = conj 1 := DFunLike.congr_fun h₈ 1
  rw [map_smul, h₁₀] at h₉
  have := congrArg Complex.im h₉
  norm_num at this

/-- **The projective line**: the curvature form of the lines `[1 : z]` is the area form
`dx ∧ dy / (1 + |z|²)²` of the projective line, divided by its total area `π`. -/
theorem curvatureForm_projectiveLine (hL : IsHolomorphicLine ℂ fun z : ℂ =>
    Projectivization.mk ℂ !₂[(1 : ℂ), z] (ComplexForm.line_ne_zero z)) (z : ℂ) :
    hL.curvatureForm z ![(1 : ℂ), I] = 1 / (Real.pi * (1 + ‖z‖ ^ 2) ^ 2) := by
  rw [curvatureForm_eq_fubiniStudyForm hL ComplexForm.contDiff_line.contMDiff.contMDiffAt
    (.of_forall fun y => Projectivization.submodule_mk _ _)]
  refine (congrArg ((4 * Real.pi)⁻¹ * ·) (ComplexForm.ddc_log_norm_sq_line z 1 I)).trans ?_
  simp
  field_simp

end ProjectiveLine

end Published3
