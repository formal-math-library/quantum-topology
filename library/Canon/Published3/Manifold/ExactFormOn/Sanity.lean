/-
Tests of the forms that are exact on an open set.
-/
import Canon.Lemmas.Manifold.DifferentialForm.Constant
import Canon.Lemmas.Manifold.DifferentialForm.Local
import Canon.Manifold.DeRham
import Canon.Published3.Manifold.ExactFormOn
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Tests for the forms exact on an open set

The form of the angle is exact on the plane without a half line and not exact on the plane without
a point.
-/

namespace Published3

namespace IsExactFormOnTests

open Set
open scoped Manifold ContDiff

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {k : ℕ}
  {η : (x : M) → TangentSpace I x [⋀^Fin (k + 1)]→L[ℝ] ℝ} {U V : Set M}

/-- On the whole manifold the notion is that of the exact forms of de Rham cohomology. -/
theorem isExactFormOn_univ : IsExactFormOn I univ η ↔ η ∈ Manifold.exactForms I M (k + 1) := by
  constructor
  · rintro ⟨ζ, hζ, h⟩
    exact ⟨⟨ζ, hζ.isSmoothForm⟩, funext fun x => h x (mem_univ x)⟩
  · rintro ⟨ζ, rfl⟩
    exact ⟨ζ.1, ζ.2.isSmoothFormOn univ, fun x _ => rfl⟩

/-- An exact form is exact on smaller sets. -/
theorem isExactFormOn_mono (h : IsExactFormOn I U η) (hV : V ⊆ U) : IsExactFormOn I V η :=
  let ⟨ζ, hζ, h⟩ := h
  ⟨ζ, hζ.mono hV, fun x hx => h x (hV hx)⟩

/-- A form that is exact on an open set is smooth there. -/
theorem isSmoothFormOn_of_isExactFormOn (hU : IsOpen U) (h : IsExactFormOn I U η) :
    Manifold.IsSmoothFormOn I U η :=
  let ⟨_, hζ, h⟩ := h
  (hζ.extDeriv hU).congr hU fun x hx => (h x hx).symm

/-- A form that is exact on an open set is closed there. -/
theorem extDeriv_eq_zero_of_isExactFormOn (hU : IsOpen U) (h : IsExactFormOn I U η) {x : M}
    (hx : x ∈ U) : Manifold.extDeriv I η x = 0 := by
  obtain ⟨ζ, hζ, h⟩ := h
  rw [← Manifold.extDeriv_congr_of_eqOn hU h hx]
  exact Manifold.extDeriv_extDeriv_apply hU hζ hx

end General

/-- On a normed space the smooth forms on a set are the smooth maps to the alternating maps. -/
theorem isSmoothFormOn_self {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {k : ℕ} {U : Set E}
    {ζ : E → E [⋀^Fin k]→L[ℝ] ℝ} :
    Manifold.IsSmoothFormOn 𝓘(ℝ, E) (M := E) U ζ ↔ ∀ x ∈ U, ContDiffAt ℝ ∞ ζ x := by
  refine forall₂_congr fun x _ => ?_
  have e : Manifold.formInChartB 𝓘(ℝ, E) (M := E) x ζ = ζ :=
    Manifold.formInChart_modelSpace 𝓘(ℝ, E) x ζ
  have h : ContDiffWithinAt ℝ ∞ ζ (range 𝓘(ℝ, E)) (extChartAt 𝓘(ℝ, E) x x) ↔
      ContDiffAt ℝ ∞ ζ x := by
    simp [chartAt_self_eq, contDiffWithinAt_univ]
  exact (iff_of_eq (congrArg (fun f => ContDiffWithinAt ℝ ∞ f (range 𝓘(ℝ, E))
    (extChartAt 𝓘(ℝ, E) x x)) e)).trans h

/-- The form of the angle, whose value on a vector `v` at `z` is the imaginary part of `v / z`, is
exact on the plane without the half line of the negative numbers: it is the derivative of the
argument. -/
theorem isExactFormOn_angle {θ : ℂ → ℂ [⋀^Fin 1]→L[ℝ] ℝ} (hθ : ∀ z v, θ z v = (v 0 / z).im) :
    IsExactFormOn 𝓘(ℝ, ℂ) (M := ℂ) Complex.slitPlane θ := by
  have h : ∀ z ∈ Complex.slitPlane, HasFDerivAt (fun z => (Complex.log z).im)
      (Complex.imCLM ∘L (z⁻¹ • ContinuousLinearMap.id ℝ ℂ)) z := fun z hz => by
    have e := (Complex.hasStrictDerivAt_log hz).hasDerivAt.hasFDerivAt.restrictScalars ℝ
    refine (Complex.imCLM.hasFDerivAt.comp z e).congr_fderiv ?_
    ext v
    exact congrArg Complex.im (mul_comm v z⁻¹)
  refine ⟨fun z => ContinuousAlternatingMap.constOfIsEmpty ℝ ℂ (Fin 0) (Complex.log z).im,
    isSmoothFormOn_self.2 fun z hz => ?_, fun z hz => ?_⟩
  · exact (ContinuousAlternatingMap.constOfIsEmptyLIE ℝ ℂ ℝ (Fin 0)).contDiff.contDiffAt.comp z
      (Complex.imCLM.contDiff.contDiffAt.comp z ((Complex.contDiffAt_log hz).restrict_scalars ℝ))
  · ext v
    have hv : v = ![v 0] := List.ofFn_inj.mp rfl
    refine (congrArg _ hv).trans ((Manifold.extDeriv_constOfIsEmpty_apply (I := 𝓘(ℝ, ℂ)) (M := ℂ)
      (fun z => (Complex.log z).im) z (h z hz).differentiableAt.mdifferentiableAt (v 0)).trans ?_)
    rw [mfderiv_eq_fderiv, (h z hz).fderiv]
    exact ((hθ z v).trans (congrArg Complex.im (div_eq_inv_mul (α := ℂ) (v 0) z))).symm

/-- The form of the angle is not exact on the plane without the origin: its integral along the unit
circle is `2 π`. -/
theorem not_isExactFormOn_angle {θ : ℂ → ℂ [⋀^Fin 1]→L[ℝ] ℝ} (hθ : ∀ z v, θ z v = (v 0 / z).im) :
    ¬ IsExactFormOn 𝓘(ℝ, ℂ) (M := ℂ) {0}ᶜ θ := by
  rintro ⟨ζ, hζ, h⟩
  obtain ⟨f, rfl⟩ : ∃ f : ℂ → ℝ, ζ = fun z => ContinuousAlternatingMap.constOfIsEmpty ℝ ℂ (Fin 0)
    (f z) := ⟨_, Manifold.eq_constOfIsEmpty ζ⟩
  have hf : ∀ z : ℂ, z ≠ 0 → HasFDerivAt f
      (Complex.imCLM ∘L (z⁻¹ • ContinuousLinearMap.id ℝ ℂ)) z := by
    intro z hz
    have hd : DifferentiableAt ℝ f z :=
      ((ContinuousAlternatingMap.constOfIsEmptyLIE ℝ ℂ ℝ (Fin 0)).symm.contDiff.contDiffAt.comp z
        (isSmoothFormOn_self.1 hζ z hz)).differentiableAt (by simp)
    refine hd.hasFDerivAt.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
    have e := Manifold.extDeriv_constOfIsEmpty_apply (I := 𝓘(ℝ, ℂ)) (M := ℂ) f z
      hd.mdifferentiableAt v
    rw [mfderiv_eq_fderiv] at e
    refine e.symm.trans ((congrArg (fun η : ℂ [⋀^Fin 1]→L[ℝ] ℝ => η ![v]) (h z hz)).trans
      ((hθ z ![v]).trans (congrArg Complex.im ?_)))
    exact div_eq_inv_mul v z
  have hg : ∀ t : ℝ, HasDerivAt (fun t : ℝ => f (Complex.exp (t * Complex.I)) - t) 0 t := by
    intro t
    have h1 : HasDerivAt (fun t : ℝ => Complex.exp (t * Complex.I))
        (Complex.exp (t * Complex.I) * Complex.I) t := by
      simpa using ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const Complex.I).cexp
    refine (((hf _ (Complex.exp_ne_zero (t * Complex.I))).comp_hasDerivAt t h1).sub
      (hasDerivAt_id t)).congr_deriv ?_
    simp
  have h0 := is_const_of_deriv_eq_zero (fun t => (hg t).differentiableAt) (fun t => (hg t).deriv)
    0 (2 * Real.pi)
  simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, sub_zero, Complex.ofReal_mul,
    Complex.ofReal_ofNat, Complex.exp_two_pi_mul_I] at h0
  linarith [Real.pi_pos]

end IsExactFormOnTests

end Published3
