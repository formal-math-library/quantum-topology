/-
Tests for the pullback of two-forms.
-/
import Canon.Teichmuller.TwoFormPullback
import Mathlib.Analysis.Calculus.DifferentialForm.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Tests for the pullback of two-forms

* On alternating maps it is Mathlib's composition with the derivative.
* The identity changes nothing, composites pull back in turn, and it is linear in the form.
* Values: under `(a, b) ↦ (a², b)` the area form at `(3, 0)` becomes six times itself, and
  `b dA` gets the coefficient at the image point.
-/

namespace Teichmuller.TwoFormPullbackSanity

variable {V W Z : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W] [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- **Mathlib's pullback**: on continuous alternating forms it is composition with the derivative. -/
theorem pullbackTwoForm_eq_compContinuousLinearMap (Φ : V → W) (ω : W → W [⋀^Fin 2]→L[ℝ] ℝ)
    (y v w : V) :
    pullbackTwoForm Φ (fun z a b => ω z ![a, b]) y v w =
      (ω (Φ y)).compContinuousLinearMap (fderiv ℝ Φ y) ![v, w] := by
  rw [pullbackTwoForm, ContinuousAlternatingMap.compContinuousLinearMap_apply]
  congr 1
  ext i; fin_cases i <;> rfl

/-- The identity changes nothing. -/
theorem pullbackTwoForm_id (ω : V → V → V → ℝ) (y v w : V) :
    pullbackTwoForm id ω y v w = ω y v w := by
  simp [pullbackTwoForm]

/-- Composites pull back in turn. -/
theorem pullbackTwoForm_comp (Φ : V → W) (Ψ : W → Z) (ω : Z → Z → Z → ℝ) {y : V}
    (hΦ : DifferentiableAt ℝ Φ y) (hΨ : DifferentiableAt ℝ Ψ (Φ y)) (v w : V) :
    pullbackTwoForm (Ψ ∘ Φ) ω y v w = pullbackTwoForm Φ (pullbackTwoForm Ψ ω) y v w := by
  simp [pullbackTwoForm, fderiv_comp y hΨ hΦ]

/-- It is linear in the form. -/
theorem pullbackTwoForm_add (Φ : V → W) (ω ω' : W → W → W → ℝ) (y v w : V) :
    pullbackTwoForm Φ (ω + ω') y v w = pullbackTwoForm Φ ω y v w + pullbackTwoForm Φ ω' y v w :=
  rfl

/-- **A value**: the area form, with the coefficient read at the image point, pulled back by
`(a, b) ↦ (a ^ 2, b)` at `(3, 0)`. -/
theorem pullbackTwoForm_sq :
    pullbackTwoForm (fun p : ℝ × ℝ => (p.1 ^ 2, p.2))
        (fun z a b => z.1 * (a.1 * b.2 - a.2 * b.1)) (3, 0) (1, 0) (0, 1) = 54 := by
  have h : HasFDerivAt (fun p : ℝ × ℝ => (p.1 ^ 2, p.2))
      (((2 * 3 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ))
      (3, 0) := by
    refine (((hasFDerivAt_fst (p := ((3 : ℝ), (0 : ℝ)))).pow 2).congr_fderiv ?_).prodMk
      hasFDerivAt_snd
    ext <;> simp
  simp [pullbackTwoForm, h.fderiv]
  norm_num

end Teichmuller.TwoFormPullbackSanity
