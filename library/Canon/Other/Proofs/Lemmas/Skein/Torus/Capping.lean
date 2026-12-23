import Canon.Other.Proofs.Lemmas.Skein.Torus.PuncturedLines
import Canon.Other.Proofs.Lemmas.Skein.Torus.PuncturedSymmetry
import Canon.Other.Proofs.Lemmas.Skein.Torus.Threaded

/-!
# Capping the puncture on the standard lines

On the torus straight lines of one slope are isotopic by a translation, so filling the puncture
sends the class of a line to the threaded element of its slope, and threaded elements to threaded
elements.
-/

noncomputable section

open scoped Manifold ContDiff
open Real Set

namespace Canon.Skein.Torus

variable {R : Type*} [CommRing R] (A : Rˣ) {p q : ℤ}

/-- Straight lines of one slope are isotopic on the torus. -/
lemma curve_isIsotopic_curve_one (a : Torus) (h : IsCoprime p q) :
    (curve a p q h).IsIsotopic (curve 1 p q h) := by
  obtain ⟨x, hx⟩ : ∃ x, Circle.exp x = a.1 := ⟨_, Circle.exp_arg _⟩
  obtain ⟨y, hy⟩ : ∃ y, Circle.exp y = a.2 := ⟨_, Circle.exp_arg _⟩
  let c : ℝ → ℝ := fun s => 1 - s
  refine ⟨fun s => curve (Circle.exp (c s * x), Circle.exp (c s * y)) p q h, ?_, ?_, ?_⟩
  · have hb : ∀ z : ℝ, ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓡 1) ∞
        fun u : ℝ × ℝ => Circle.exp (c u.1 * z) := fun z =>
      contMDiff_circleExp.comp
        (((contDiff_const.sub contDiff_id).mul contDiff_const).contMDiff.comp contMDiff_fst)
    have he : ∀ k : ℤ, ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓡 1) ∞
        fun u : ℝ × ℝ => Circle.exp (2 * π * k * u.2) := fun k =>
      contMDiff_circleExp.comp ((contDiff_const.mul contDiff_id).contMDiff.comp contMDiff_snd)
    exact ((hb x).mul (he p)).prodMk ((hb y).mul (he q))
  · simp [c, curve, hx, hy]
  · simp [c, ← Prod.one_eq_mk]

/-- On the torus the class of a straight line depends only on its slope. -/
lemma mk_curve_eq (a : Torus) (h : IsCoprime p q) :
    SkeinAlgebra.mk orientation R A (curve a p q h).flatLift =
      SkeinAlgebra.mk orientation R A (curve 1 p q h).flatLift :=
  SkeinAlgebra.mk_eq_of_isIsotopic _ R A (curve_isIsotopic_curve_one a h).flatLift

/-- The map of skein algebras filling the puncture. -/
abbrev capping : SkeinAlgebra puncturedOrientation R A →ₐ[R] SkeinAlgebra orientation R A :=
  SkeinAlgebra.inducedMap R A contMDiff_subtype_val Subtype.val_injective
    (ManifoldOrientation.isOrientationPreserving_comap _ _ _ _)

/-- Filling the puncture sends a line avoiding it to the line. -/
lemma capping_restrictToPunctured (γ : SimpleClosedCurve ((𝓡 1).prod (𝓡 1)) Torus)
    (hγ : ∀ t, γ t ≠ puncture) :
    capping A (SkeinAlgebra.mk puncturedOrientation R A (restrictToPunctured γ hγ).flatLift) =
      SkeinAlgebra.mk orientation R A γ.flatLift :=
  SkeinAlgebra.map_mk_flatLift_of_range_eq A _ _ _ _ γ (range_comp _ _).symm

/-- Filling the puncture sends the standard line to the curve of its slope. -/
lemma capping_puncturedLine (h : IsCoprime p q) :
    capping A (SkeinAlgebra.mk puncturedOrientation R A (puncturedLine p q h).flatLift) =
      SkeinAlgebra.mk orientation R A (curve 1 p q h).flatLift := by
  rw [puncturedLine, offsetLine, capping_restrictToPunctured]
  exact mk_curve_eq A _ h

/-- Filling the puncture sends threaded elements to threaded elements. -/
theorem capping_puncturedThreaded (p q : ℤ) :
    capping A (puncturedThreaded A p q) = threaded A p q := by
  rw [puncturedThreaded, threaded]
  split_ifs with h0
  · exact map_ofNat _ 2
  · rw [← Polynomial.aeval_algHom_apply, capping_puncturedLine]

/-- Filling the puncture sends the three standard curves to the threaded curves of their slopes. -/
theorem capping_standardCurves :
    capping A (puncturedClass A x₁) = threaded A 1 0 ∧
      capping A (puncturedClass A x₂) = threaded A 0 1 ∧
        capping A (puncturedClass A x₃) = threaded A 1 1 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [threaded_of_isCoprime A 1 0 isCoprime_one_left]
    exact capping_restrictToPunctured A _ _
  · rw [threaded_of_isCoprime A 0 1 isCoprime_one_right]
    exact capping_restrictToPunctured A _ _
  · rw [threaded_of_isCoprime A 1 1 isCoprime_one_left, ← mk_curve_eq A (1, Circle.exp π)]
    exact capping_restrictToPunctured A _ _

end Canon.Skein.Torus
