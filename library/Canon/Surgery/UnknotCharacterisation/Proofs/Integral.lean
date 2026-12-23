/-
Integral surgeries that tell the unknot apart.
-/
import Canon.Lemmas.Manifold3.OrientedSurgeryDiffeomorph
import Canon.Lemmas.Manifold3.OrientedSurgeryClosed
import Canon.Lemmas.FurtherProofs.IntegralGamma.Proofs.Knots
import Canon.Surgery.UnknotCharacterisation.Proofs.Diffeomorph
import Canon.Surgery.UnknotCharacterisation.Proofs.LSpaceGenus
import Canon.Surgery.UnknotCharacterisation.Proofs.LensLSpace
import Canon.Surgery.UnknotCharacterisation.Proofs.Mirror

/-!
# Integral slopes and the unknot

A knot with a surgery of slope `n ≥ 1` homeomorphic, preserving orientations, to that of the
unknot has a lens space as this surgery, so it is a knot with an L-space surgery; Lescop's formula
makes `Γ` of its Alexander polynomial vanish, and it is the unknot.  A negative slope is the
positive slope of the mirror image with the orientations reversed.

## Main results

* `Knot.isotopicB_unknot_of_posIntegralSurgery_homeomorph`
* `Knot.isotopicB_unknot_of_integralSurgery_homeomorph`
-/

noncomputable section

open Metric HeegaardFloer FurtherProofs.IntegralGamma FurtherProofs.UnknotSurgery
open scoped Manifold ContDiff LaurentPolynomial

namespace Knot

-- the statements were elaborated without these instances of `Geometry.Manifold.VectorField`
attribute [local instance 50] instIsManifoldOfNatWithTopENatOfMinSmoothness
  instIsManifoldOfNatWithTopENatOfMinSmoothness_1 instIsManifoldMinSmoothnessOfNatWithTopENat
  instIsManifoldMinSmoothnessOfNatWithTopENat_1

variable {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {T : Tube K}
  {U : Tube unknot.toSphere} {n : ℤ}
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {oM : Manifold.Orientation (𝓡 3) M}
  {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {oN : Manifold.Orientation (𝓡 3) N}

/-- A knot whose surgery of slope `n ≥ 1` is homeomorphic, preserving orientations, to that of the
unknot is isotopic to the unknot. -/
theorem isotopicB_unknot_of_posIntegralSurgery_homeomorph (hT : T.IsZeroFramed)
    (hU : U.IsZeroFramed) (hn : 1 ≤ n)
    (hM : Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T ![n] ![1] oM)
    (hN : Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) U ![n] ![1] oN)
    (f : M ≃ₜ N) (hf : oM.HomeomorphPreserves oN f) :
    K.IsotopicB unknot.toSphere := by
  obtain ⟨P, _, _, _, oP, hP⟩ := Manifold3.exists_isOrientedDehnSurgery_sphere T hM.2.1
    (p := ![n]) (q := ![1]) fun i => by rw [Subsingleton.elim i 0]; exact isCoprime_one_right
  have := hP.1
  obtain ⟨φ, -⟩ := hP.exists_diffeomorph hM
  have hL : IsLSpace P :=
    isLSpace_of_homeomorph_surgery_unknot U hU hn hN (φ.toHomeomorph.trans f)
  have e : ∀ k : ℤ, (![k] : Fin 1 → ℤ) = fun _ => k := fun k => funext fun i => by fin_cases i; rfl
  have hY : DehnSurgery.IsKnotFilling T n 1 P := ⟨hT, oP, by rw [e n, e 1] at hP; exact hP⟩
  obtain ⟨Δ, hΔ, -⟩ := Alexander.existsUnique_isNormalizedAlexanderPolynomial_complement K
  exact isotopicB_unknot_of_isLSpace_of_gamma_eq_zero hn hY hL hΔ
    (gamma_eq_zero_of_integralSurgery_diffeomorphic_unknot hT hU hM hN
      (diffeomorphic_of_surgery_homeomorphPreserves hM hN hf) hΔ)

/-- A knot whose surgery of slope `n ≠ 0` is homeomorphic, preserving orientations, to that of the
unknot is isotopic to the unknot: for negative `n` pass to the mirror image. -/
theorem isotopicB_unknot_of_integralSurgery_homeomorph (hT : T.IsZeroFramed)
    (hU : U.IsZeroFramed) (hn : n ≠ 0)
    (hM : Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T ![n] ![1] oM)
    (hN : Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) U ![n] ![1] oN)
    (f : M ≃ₜ N) (hf : oM.HomeomorphPreserves oN f) :
    K.IsotopicB unknot.toSphere := by
  rcases hn.lt_or_gt with h | h
  · obtain ⟨T', U', hT', hU', hM', hN', hf'⟩ :=
      exists_mirror_of_homeomorphPreserves hT hU hM hN hf
    exact isotopicB_unknot_mapDiffeo_reflect_iff.1
      (isotopicB_unknot_of_posIntegralSurgery_homeomorph hT' hU' (by omega) hM' hN' f hf')
  · exact isotopicB_unknot_of_posIntegralSurgery_homeomorph hT hU (by omega) hM hN f hf

end Knot

end
