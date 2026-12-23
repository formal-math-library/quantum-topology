/-
Surgery of every slope characterises the unknot: proof.
-/
import Canon.Surgery.UnknotCharacterisation.Proofs.Integral
import Canon.Surgery.UnknotCharacterisation.Proofs.NonIntegral
import Canon.Surgery.UnknotCharacterisation.Proofs.ZeroSlope
import Canon.Surgery.UnknotCharacterisation.Statements

/-!
# Surgery of every slope characterises the unknot: proof

## Main results

* `Knot.isotopicB_unknot_of_surgery_homeomorphPreserves_proved`
-/

noncomputable section

open Metric FurtherProofs.UnknotSurgery
open scoped Manifold ContDiff

namespace Knot

-- the statements were elaborated without these instances of `Geometry.Manifold.VectorField`
attribute [local instance 50] instIsManifoldOfNatWithTopENatOfMinSmoothness
  instIsManifoldOfNatWithTopENatOfMinSmoothness_1 instIsManifoldMinSmoothnessOfNatWithTopENat
  instIsManifoldMinSmoothnessOfNatWithTopENat_1

/-- Dehn surgery characterises the unknot.

Route: a departure from Kronheimer, Mrowka, Ozsváth and Szabó, whose non-vanishing theorem, surgery
exact sequence and Frøyshov invariants in monopole Floer homology are not used.  The slope zero is
Property R (`FurtherProofs.UnknotSurgery.isotopicB_unknot_of_zeroSurgery_homeomorph`).  The other
slopes rest on the theorems on knots with L-space surgeries and the detection of the genus in
Heegaard Floer homology (`FurtherProofs.UnknotSurgery.alexander_shape_of_isLSpace`) and on
Lescop's surgery formula
(`FurtherProofs.IntegralGamma.gamma_eq_zero_of_integralSurgery_diffeomorphic_unknot`): the
integral ones directly (`Knot.isotopicB_unknot_of_integralSurgery_homeomorph`), where a negative
slope becomes positive by a reflection as there (`Knot.exists_mirror_of_homeomorphPreserves`), and
the others through a cable (`Knot.isotopicB_unknot_of_nonIntegralSurgery_homeomorph`). -/
theorem isotopicB_unknot_of_surgery_homeomorphPreserves_proved
    (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (T : Tube K) (hT : T.IsZeroFramed)
    (U : Tube unknot.toSphere) (hU : U.IsZeroFramed) (r : ℚ)
    {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] (oM : Manifold.Orientation (𝓡 3) M)
    (hM : Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T
      ![r.num] ![(r.den : ℤ)] oM)
    {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
    [IsManifold (𝓡 3) ∞ N] (oN : Manifold.Orientation (𝓡 3) N)
    (hN : Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) U
      ![r.num] ![(r.den : ℤ)] oN)
    (f : M ≃ₜ N) (hf : oM.HomeomorphPreserves oN f) :
    K.IsotopicB unknot.toSphere := by
  by_cases hd : r.den = 1
  · rw [hd, Nat.cast_one] at hM hN
    rcases eq_or_ne r.num 0 with h0 | h0
    · rw [h0] at hM hN
      exact isotopicB_unknot_of_zeroSurgery_homeomorph hT hU hM hN f
    · exact isotopicB_unknot_of_integralSurgery_homeomorph hT hU h0 hM hN f hf
  · exact isotopicB_unknot_of_nonIntegralSurgery_homeomorph hT hU r.isCoprime_num_den
      (by have := r.den_pos; omega) hM hN f hf

end Knot

end
