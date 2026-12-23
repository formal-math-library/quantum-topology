/-
Non-integral surgery detects the unknot: proof.
-/
import Canon.Manifold3.CyclicSurgery.Proofs.Integrality
import Canon.Surgery.UnknotCharacterisation.Proofs.NonIntegralOfCyclic
import Canon.Surgery.UnknotCharacterisation.Statements

/-!
# Non-integral surgery detects the unknot

* `Knot.isotopicB_unknot_of_nonIntegralSurgery_proved`: a knot whose surgery of a slope that is
  not an integer is that on the unknot, with orientations, is the unknot.
-/

open Metric
open scoped Manifold ContDiff

namespace Knot

/-- The proof of `Knot.isotopicB_unknot_of_nonIntegralSurgery`.

Route: the source draws the case of non-integral slopes from the cyclic surgery theorem of Culler,
Gordon, Luecke and Shalen (`Knot.eq_one_or_eq_neg_one_of_isCyclic_surgery_proved`), which makes the
knot a torus knot; the surgery formula of Casson and Walker
(`Knot.gamma_eq_zero_of_surgery_homeomorphPreserves_unknot`) with
`Knot.gamma_torusKnot_ne_zero` singles out the unknot among torus knots
(`Knot.isotopicB_unknot_of_nonIntegralSurgery_of_cyclic`). Departure: the source's second proof,
the reduction to integral slopes in Theorem 7.6 by the surgery exact sequence of monopole Floer
homology and the non-vanishing theorem for taut foliations, is not used. -/
theorem isotopicB_unknot_of_nonIntegralSurgery_proved
    (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (T : Tube K) (hT : T.IsZeroFramed)
    (U : Tube unknot.toSphere) (hU : U.IsZeroFramed)
    (p q : ℤ) (hpq : IsCoprime p q) (hq : 2 ≤ q)
    {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] (oM : Manifold.Orientation (𝓡 3) M)
    (hM : Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T ![p] ![q] oM)
    {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
    [IsManifold (𝓡 3) ∞ N] (oN : Manifold.Orientation (𝓡 3) N)
    (hN : Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) U ![p] ![q] oN)
    (f : M ≃ₜ N) (hf : oM.HomeomorphPreserves oN f) :
    K.IsotopicB unknot.toSphere :=
  isotopicB_unknot_of_nonIntegralSurgery_of_cyclic
    (fun K ν hν hK p q hq W _ hW x hc =>
      eq_one_or_eq_neg_one_of_isCyclic_surgery_proved K ν hν hK p q hq W hW x hc)
    K T hT U hU p q hpq hq oM hM oN hN f hf

end Knot
