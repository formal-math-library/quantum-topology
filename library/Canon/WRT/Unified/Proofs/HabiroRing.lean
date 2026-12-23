import Canon.Bridge.Proofs.WRT.HomologySphereValues
import Canon.Bridge.Proofs.WRT.LinkPresentation
import Canon.WRT.Unified.Statements

/-!
# The unified invariant of integral homology spheres: proof

Habiro's theorem that one element of the Habiro ring gives the values at all roots of unity.

## Main results

* `WRT.exists_habiroRing_forall_isValue_iff_eq_eval_proved`
-/

open scoped Manifold ContDiff LaurentPolynomial

universe u

namespace WRT

/-- Habiro's theorem on the unified invariant.

Route: Habiro deduces this from his Theorems 10.2 and 11.1; Theorem 10.2, that the element does not
depend on the link, is proved as in his Section 11.4, without Theorem 10.1 on moves between
admissible links. The manifold is surgery on a framed link
(`Kirby.exists_isSurgery_of_isIntegralHomologySphere`, Lickorish and Wallace), and a value of a link
is the value of the presented manifold (`WRT.exists_isSurgery_and_isWRTInvariant_of_isLinkValue`).
By Theorem 11.1 one element of the Habiro ring has the values `τ_ζ`
(`Canon.ClosedOrientedManifold.exists_isWRTInvariant_eval`). As there, the coefficients of the
coloured Jones function of an algebraically split link are divisible, by Theorem 8.2
(`Canon.SpatialFramedLink.exists_cyclotomicExpansion_of_diagonal`), and at a root of unity the twist
element and the Kirby colour agree, by Lemma 11.2 (`Canon.sum_kirby_cyclotomicBasis`). The values do
not depend on the link, by Kirby's theorem (`Canon.ClosedOrientedManifold.IsWRTInvariant.unique`),
and determine the element, by Proposition 1.1
(`Canon.ClosedOrientedManifold.IsUnifiedWRTInvariant.eq`). Departure: no admissible link is needed,
as handle slides and blow-ups give each link an algebraically split link framed `±1` with the same
values, and Lemma 11.2 is applied to the terms of the coloured Jones function, without the surgeries
on circles of Theorem 9.4. These steps are proved for another model of manifolds and links
(`Canon.QuantumInvariant.exists_unifiedWRTInvariant_proved`) and carried over by
`WRT.exists_habiroRing_isValue_iff`. -/
theorem exists_habiroRing_forall_isValue_iff_eq_eval_proved (M : Type u) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    (o : Manifold.Orientation (𝓡 3) M) (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M) :
    ∃ J : HabiroRingB,
      (∀ (ζ : ℂ) (hζ : IsOfFinOrder ζ) (A : ℂˣ), (A : ℂ) ^ 4 = ζ →
        IsPrimitiveRoot (A : ℂ) (4 * orderOf ζ) →
          ∀ t : ℂ, IsValue (orderOf ζ) A M o t ↔ t = HabiroRingB.eval ζ hζ J) ∧
      ∀ (M' : Type u) [TopologicalSpace M'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M']
        [IsManifold (𝓡 3) ∞ M'] (o' : Manifold.Orientation (𝓡 3) M') (h : M ≃ₜ M'),
        o.HomeomorphPreserves o' h →
        ∀ (ζ : ℂ) (hζ : IsOfFinOrder ζ) (A : ℂˣ), (A : ℂ) ^ 4 = ζ →
          IsPrimitiveRoot (A : ℂ) (4 * orderOf ζ) →
            ∀ t : ℂ, IsValue (orderOf ζ) A M' o' t ↔ t = HabiroRingB.eval ζ hζ J :=
  exists_habiroRing_isValue_iff
    (fun _ _ hr hA => exists_isSurgery_and_isWRTInvariant_of_isLinkValue hr hA)
    Kirby.exists_isSurgery_of_isIntegralHomologySphere o hM

end WRT
