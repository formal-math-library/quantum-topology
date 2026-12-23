import Canon.Lemmas.Port.Knot.CompanionTorus.NestedTubes
import Canon.Lemmas.Port.Manifold.Smoothing.Straightening
import Canon.Port.CompanionTorus.Proofs.BoundaryBijective
import Canon.Port.CompanionTorus.Statements

/-!
# Nested solid tori cobound a product: proof

The proof is that of the ported lemma.
-/

open Function Metric Set Topology
open scoped Manifold ContDiff unitInterval

namespace Port

-- the imports of the proof put another path to the norm of `ℂ` first; the statement's is kept
attribute [local instance 10000] NormedField.toNormedCommRing
attribute [local instance 10001] Real.normedCommRing
attribute [local instance 10002] chartedSpaceSelf

/-- Nested solid tori whose boundary torus is bijective on fundamental groups cobound a product.

Route: Waldhausen's product theorem for torus regions with bijective fundamental groups
(Hempel, Theorem 10.2) is the ported `Port.exists_product_of_bijective_nested`, which tames the
inner tube and applies `Port.exists_product_of_bijective`; the straightening of handles is
`Port.Smoothing.handleStraightens`. -/
theorem exists_product_nested_solidTori_proved
    (g f : Circle × ℂ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (hg : IsOpenEmbedding g) (hf : IsOpenEmbedding f)
    (hsub : f '' (univ ×ˢ closedBall 0 1) ⊆ g '' (univ ×ˢ ball 0 1))
    (C : Set (Circle × ℂ)) (hC : C = g ⁻¹' (f '' (univ ×ˢ {0})))
    (ι : C(Circle × Circle, ((univ ×ˢ closedBall 0 1) \ C : Set (Circle × ℂ))))
    (hι : ∀ x, (ι x : Circle × ℂ) = (x.1, (x.2 : ℂ)))
    (hπ : ∀ x, Bijective (FundamentalGroup.map ι x)) :
    ∃ h : (Circle × Circle) × I → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      IsClosedEmbedding h ∧
      (∀ x, h (x, 0) = g (x.1, (x.2 : ℂ))) ∧
      (∀ x, h (x, 1) ∈ f '' (univ ×ˢ sphere 0 1)) ∧
      range h = g '' (univ ×ˢ closedBall 0 1) \ f '' (univ ×ˢ ball 0 1) := by
  obtain ⟨ι₀, hι₀, hπ₀⟩ := exists_boundary_bijective_solidTorus hι hπ
  exact exists_product_of_bijective_nested Smoothing.handleStraightens hg hf hsub hC.symm ι₀ hι₀ hπ₀

end Port
