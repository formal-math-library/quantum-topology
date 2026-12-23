/-
Tests of the sutured manifold complementary to a Seifert surface.
-/
import Canon.Knot.Sphere
import Canon.Knot.Standard
import Canon.Models.Published5.SeifertBall
import Canon.Models.Published5.SeifertComplement
import Canon.Published5.SeifertComplement

/-!
# Tests of the sutured manifold complementary to a Seifert surface

* Properties: the parts `R₊` and `R₋` are copies of the surface; the manifold meets the surface in
  the link; it is balanced; the orientation of the ambient manifold and the direction of the link
  are determined; diffeomorphisms of the ambient manifold carry complements to complements.
* Example: the half of a great sphere bounded by the unknot of the 3-sphere, whose complement is a
  ball, taut and a product.
* Non-examples: the same ball with the other orientation of the sphere, with the reversed unknot, or
  with another half of a great sphere.
-/

namespace Published5.SeifertComplementSanity

open Manifold Set Sutured Topology
open scoped ContDiff

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {n : ℕ}
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {oY : Manifold.Orientation (𝓡 3) Y} {L : Knot.Link (𝓡 3) Y n} {F : Set Y} {γ : SuturedManifold o}
  {j : M → Y}

/-- Property.  The two parts `R₊` and `R₋` of the boundary are copies of the surface. -/
theorem nonempty_homeomorph (h : IsSeifertComplement oY L F γ j) :
    Nonempty (γ.rPlus ≃ₜ F) ∧ Nonempty (γ.rMinus ≃ₜ F) :=
  ⟨h.nonempty_homeomorph_rPlus, h.nonempty_homeomorph_rMinus⟩

/-- Property.  The manifold meets the surface in the link. -/
theorem range_inter (h : IsSeifertComplement oY L F γ j) : range j ∩ F = L.carrier :=
  h.range_inter

/-- Property.  In a connected manifold the complement of a non-empty Seifert surface is a balanced
sutured manifold. -/
theorem isBalanced [ConnectedSpace Y] (h : IsSeifertComplement oY L F γ j) (hF : F.Nonempty) :
    γ.IsBalanced :=
  h.isBalanced hF

/-- Property.  The orientation of the ambient manifold is determined. -/
theorem not_isSeifertComplement_neg [Nonempty M] (h : IsSeifertComplement oY L F γ j) :
    ¬ IsSeifertComplement (-oY) L F γ j :=
  h.not_neg

/-- Property.  The direction of the link is determined. -/
theorem not_isSeifertComplement_reverse (hn : n ≠ 0) (h : IsSeifertComplement oY L F γ j) :
    ¬ IsSeifertComplement oY L.reverse F γ j :=
  h.not_reverse hn

/-- Property.  A diffeomorphism of the ambient manifolds carries the complement of a Seifert surface
to the complement of the image of the surface. -/
theorem isSeifertComplement_mapDiffeo {Y' : Type*} [TopologicalSpace Y']
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y'] [T2Space Y'] [IsManifold (𝓡 3) ∞ Y']
    {oY' : Manifold.Orientation (𝓡 3) Y'} (h : IsSeifertComplement oY L F γ j)
    (Φ : Y ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ Y') (hΦ : oY.Preserves oY' Φ) :
    IsSeifertComplement oY' (L.mapDiffeo Φ) (Φ '' F) γ (Φ ∘ j) :=
  h.mapDiffeo Φ hΦ

/-- Example.  The unknot `x₂ = x₃ = 0` of the 3-sphere bounds the half `x₂ = 0`, `x₃ ≥ 0` of a great
sphere.  The half `x₃ ≤ 0` of the 3-sphere is its complement, and it is taut and a product.
Non-examples: it is not the complement for the other orientation of the 3-sphere, for the reversed
unknot, or of the half `x₃ = 0`, `x₂ ≥ 0` of another great sphere. -/
theorem exists_isSeifertComplement_disc : ∃ (M : Type) (_ : TopologicalSpace M)
    (_ : ChartedSpace (EuclideanHalfSpace 3) M) (_ : IsManifold (𝓡∂ 3) ∞ M) (_ : CompactSpace M)
    (_ : T2Space M) (o : Manifold.Orientation (𝓡∂ 3) M) (γ : SuturedManifold o)
    (j : M → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
    IsSeifertComplement (sphereOrientation 3) Knot.unknot.toSphere {x | x.1 2 = 0 ∧ 0 ≤ x.1 3} γ j ∧
      range j = {x | x.1 3 ≤ 0} ∧ γ.IsTaut ∧ γ.IsProduct ∧
      ¬ IsSeifertComplement (-sphereOrientation 3) Knot.unknot.toSphere
        {x | x.1 2 = 0 ∧ 0 ≤ x.1 3} γ j ∧
      ¬ IsSeifertComplement (sphereOrientation 3) Knot.unknot.toSphere.reverse
        {x | x.1 2 = 0 ∧ 0 ≤ x.1 3} γ j ∧
      ¬ IsSeifertComplement (sphereOrientation 3) Knot.unknot.toSphere
        {x | x.1 3 = 0 ∧ 0 ≤ x.1 2} γ j := by
  have h1 : Knot.OpenBook.page SeifertBall.up = {x | x.1 2 = 0 ∧ 0 ≤ x.1 3} := by
    ext x
    simp [Knot.OpenBook.page, SeifertBall.up, Complex.ext_iff, and_comm]
  have h := h1 ▸ SeifertBall.isSeifertComplement_page
  refine ⟨ClosedBall 3, _, _, _, _, _, _, Test.ballSutured, SeifertBall.lower, h,
    SeifertBall.range_lower, Test.isTaut_ballSutured, Test.isProduct_ballSutured, h.not_neg,
    h.not_reverse one_ne_zero, fun h' => ?_⟩
  let x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := ⟨EuclideanSpace.single 2 1, by simp⟩
  have hx : x ∈ Knot.unknot.toSphere.carrier :=
    h'.range_inter.subset ⟨SeifertBall.range_lower.superset (by simp [x]), by simp [x]⟩
  simpa [x] using (h.range_inter.superset hx).2.1

end Published5.SeifertComplementSanity
