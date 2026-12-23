/-
The splitting theorem for stated skein algebras: proof.
-/
import Canon.Lemmas.Skein.Cut.CommuteCuts
import Canon.Lemmas.Skein.SplittingInjective
import Canon.Skein.Splitting.Statements

/-!
# Splitting stated skein algebras: proof of the splitting theorem

The splitting theorem of `Canon.Skein.Splitting.Statements` is proved: for the gluing of two
boundary edges of a punctured bordered surface there is exactly one splitting homomorphism, it
is injective, and the splitting homomorphisms of two disjoint arcs commute.

* Existence and uniqueness: `Surface.IsEdgeGluing.existsUnique_isSplittingHom`.
* Injectivity: `Skein.IsSplittingHom.injective`, by reduction to a surface with an ideal
  triangulation, where the splitting homomorphism is a factor of the triangular decomposition.
* Commutation: `Skein.IsSplittingHom.comp_eq_comp`.
-/

open scoped Manifold ContDiff

universe u v

namespace Skein

/-- **Splitting theorem** for stated skein algebras (Lê, *Triangular decomposition of skein
algebras*, Theorem 3.1).  (a), (b): for the gluing `pr : S₀ → S` of two different boundary edges
`a` and `b` of a punctured bordered surface `S₀` there is exactly one homomorphism of algebras
`θ` from the stated skein algebra of `S` to that of `S₀` which sends the class of every stated
tangle vertically transverse to the arc `pr '' a` to the sum of the classes of its lifts, and
`θ` is injective.  (c): the two composites of splitting homomorphisms for two disjoint arcs, cut
in either order, are equal.

Route: the published proof has three parts.
* (a): the source shows that the sum of the lifts of a tangle vertically transverse to the arc
  does not change under isotopy, by the moves IIa, IIIa and IV of tangle diagrams through the
  arc, and that it respects the defining relations, which are local.  Here
  `Surface.IsEdgeGluing.existsUnique_isSplittingHom`: an edge gluing is a cut along a wall curve
  (`Surface.IsEdgeGluing.isWallCut`), and the cut theorem
  `Skein.IsWallCut.existsUnique_linearMap_finsum_lifts` gives the linear map, which is
  multiplicative and the only one with the formula.  Tangles transverse to the arc take the
  place of diagrams (`Skein.StatedSkein.existsUnique_linearMap_of_wall_moves`): move IIIa is an
  isotopy of transverse tangles (`Skein.IsWallCut.finsum_lifts_eq_of_isWallIsotopic`), move IIa
  is `Skein.IsWallCut.finsum_lifts_eq_of_isWallCupMove` and move IV
  `Skein.IsWallCut.finsum_lifts_eq_of_isWallHeightExchange`.  The values of trivial arcs of
  Lemma 2.3 are `Skein.StatedSkein.mk_turnArc_neg_one` and `Skein.StatedSkein.mk_turnArc_one`.
* (c): immediate from the definition in the source; here `Skein.IsSplittingHom.comp_eq_comp`,
  on a stated tangle transverse to both arcs.
* (b): the source uses the basis of the stated skein module of Theorem 2.11 and the leading
  terms of §2.12: for a basis diagram in normal position to the arc, the lift with all new
  states `+` is the leading term of its image, (29), and determines the diagram, (30).

Departure: (b) is not proved by the basis of Theorem 2.11 and normal position to one arc, but
by reduction to the injectivity of the triangular decomposition with coefficients in a module
(`Skein.IsTriangularDecomposition.rTensor_injective`, by leading terms in the tensor power, as
in the proof of the triangular decomposition itself), in four steps assembled in
`Skein.IsSplittingHom.injective`.
* `Skein.IsSplittingHom.injective_of_forall_touched`: the connected components of the cut
  surface which meet neither edge give a tensor factor on which the homomorphism is the
  identity (`Skein.IsSplittingHom.injective_of_isSummand`); it remains to prove that `θ ⊗ L` is
  injective for every module `L` when every component meets an edge.
* `Skein.IsSplittingHom.exists_finite_retract`: behind each of the two edges the surfaces are
  pushed off an interior point (`Surface.IsEdgeGluing.exists_puncture_push`); this makes the
  stated skein modules retracts of those of the surfaces with two more punctures, compatibly
  with the splitting homomorphisms (`Skein.IsSplittingHom.exists_retract_of_push`), and
  injectivity with coefficients passes to a retract
  (`LinearMap.injective_rTensor_of_retract`).
* `Surface.IsPuncturedBordered.exists_idealTriangulation_isSmooth_compl`: a punctured bordered
  surface all of whose components have boundary and an interior puncture has a smooth ideal
  triangulation, by the classification of compact surfaces with marked points
  (`Surface.exists_diffeomorph_image_eq_of_marked`) and a surface glued from ideal triangles
  for every type (`Surface.IdealRealization.exists_baseModel`), further punctures on the
  boundary being removed by subdivision
  (`Surface.IdealTriangulation.IsSmooth.exists_isSmooth_compl_finite`).
* `Skein.IsSplittingHom.injective_rTensor_of_isSmooth`: an ideal triangulation of the cut
  surface descends to the glued surface after a slide of one face along the seam
  (`Surface.IsEdgeGluing.exists_idealTriangulation_isSmooth`); the triangular decomposition of
  the glued surface is the one of the cut surface after the splitting homomorphism
  (`Skein.IsTriangularDecomposition.apply_eq_apply_of_isCutMap`), and it is injective with
  coefficients (`Skein.IsTriangularDecomposition.rTensor_injective_of_comp_eq`). -/
theorem splitting_homomorphism_proved (R : Type v) [CommRing R] (r : Rˣ) :
    (∀ (S₀ S : Type u) [TopologicalSpace S₀] [ChartedSpace (EuclideanHalfSpace 2) S₀]
        [IsManifold (𝓡∂ 2) ∞ S₀] [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
        [IsManifold (𝓡∂ 2) ∞ S] (o₀ : Manifold.Orientation (𝓡∂ 2) S₀)
        (o : Manifold.Orientation (𝓡∂ 2) S) (a b : Set S₀) (pr : S₀ → S),
        Surface.IsPuncturedBordered o₀ → Surface.IsEdgeGluing o₀ o a b pr →
        ∃ θ : StatedSkein o R r →ₐ[R] StatedSkein o₀ R r,
          IsSplittingHom a b pr θ ∧ Function.Injective θ ∧
          ∀ θ' : StatedSkein o R r →ₐ[R] StatedSkein o₀ R r,
            IsSplittingHom a b pr θ' → θ' = θ) ∧
    ∀ (S S₁ S₂ S₁₂ : Type u) [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
      [IsManifold (𝓡∂ 2) ∞ S] [TopologicalSpace S₁] [ChartedSpace (EuclideanHalfSpace 2) S₁]
      [IsManifold (𝓡∂ 2) ∞ S₁] [TopologicalSpace S₂] [ChartedSpace (EuclideanHalfSpace 2) S₂]
      [IsManifold (𝓡∂ 2) ∞ S₂] [TopologicalSpace S₁₂] [ChartedSpace (EuclideanHalfSpace 2) S₁₂]
      [IsManifold (𝓡∂ 2) ∞ S₁₂] (o : Manifold.Orientation (𝓡∂ 2) S)
      (o₁ : Manifold.Orientation (𝓡∂ 2) S₁) (o₂ : Manifold.Orientation (𝓡∂ 2) S₂)
      (o₁₂ : Manifold.Orientation (𝓡∂ 2) S₁₂) (a₁ b₁ a₂ b₂ : Set S) (p₁ : S → S₁) (p₂ : S → S₂)
      (q₁ : S₁ → S₁₂) (q₂ : S₂ → S₁₂),
      Surface.IsPuncturedBordered o →
      Surface.IsEdgeGluing o o₁ a₁ b₁ p₁ → Surface.IsEdgeGluing o o₂ a₂ b₂ p₂ →
      Surface.IsEdgeGluing o₁ o₁₂ (p₁ '' a₂) (p₁ '' b₂) q₁ →
      Surface.IsEdgeGluing o₂ o₁₂ (p₂ '' a₁) (p₂ '' b₁) q₂ → q₁ ∘ p₁ = q₂ ∘ p₂ →
      ∀ (θ₁ : StatedSkein o₁ R r →ₐ[R] StatedSkein o R r)
        (θ₂ : StatedSkein o₂ R r →ₐ[R] StatedSkein o R r)
        (η₁ : StatedSkein o₁₂ R r →ₐ[R] StatedSkein o₁ R r)
        (η₂ : StatedSkein o₁₂ R r →ₐ[R] StatedSkein o₂ R r),
        IsSplittingHom a₁ b₁ p₁ θ₁ → IsSplittingHom a₂ b₂ p₂ θ₂ →
        IsSplittingHom (p₁ '' a₂) (p₁ '' b₂) q₁ η₁ →
        IsSplittingHom (p₂ '' a₁) (p₂ '' b₁) q₂ η₂ →
        θ₁.comp η₁ = θ₂.comp η₂ := by
  refine ⟨fun S₀ S _ _ _ _ _ _ o₀ o a b pr hS₀ h => ?_,
    fun S S₁ S₂ S₁₂ _ _ _ _ _ _ _ _ _ _ _ _ o o₁ o₂ o₁₂ a₁ b₁ a₂ b₂ p₁ p₂ q₁ q₂ _ _ _ _ _ hq
      θ₁ θ₂ η₁ η₂ hθ₁ hθ₂ hη₁ hη₂ => hθ₁.comp_eq_comp hθ₂ hη₁ hη₂ hq⟩
  obtain ⟨θ, hθ, huniq⟩ := h.existsUnique_isSplittingHom (R := R) (r := r)
  exact ⟨θ, hθ, hθ.injective hS₀, fun θ' hθ' => huniq θ' hθ'⟩

end Skein
