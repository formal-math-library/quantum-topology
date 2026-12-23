/-
Tests for the feed cluster transformations of flips.
-/
import Canon.Cluster.SaturatedModularGroup.Sanity
import Canon.FareySet.SignedAdjacency.Sanity
import Canon.Lemmas.Cluster.SaturatedMorphism.Invariants
import Canon.Lemmas.FareySet.FeedTransport
import Canon.Published2.Cluster.FeedFlip

/-!
# Tests for the feed cluster transformation of a flip

* A mutation followed by the mutation back is the identity, mutations commute with feed
  isomorphisms, and the mutation of a feed with one index is not the identity.  For the feed of type
  `A₂` a mutation with a transposition has order five.
* The feed of the torus with one puncture has the entries `±2`, its flip has the opposite ones.
* The transformation of the flip back is the inverse.  Composites of flips with the same ends give
  the same isomorphism, and five flips in a pentagon exchange its two diagonals.
-/

namespace Published2.FeedFlip.Tests

open CategoryTheory Cluster Cluster.SaturatedTests FareySet FareySet.IdealTriangulation

universe u

section Mutation

/-- Property: a mutation followed by the mutation back, in the direction `μ k` with the inverse
bijection, is the identity. -/
theorem mutation_comp_back {f g : IndexedFeed.{u}} {k : f.1} {μ : f.1 ≃ g.1}
    (h : f.2.IsMutation g.2 k μ) :
    mutation k μ h ≫ mutation (μ k) μ.symm (isMutation_symm h) = 𝟙 _ :=
  map_mutationPath_comp _ _

/-- Property: a feed isomorphism `σ` carries the mutation in the direction `k` to the mutation in
the direction `σ k`. -/
theorem mutation_comp_iso {f g f' g' : IndexedFeed.{u}} (k : f.1) (μ : f.1 ≃ g.1)
    (σ : f.1 ≃ f'.1) (σ' : g.1 ≃ g'.1) (μ' : f'.1 ≃ g'.1) (hμ : f.2.IsMutation g.2 k μ)
    (hσ : f.2.IsIsomorphism f'.2 σ) (hσ' : g.2.IsIsomorphism g'.2 σ')
    (hμ' : f'.2.IsMutation g'.2 (σ k) μ') (e : μ.trans σ' = σ.trans μ') :
    mutation k μ hμ ≫ isoHom σ' hσ' = isoHom σ hσ ≫ mutation (σ k) μ' hμ' :=
  mutationHom_comp_isoHom_eq k μ σ σ' μ' hμ hσ hσ' hμ' e

/-- Failure: the mutation of the feed with one index, which leads back to this feed, is not the
identity. -/
theorem mutation_ne_id :
    mutation (f := pointFeed 0) (g := pointFeed 0) PUnit.unit (Equiv.refl _)
      (isMutation_pointFeed 0) ≠ 𝟙 _ :=
  mutationHom_pointFeed_ne_id 0 _

/-- Failure: where all entries of the matrix vanish, a mutation in the direction `k` does not commute
with a feed isomorphism that moves `k`. -/
theorem mutation_comp_isoPath_ne {f : IndexedFeed.{u}} (hε : ∀ a b, f.2.ε a b = 0) {k : f.1}
    {σ : f.1 ≃ f.1} (hk : σ k ≠ k) (hσ : f.2.IsIsomorphism f.2 σ)
    (h : f.2.IsMutation f.2 k (Equiv.refl f.1)) :
    mutation k (Equiv.refl f.1) h ≫ (Quotient.functor SaturatedRel).map (isoPath σ hσ) ≠
      (Quotient.functor SaturatedRel).map (isoPath σ hσ) ≫ mutation k (Equiv.refl f.1) h := by
  have := map_mutationPath_comp_isoPath_ne hε hk hσ h
  rwa [Functor.map_comp, Functor.map_comp] at this

/-- Value: for the feed of type `A₂` the mutation in the direction `0` followed by the transposition
of the two indices has order five. -/
theorem orderOf_mutation_A2 :
    ∃ (hμ : feedA2.2.IsMutation feedA2'.2 (0 : Fin 2) (Equiv.refl (Fin 2)))
      (hσ : feedA2'.2.IsIsomorphism feedA2.2 swap01),
      orderOf (toEnd (mutation (f := feedA2) (g := feedA2') (0 : Fin 2) (Equiv.refl (Fin 2)) hμ ≫
        isoHom (f := feedA2') (g := feedA2) swap01 hσ)) = 5 :=
  orderOf_pentagon_feedA2

end Mutation

section Values

open Modular

/-- Value: the feed of the torus with one puncture, triangulated by three edges, has the entries `2`
and `-2` off the diagonal and the multipliers `1`. -/
theorem feed_puncturedTorus :
    ∃ f : RationalFeed (Fin 3), feed puncturedTorus = .of ⟨FintypeCat.of (Fin 3), f⟩ ∧
      f.ε = !![0, -2, 2; 2, 0, -2; -2, 2, 0] ∧ f.d = 1 :=
  ⟨_, rfl, (SignedAdjacencyTests.puncturedTorus_signedAdjacency 0).2, rfl⟩

end Values

section Flip

variable {S : Type*} [TopologicalSpace S] {G : Type*} {C : Type*} [Group G] [CircularOrder C]
  [MulAction G C] {E : Type*} [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → S} {cusp : C → Filter E} {ι : Type u} [Finite ι]

/-- Property: the transformation of the flip back is the inverse. -/
theorem flip_symm {T T' : IdealTriangulation G p cusp ι} {k : ι} (h : T.IsFlip T' k) :
    (flip h).symm = flip h.symm :=
  rfl

/-- Property: the transformations of flips compose to isomorphisms which depend only on the first
and the last triangulation, and which are feed isomorphisms where these two have the same edges. -/
theorem exists_transport (T₀ : IdealTriangulation G p cusp ι) :
    ∃ Φ : ∀ T T' : IdealTriangulation G p cusp ι, feed T ≅ feed T',
      (∀ T T' T'', Φ T T' ≪≫ Φ T' T'' = Φ T T'') ∧
        (∀ (T T' : IdealTriangulation G p cusp ι) (k : ι) (h : T.IsFlip T' k), flip h = Φ T T') ∧
          ∀ (T T' : IdealTriangulation G p cusp ι) (σ : Equiv.Perm ι) (h : T' = T.reindex σ),
            (Φ T T').hom = isoHom (f := ⟨FintypeCat.of ι, T.surfaceFeed.toRationalFeed⟩)
              (g := ⟨FintypeCat.of ι, T'.surfaceFeed.toRationalFeed⟩) σ.symm
                (isIsomorphism_surfaceFeed h) := by
  classical
  have := T₀.isFareyAction
  obtain ⟨Φ, ⟨h1, h2, h3⟩, -⟩ :=
    existsUnique_feedTransport (S := S) (G := G) (p := p) (cusp := cusp) (ι := ι)
  exact ⟨Φ, h1, fun T T' k h => (h2 T T' k h).symm,
    fun T T' σ h => congrArg Iso.hom (h3 T T' σ h)⟩

/-- Property: flips at two edges in either order, where they lead to one triangulation, give the
same transformation. -/
theorem flip_comm {T T₁ T₂ T₃ : IdealTriangulation G p cusp ι} {k l : ι} (h₁ : T.IsFlip T₁ k)
    (h₁₃ : T₁.IsFlip T₃ l) (h₂ : T.IsFlip T₂ l) (h₂₃ : T₂.IsFlip T₃ k) :
    flip h₁ ≪≫ flip h₁₃ = flip h₂ ≪≫ flip h₂₃ := by
  obtain ⟨Φ, h, hf, -⟩ := exists_transport T
  rw [hf, hf, hf, hf, h, h]

end Flip

section Pentagon

open FareySet.Polygon

/-- Value: in a pentagon cut by the diagonals `5` and `6` from one vertex, the flips at `5`, `6`,
`5`, `6`, `5` lead back with the indices of the diagonals exchanged, and the composite of their
transformations is the feed isomorphism of this transposition. -/
theorem flip_pentagon :
    ∃ (h₁ : (pentagon 0 true).IsFlip (pentagon 3 false) 5)
      (h₂ : (pentagon 3 false).IsFlip (pentagon 1 true) 6)
      (h₃ : (pentagon 1 true).IsFlip (pentagon 4 false) 5)
      (h₄ : (pentagon 4 false).IsFlip (pentagon 2 true) 6)
      (h₅ : (pentagon 2 true).IsFlip (pentagon 0 false) 5)
      (h : (pentagon 0 true).surfaceFeed.IsIsomorphism (pentagon 0 false).surfaceFeed.toRationalFeed
        (Equiv.swap 5 6)),
      (flip h₁ ≪≫ flip h₂ ≪≫ flip h₃ ≪≫ flip h₄ ≪≫ flip h₅).hom =
        isoHom (f := ⟨FintypeCat.of (Fin 7), (pentagon 0 true).surfaceFeed.toRationalFeed⟩)
          (g := ⟨FintypeCat.of (Fin 7), (pentagon 0 false).surfaceFeed.toRationalFeed⟩)
          (Equiv.swap 5 6) h := by
  have e : pentagon 0 false = (pentagon 0 true).reindex (Equiv.swap 5 6) :=
    (pentagon_reindex_swap 0 true).symm
  refine ⟨pentagon_isFlip 0 true, pentagon_isFlip 3 false, pentagon_isFlip 1 true,
    pentagon_isFlip 4 false, pentagon_isFlip 2 true, isIsomorphism_swap e, ?_⟩
  obtain ⟨Φ, hc, hf, hr⟩ := exists_transport (pentagon 0 true)
  rw [hf, hf, hf, hf, hf, hc, hc, hc, hc]
  exact (hr _ _ _ e).trans (isoHom_congr (Equiv.symm_swap (5 : Fin 7) 6) _ _)

end Pentagon

end Published2.FeedFlip.Tests
