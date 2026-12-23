/-
The feed cluster transformation of a flip of an ideal triangulation.
-/
import Canon.Lemmas.FareySet.SurfaceFeed
import Canon.Lemmas.Links2.Cluster.MutationBack

/-!
# The feed cluster transformation of a flip

An ideal triangulation `T` of a surface has a feed `i_T`. The flip at an edge `E` of `T` is a new
ideal triangulation `T'`, and `i_{T'}` is obtained from `i_T` by mutation. So the flip gives a feed
cluster transformation `c_E` from `i_T` to `i_{T'}`, an isomorphism of the saturated cluster modular
groupoid.

## Main definitions

* `Published2.FeedFlip.mutation`: a mutation of feeds as a morphism of the groupoid.
* `Published2.FeedFlip.feed`: the feed `i_T`.
* `Published2.FeedFlip.flip`: the transformation `c_E`.
-/

noncomputable section

open CategoryTheory Cluster FareySet FareySet.IdealTriangulation

namespace Published2.FeedFlip

universe u

/-- The morphism of the saturated cluster modular groupoid given by a mutation `μ : I → I'` of the
feed `f` in the direction `k`, with value `g`: the class of the feed cluster transformation that
consists of `μ` alone.

See more: fock-goncharov-quantum-dilogarithm p.12 ; fock-goncharov-quantum-dilogarithm p.13 -/
def mutation {f g : IndexedFeed.{u}} (k : f.1) (μ : f.1 ≃ g.1) (h : f.2.IsMutation g.2 k μ) :
    SaturatedModularGroupoid.of f ⟶ SaturatedModularGroupoid.of g :=
  (CategoryTheory.Quotient.functor SaturatedRel.{u}).map (mutationPath k μ h)

variable {S : Type*} [TopologicalSpace S] {G : Type*} {C : Type*} [Group G] [CircularOrder C]
  [MulAction G C] {E : Type*} [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → S} {cusp : C → Filter E} {ι : Type u} [Finite ι]

/-- The feed `i_T` which an ideal triangulation `T` of a surface produces, as an object of the
saturated cluster modular groupoid.  Its indices are the edges of `T`, its matrix is the signed
adjacency matrix and its multipliers are `1`.

See more: fock-goncharov-quantum-dilogarithm p.47
Convention: only G = SL₂ (m = 2); boundary edges are indices like the others, and no flip mutates at them; at self-folded triangles, which the source leaves out, the matrix is that of `FareySet.IdealTriangulation.surfaceFeed`. -/
def feed (T : IdealTriangulation G p cusp ι) : SaturatedModularGroupoid.{u} :=
  SaturatedModularGroupoid.of ⟨FintypeCat.of ι, T.surfaceFeed.toRationalFeed⟩

/-- The feed cluster transformation `c : i_T → i_{T'}` of the flip at the edge `k` of an ideal
triangulation `T`, which produces the ideal triangulation `T'`: the mutation of `i_T` in the
direction `k`, the new edge having the index of the old one.  It is an isomorphism of the saturated
cluster modular groupoid, and its inverse is the transformation of the flip back.

See more: fock-goncharov-quantum-dilogarithm p.47
Convention: only G = SL₂ (m = 2), where the sequence of (m - 1) ^ 2 mutations is one mutation. -/
def flip {T T' : IdealTriangulation G p cusp ι} {k : ι} (h : T.IsFlip T' k) : feed T ≅ feed T' where
  hom := mutation (g := ⟨FintypeCat.of ι, _⟩) k (Equiv.refl ι) h.isMutation_surfaceFeed
  inv := mutation (g := ⟨FintypeCat.of ι, _⟩) k (Equiv.refl ι) h.symm.isMutation_surfaceFeed
  hom_inv_id := map_mutationPath_comp _ _
  inv_hom_id := map_mutationPath_comp _ _

end Published2.FeedFlip
