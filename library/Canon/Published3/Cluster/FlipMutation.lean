import Canon.Lemmas.FareySet.SurfaceFeed
import Canon.QuantumTeichmuller.PtolemyGroupoid

/-!
# Flips of ideal triangulations as mutations of feeds

An ideal triangulation of a surface has a feed, whose indices are the edges and whose matrix is the
signed adjacency matrix. When the triangulation is flipped at an edge, the feed is mutated in the
direction of this edge; when the edges get other labels, the feed changes by an isomorphism.

## Main definition

* `Published3.flipMutation`: the map from the moves of triangulations to the moves of feeds.
-/

noncomputable section

open FareySet FareySet.IdealTriangulation

namespace Published3

universe u

variable {S : Type*} [TopologicalSpace S] {G : Type*} {C : Type*} [Group G] [CircularOrder C]
  [MulAction G C] {E : Type*} [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E]
  {ι : Type u} [Finite ι]

/-- The **mutation of feeds given by a flip**. A labelled ideal triangulation `T` goes to its feed,
with the labels of the edges as indices. A flip from `T` to `T'` at the edge `k` goes to the
mutation in the direction `k`, and a relabelling by the permutation `σ` goes to the isomorphism of
feeds given by `σ`. A composite of flips and relabellings so becomes a feed cluster transformation,
step by step.

See more: fomin-shapiro-thurston-triangulated-surfaces p.17
See more: fock-goncharov-quantum-dilogarithm p.47
Convention: for `SL₂`, where a flip is one mutation; the new edge keeps the label of the old one, so the mutation has the identity as its bijection of indices. -/
def flipMutation (p : E → S) (cusp : C → Filter E) :
    IdealTriangulation G p cusp ι ⥤q Cluster.IndexedFeed.{u} where
  obj T := ⟨FintypeCat.of ι, T.surfaceFeed.toRationalFeed⟩
  map
    | .inl k => .inr ⟨(k.1, Equiv.refl ι), (k.2.isMutation_surfaceFeed :)⟩
    | .inr σ => .inl ⟨σ.1, (isIsomorphism_surfaceFeed σ.2 :)⟩

end Published3
