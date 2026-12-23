import Canon.InfinityCat.InfinityOperad
import Canon.InfinityCat.OperadAlgebra
import Canon.Lemmas.InfinityCat.CoCartesianDegenerate
import Canon.Lemmas.InfinityCat.NerveInnerFibration

/-!
# ∞-preoperads

An ∞-preoperad is a simplicial set over the nerve of pointed finite sets some of whose edges are
marked, all marked edges lying over inert maps.  An ∞-operad is one, with its inert edges marked.

## Main definitions

* `Published2.InfinityPreoperad`: the ∞-preoperads, with their category.
* `Published2.InfinityPreoperad.ofOperad`: the ∞-preoperad of an ∞-operad.
-/

universe u

open CategoryTheory Simplicial SSet InfinityCat

namespace Published2

/-- An **∞-preoperad** `(X, M)`: a simplicial set `X` with a map to the nerve of pointed finite sets
and a collection `M` of marked edges of `X`, which contains the degenerate edges, such that every
marked edge lies over an inert map of pointed finite sets.

See more: lurie-ha p.188
See more: standard textbooks -/
structure InfinityPreoperad : Type (u + 1) where
  /-- The simplicial set. -/
  carrier : SSet.{u}
  /-- The map to the nerve of pointed finite sets. -/
  proj : carrier ⟶ NFin.{u}
  /-- The marked edges. -/
  marked : Set (carrier _⦋1⦌)
  /-- Degenerate edges are marked. -/
  degenerate_mem (x : carrier _⦋0⦌) : carrier.σ 0 x ∈ marked
  /-- Marked edges lie over inert maps. -/
  isInertEdge (e : carrier _⦋1⦌) (he : e ∈ marked) : NFin.IsInertEdge (proj.app _ e)

namespace InfinityPreoperad

/-- A **morphism of ∞-preoperads** from `X` to `Y`: a map of the simplicial sets over the nerve of
pointed finite sets that sends marked edges to marked edges.

See more: lurie-ha p.189
See more: standard textbooks -/
@[ext]
structure Hom (X Y : InfinityPreoperad.{u}) where
  /-- The map of simplicial sets. -/
  map : X.carrier ⟶ Y.carrier
  /-- It lies over the nerve of pointed finite sets. -/
  map_proj : map ≫ Y.proj = X.proj
  /-- It sends marked edges to marked edges. -/
  map_mem (e : X.carrier _⦋1⦌) (he : e ∈ X.marked) : map.app _ e ∈ Y.marked

/-- The category of ∞-preoperads. -/
instance : Category InfinityPreoperad.{u} where
  Hom := Hom
  id X := ⟨𝟙 _, Category.id_comp _, fun _ he => he⟩
  comp f g := ⟨f.map ≫ g.map, by rw [Category.assoc, g.map_proj, f.map_proj],
    fun e he => g.map_mem _ (f.map_mem e he)⟩

/-- The **∞-preoperad of an ∞-operad** `p : O ⟶ N(Fin_*)`: the simplicial set `O` over the nerve of
pointed finite sets, with the inert edges of the ∞-operad marked.

See more: lurie-ha p.188
See more: lurie-ha p.189 -/
abbrev ofOperad {O : SSet.{u}} {p : O ⟶ NFin.{u}} (hp : IsInfinityOperad p) :
    InfinityPreoperad.{u} where
  carrier := O
  proj := p
  marked := {e | IsInertEdgeOver p e}
  degenerate_mem x := by
    have := hp.1
    have h : ComposableArrows.hom (NFin.{u}.σ 0 (p.app _ x)) = 𝟙 _ := (p.app _ x).map_id _
    refine ⟨?_, isCoCartesianEdge_σ_zero (innerFibration_of_quasicategory_nerve p) x⟩
    rw [σ_naturality_apply, NFin.IsInertEdge, h]
    exact fun j => ⟨j, rfl, fun i hi => Option.some.inj hi⟩
  isInertEdge _ he := he.1

end InfinityPreoperad

end Published2
