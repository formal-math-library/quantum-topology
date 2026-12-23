/-
Tubular neighbourhoods and exteriors of surfaces in 4-manifolds.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Sets.Opens

/-!
# Exteriors of surfaces in 4-manifolds

A compact surface in a 4-manifold has a tubular neighbourhood, a linear bundle of discs over the
surface.  What remains of the manifold when the open discs are removed is an exterior of the
surface.  The same is said of a knot in a 3-manifold, and of any submanifold of codimension two.

## Main definitions

* `Published3.IsTubularAtlas V e`: the maps `e k` are the charts of a tubular neighbourhood of `K`,
  as a bundle of Euclidean planes.
* `Published3.IsSurfaceExterior K W`: the set `W` is an exterior of the surface `K`.
-/

open Topology

namespace Published3

variable {X : Type*} [TopologicalSpace X]

/-- The maps `e k : ℂ × V k → X`, one for each point `k` of the subset `K` of the space `X`, are the
charts of an open **tubular neighbourhood** of `K`, of codimension two.  The neighbourhood is the
union of their images.  It is a bundle of planes over `K` with the projection `e k (z, v) ↦ v`,
which fixes the points of `K`, the centres of the planes.  The bundle is linear: over a point of `K`
two charts differ by a linear isometry of the plane.  Its closed tubular neighbourhood is the disc
bundle `|z| ≤ 1`.

See more: fnop-foundations-four-manifolds p.36
Convention: the disc bundle of the source is extended to a bundle of planes, so that it comes with a collar; there is one chart about each point of `K`; `X` may be any space. -/
structure IsTubularAtlas {K : Set X} (V : K → TopologicalSpace.Opens K)
    (e : ∀ k, ℂ × V k → X) : Prop where
  /-- The point `k` lies in the domain of its chart. -/
  mem (k : K) : k ∈ V k
  /-- The charts are homeomorphisms onto open subsets of `X`. -/
  isOpenEmbedding (k : K) : IsOpenEmbedding (e k)
  /-- The centre of the plane over a point of `K` is this point. -/
  apply_zero (k : K) (v : V k) : e k (0, v) = v.1.1
  /-- The planes over different points are disjoint. -/
  eq_of_eq (k l : K) (p : ℂ × V k) (q : ℂ × V l) : e k p = e l q → p.2.1 = q.2.1
  /-- Over each point two charts differ by a linear isometry. -/
  exists_isometry (k l : K) (v : V k) (w : V l) :
    v.1 = w.1 → ∃ A : ℂ ≃ₗᵢ[ℝ] ℂ, ∀ z, e k (z, v) = e l (A z, w)

/-- The subset `W` of the space `X` is an **exterior of the surface** `K`: it is the complement of
the open disc bundle `|z| < 1` of a tubular neighbourhood of `K`.

See more: fnop-foundations-four-manifolds p.36
Convention: stated for compact subsets of codimension two of any space, the source's case being surfaces in 4-manifolds; the exterior depends on the neighbourhood, so this is a relation. -/
def IsSurfaceExterior (K W : Set X) : Prop :=
  IsCompact K ∧ ∃ (V : K → TopologicalSpace.Opens K) (e : ∀ k, ℂ × V k → X), IsTubularAtlas V e ∧
    W = (⋃ k, e k '' {q | ‖q.1‖ < 1})ᶜ

end Published3
