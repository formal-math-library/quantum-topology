/-
Collar neighbourhoods of the boundary of a manifold that restrict to a submanifold.
-/
import Canon.Manifold.CollarNeighbourhood
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary

/-!
# Collars in which a surface is vertical

Let `S` be a properly embedded submanifold of a manifold `M` with boundary, for example a surface
in a 3-manifold.  A collar neighbourhood of `∂M` in `M` need not meet `S` in a collar
neighbourhood of `∂S`, but some collar does.  In such a collar `S` is vertical: it is the product
of the collar coordinate and of its trace `∂S = S ∩ ∂M` on the boundary.

## Main definition

* `Published2.Collars.IsCollarOfPair I J S ε N φ`: the pair `(N, φ)` is a collar neighbourhood of
  width `ε` of the boundary of `M` and restricts to a collar neighbourhood of `S ∩ ∂M` in `S`.
-/

open scoped Manifold ContDiff

namespace Published2.Collars

variable {E H E' H' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']

/-- The pair `(N, φ)` is a **collar neighbourhood of the boundary of the pair** `(M, S)`, of width
`ε > 0`, where `M` is a smooth manifold with boundary and `S` is a properly embedded submanifold
of `M`, such as a surface in a 3-manifold: `φ : [0, ε] × ∂M → M` is a smooth collar neighbourhood
of the boundary of `M`, with image `N`, and it restricts to a collar neighbourhood of the boundary
`∂S = S ∩ ∂M` of `S` in `S`.  The last condition says that `N ∩ S` is the image of `[0, ε] × ∂S`:
in the collar `S` is vertical, a product over its trace on the boundary.

See more: fnop-foundations-four-manifolds p.16 ; fnop-foundations-four-manifolds p.39
Convention: collars are smooth, as in `Manifold.IsCollarNeighbourhood`, where the source takes locally flat ones; the collar of `∂S` is the restriction of that of `∂M`, as on p. 39; `S` is any subset of `M`, and `∂S` is read as `S ∩ ∂M`, its boundary when `S` is properly embedded. -/
structure IsCollarOfPair (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ E' H')
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [ChartedSpace H' (I.boundary M)] [IsManifold J ∞ (I.boundary M)] (S : Set M)
    (ε : ℝ) [Fact (0 < ε)] (N : Set M) (φ : Set.Icc (0 : ℝ) ε × I.boundary M → M) : Prop
    extends Manifold.IsCollarNeighbourhood I J (I.boundary M) ε N φ where
  /-- The part of `S` in the collar neighbourhood is the product over its trace. -/
  apply_mem_iff : ∀ (t : Set.Icc (0 : ℝ) ε) (x : I.boundary M), φ (t, x) ∈ S ↔ (x : M) ∈ S

end Published2.Collars
