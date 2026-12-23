/-
Cusped hyperbolic 3-manifolds as the interiors of compact manifolds bounded by tori.
-/
import Canon.Hyperbolic.Manifold
import Canon.Manifold3.BoundaryTori

/-!
# Cusped hyperbolic 3-manifolds

A complete orientable hyperbolic 3-manifold of finite volume is the interior of a compact
3-manifold whose boundary is a union of tori, one for each cusp. The definition is about this
compact manifold, with parametrisations of its boundary tori.

## Main definitions

* `Published2.Cusp.HasTorusCusps t`: the interior is hyperbolic, with cusps at the tori `t i`.
-/

open Hyperbolic
open scoped Manifold

namespace Published2.Cusp

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M] {k : ℕ}

/-- The 3-manifold with boundary `M` **has torus cusps** at the maps `t i` of the torus `S¹ × S¹`:
it is compact, the maps `t i` are embeddings onto disjoint tori that make up its boundary, and its
interior carries a complete hyperbolic structure of finite volume. The interior is then a hyperbolic
3-manifold with `k` cusps, one at each of the tori.

See more: purcell-hyperbolic-knot-theory p.106 ; thurston-gt3m-notes p.114
Convention: the case `k = 0`, in which `M` is a closed hyperbolic manifold, is allowed; `M` need not be orientable. -/
structure HasTorusCusps (t : Fin k → Circle × Circle → M) : Prop where
  t2Space : T2Space M
  compactSpace : CompactSpace M
  exists_boundaryTori : ∃ T : Manifold3.BoundaryTori M k, T.torus = t
  exists_completeStructure : ∃ S : CompleteStructure ((𝓡∂ 3).interior M), S.volume < ⊤

end Published2.Cusp
