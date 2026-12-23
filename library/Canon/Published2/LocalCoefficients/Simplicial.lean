import Canon.Lemmas.Links2.TriangulatedSpace.Simplex
import Canon.Published2.LocalCoefficients.Chains
import Canon.Published2.LocalCoefficients.SimplicialChain

/-!
# The boundary of simplicial chains with local coefficients

Let `T` be a triangulation of a space `X` with ordered vertices, and `L` a system of local
coefficients on `X`.  A simplicial chain with coefficients in `L` is a formal sum of simplices of
`T`, each with a coefficient in the fibre of `L` over its first vertex.  In the boundary of a
simplex the coefficient of each face is transported, along an edge of the simplex, to the first
vertex of the face.

## Main definitions

* `Published2.LocalCoefficients.simplicialBoundary L T n`: the boundary of `(n + 1)`-chains.
* `Published2.LocalCoefficients.simplicialCycles L T n`: the module of the simplicial `n`-cycles.
* `Published2.LocalCoefficients.ofSimplicial L T n`: the map from the simplicial to the singular
  chains.

## See more

* N. E. Steenrod, *Homology with local coefficients*, Ann. of Math. 44 (1943).
-/

universe u v w

open CategoryTheory

noncomputable section

namespace Published2.LocalCoefficients

variable {R : Type v} [CommRing R] {X : Type u} [TopologicalSpace X] (L : LocalSystem.{u, v, w} R X)
  (T : TriangulationB X)

/-- The **simplicial boundary with local coefficients**: it sends a simplex `s` with coefficient `a`
to the alternating sum of its faces, each with the transport of `a` along the edge from the first
vertex of `s` to the first vertex of the face.  This edge is a point for all faces but the one
opposite to the first vertex of `s`.

See more: standard textbooks -/
def simplicialBoundary (n : ℕ) : SimplicialChain L T (n + 1) →ₗ[R] SimplicialChain L T n :=
  DFinsupp.lsum R fun s => ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • DFinsupp.lsingle (s.face i) ∘ₗ
    (L.map (FundamentalGroupoid.fromPath (.mk (T.edgePath (TriangulatedSpace.pair_mem_faces s.2.1
      (Finset.orderEmbOfFin_mem _ _ _) (TriangulatedSpace.face_vertex_mem s i 0)))))).hom

/-- The module of **simplicial cycles** with local coefficients: the simplicial chains whose
boundary is zero.  Every `0`-chain is a cycle.

See more: standard textbooks -/
def simplicialCycles : (n : ℕ) → Submodule R (SimplicialChain L T n)
  | 0 => ⊤
  | n + 1 => LinearMap.ker (simplicialBoundary L T n)

open scoped Classical in
/-- The map from the **simplicial to the singular chains** with local coefficients of a triangulated
space: a simplex of the triangulation is regarded as a singular simplex, through the order of its
vertices, and keeps its coefficient.

See more: standard textbooks -/
def ofSimplicial (n : ℕ) : SimplicialChain L T n →ₗ[R] Chain L n :=
  DFinsupp.lsum R fun s => DFinsupp.lsingle s.toSingular ∘ₗ
    (L.map (eqToHom (congrArg FundamentalGroupoid.mk
      (TriangulatedSpace.toSingular_vertex s 0).symm))).hom

end Published2.LocalCoefficients
