/-
The boundary matrices of the simplicial chains with local coefficients.
-/
import Canon.Published2.LocalCoefficients.Simplicial
import Mathlib.LinearAlgebra.Basis.Defs

/-!
# Boundary matrices with local coefficients

Let `T` be a triangulation of a space `X` with ordered vertices, and `L` a system of local
coefficients on `X` whose fibres are free modules.  Bases of the fibres over the vertices make the
simplicial chains with coefficients in `L` a complex of based free modules, with a basis vector for
every simplex and every vector of the basis of the fibre over its first vertex.  The matrices of
its boundary maps are the ones from which torsions are computed.

* `Published2.LocalCoefficients.boundaryMatrix L T b n`: the matrix of the boundary of
  `(n + 1)`-chains.
-/

universe u v w t

open CategoryTheory

noncomputable section

namespace Published2.LocalCoefficients

variable {R : Type v} [CommRing R] {X : Type u} [TopologicalSpace X] (L : LocalSystem.{u, v, w} R X)
  (T : TriangulationB X) {ι : Type t}

/-- The **boundary matrix** of the simplicial chains with coefficients in a local system `L` of free
modules, for bases `b v` of the fibres over the vertices `v`.

Its rows are indexed by the pairs `(p, i)` of an `n`-simplex `p` and an index `i`, its columns by
the pairs `(q, j)` of an `(n + 1)`-simplex `q` and an index `j`.  The entry is the `i`-th coordinate
of the coefficient of `p` in the boundary of the simplex `q` with the `j`-th basis vector as
coefficient.

Convention: the bases are those of a local system in place of lifts to the universal covering with a representation; columns are sources, so that the matrix acts on column vectors.

See more: friedl-vidussi-survey-twisted-alexander p.3
See more: friedl-vidussi-survey-twisted-alexander p.4 -/
def boundaryMatrix (b : ∀ v : Fin T.numVertices, Module.Basis ι R (L.obj ⟨T.vertex v⟩)) (n : ℕ) :
    Matrix (T.Simplex n × ι) (T.Simplex (n + 1) × ι) R := fun p q =>
  (b (p.1.vertex 0)).repr
    (simplicialBoundary L T n (DFinsupp.single q.1 (b (q.1.vertex 0) q.2)) p.1) p.2

end Published2.LocalCoefficients
