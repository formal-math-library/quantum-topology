/-
Exchange matrices and exchange types of triangulated marked surfaces.
-/
import Canon.Cluster.ExchangeMatrix
import Canon.Surface.IdealTriangulation.ExchangeMatrix

/-!
# Exchange matrices of marked surfaces

A triangulation of a marked surface, all of whose marked points lie on the boundary, gives a seed
of the cluster algebra of the surface.  The principal part of its exchange matrix is a square
matrix, indexed by the edges that are not on the boundary.  For surfaces none of whose components
has just one marked point, Muller proved that the cluster algebra is the upper cluster algebra.
This only depends on the exchange type of the matrix.

## Main definitions

* `Published2.Cluster.IsMarkedSurfaceMatrix A`: the matrix `A` is the principal part of the exchange
  matrix of such a surface.
* `Published2.Cluster.HasMarkedSurfaceType A`: the exchange type of `A` comes from such a surface.
-/

open Cluster

namespace Published2.Cluster

variable {n : Type*}

/-- The square matrix `A` is an **exchange matrix of a marked surface** whose components all have
two or more marked points: up to the names of the indices it is the principal part of the exchange
matrix of an ideal triangulation `T` of such a surface.

See more: muller-skein-cluster-marked-surfaces p.44
See more: muller-skein-cluster-marked-surfaces p.30
Convention: all marked points lie on the boundary; they are the ideal vertices of `T`, and the surface is taken without them. -/
def IsMarkedSurfaceMatrix (A : Matrix n n ℤ) : Prop :=
  ∃ (S : Type) (_ : TopologicalSpace S) (F E : Type) (_ : Fintype F) (_ : DecidableEq E)
    (T : Surface.IdealTriangulation S F E) (e : n ≃ {e : E // ¬ T.IsBoundaryEdge e}),
    (∀ p : T.Vertex, T.IsBoundaryVertex p) ∧
      (∀ x : S, (T.vertexSet (connectedComponent x)).Nontrivial) ∧
      Matrix.reindex e e A = principalPart T.exchangeMatrix

/-- The **exchange type** of the square matrix `A` **comes from a marked surface** whose components
all have two or more marked points: relabelling and mutations lead from `A` to an exchange matrix of
such a surface.

See more: muller-skein-cluster-marked-surfaces p.44 -/
def HasMarkedSurfaceType [DecidableEq n] (A : Matrix n n ℤ) : Prop :=
  ∃ B : Matrix n n ℤ, SameExchangeType A B ∧ IsMarkedSurfaceMatrix B

end Published2.Cluster
