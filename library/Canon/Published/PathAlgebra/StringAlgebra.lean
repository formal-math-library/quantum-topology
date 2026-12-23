import Canon.PrincipalGraph.Pointed
import Mathlib.Algebra.Star.Pi
import Mathlib.Algebra.Star.StarAlgHom
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.LinearAlgebra.Matrix.ConjTranspose

/-!
# String algebras of pointed graphs

Let `G` be a locally finite graph with a base vertex, in which several edges may join two
vertices. The string algebra of level `n` has a basis of pairs `(ξ, η)`: here `ξ` and `η` are
edge paths of `n` steps from the base vertex to a common end. A tower of finite-dimensional
algebras whose Bratteli diagram is read off from `G` is isomorphic to the tower of these
algebras, its path model.

## Main definitions

* `Published.PathAlgebra.EdgePath G n v`: the edge paths of `n` steps from the base vertex to `v`.
* `Published.PathAlgebra.StringAlgebra G n`: the string algebra of level `n`.
* `Published.PathAlgebra.StringAlgebra.string ξ η`: the basis element `(ξ, η)`.
* `Published.PathAlgebra.StringAlgebra.incl G n`: the map from level `n` to level `n + 1`.
-/

universe u

namespace Published.PathAlgebra

variable {V : Type u}

/-- The edge paths of `n` steps on the graph `G` that start at the base vertex and end at the
vertex `v`. With no step there is one path, from the base vertex to itself. A path of `n + 1`
steps to `w` is given by its last edge, one of the edges that join some vertex `v` to `w`, and
by a path of `n` steps to `v`.

See more: asaeda-haagerup-exotic-subfactors p.14 -/
def EdgePath (G : PointedGraph V) : ℕ → V → Type u
  | 0, v => {_x : PUnit.{u + 1} // v = G.base}
  | n + 1, w => Σ e : (Σ v : V, Fin (G.adj v w)), EdgePath G n e.1

instance EdgePath.instDecidableEq [DecidableEq V] (G : PointedGraph V) :
    ∀ (n : ℕ) (v : V), DecidableEq (EdgePath G n v)
  | 0, v => inferInstanceAs (DecidableEq {_x : PUnit.{u + 1} // v = G.base})
  | n + 1, w =>
    have : ∀ e : (Σ v : V, Fin (G.adj v w)), DecidableEq (EdgePath G n e.1) :=
      fun e => EdgePath.instDecidableEq G n e.1
    inferInstanceAs (DecidableEq (Σ e : (Σ v : V, Fin (G.adj v w)), EdgePath G n e.1))

instance EdgePath.instFintype [DecidableEq V] (G : PointedGraph V)
    [∀ w : V, Fintype (Σ v : V, Fin (G.adj v w))] : ∀ (n : ℕ) (v : V), Fintype (EdgePath G n v)
  | 0, v => inferInstanceAs (Fintype {_x : PUnit.{u + 1} // v = G.base})
  | n + 1, w =>
    have : ∀ e : (Σ v : V, Fin (G.adj v w)), Fintype (EdgePath G n e.1) :=
      fun e => EdgePath.instFintype G n e.1
    inferInstanceAs (Fintype (Σ e : (Σ v : V, Fin (G.adj v w)), EdgePath G n e.1))

/-- The string algebra of level `n` of the pointed graph `G`, the path model of level `n`. Its
elements are the complex combinations of the pairs `(ξ, η)` of edge paths of `n` steps from the
base vertex to a common end. A combination is recorded by its coefficients: for each vertex `v`
it has a matrix, whose rows and columns are the paths that end at `v`. So `(ξ, η)` is a matrix
unit, the product is `(ξ, η) (ξ', η') = δ (ξ, η')`, where `δ` is one if `η = ξ'` and zero
otherwise, and the adjoint of `(ξ, η)` is `(η, ξ)`. It is a star algebra when every vertex of
`G` meets finitely many edges.

See more: asaeda-haagerup-exotic-subfactors p.14 ; asaeda-haagerup-exotic-subfactors p.15 -/
abbrev StringAlgebra (G : PointedGraph V) (n : ℕ) : Type u :=
  ∀ v : V, Matrix (EdgePath G n v) (EdgePath G n v) ℂ

namespace StringAlgebra

variable (G : PointedGraph V) [DecidableEq V]

variable {G} in
/-- The basis element `(ξ, η)` of the string algebra, for two paths with a common end `v`. -/
def string {n : ℕ} {v : V} (ξ η : EdgePath G n v) : StringAlgebra G n :=
  Pi.single v (Matrix.single ξ η 1)

/-- The embedding of the string algebra of level `n` in that of level `n + 1`. It sends `(ξ, η)`
to the sum of the pairs `(ξ e, η e)` over the edges `e` at the common end of `ξ` and `η`, where
`ξ e` is the path `ξ` followed by `e`. In terms of matrices, the image of `x` has at the vertex
`w` a block diagonal matrix with one block `x v` for each edge from a vertex `v` to `w`.

See more: asaeda-haagerup-exotic-subfactors p.15 ; jones-penneys-embedding-theorem-finite p.14
Convention: the map is defined for every locally finite graph; it is injective when every vertex meets an edge, as in a connected graph with more than one vertex. -/
def incl [∀ w : V, Fintype (Σ v : V, Fin (G.adj v w))] (n : ℕ) :
    StringAlgebra G n →⋆ₐ[ℂ] StringAlgebra G (n + 1) where
  toFun x w := Matrix.blockDiagonal' fun e : (Σ v : V, Fin (G.adj v w)) => x e.1
  map_one' := funext fun _ => Matrix.blockDiagonal'_one
  map_mul' _ _ := funext fun _ => Matrix.blockDiagonal'_mul _ _
  map_zero' := funext fun _ => Matrix.blockDiagonal'_zero
  map_add' _ _ := funext fun _ => Matrix.blockDiagonal'_add _ _
  commutes' c := funext fun _ => by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
    exact (Matrix.blockDiagonal'_smul c _).trans (congrArg (c • ·) Matrix.blockDiagonal'_one)
  map_star' _ := funext fun _ => (Matrix.blockDiagonal'_conjTranspose _).symm

end StringAlgebra

end Published.PathAlgebra
