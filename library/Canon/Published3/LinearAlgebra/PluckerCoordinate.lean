/-
Plücker coordinates of subspaces of a coordinate space.
-/
import Canon.AlgebraicGeometry.Grassmannian.PairVariety

/-!
# Plücker coordinates

A subspace of `K^ι` with the basis `w₁, …, w_k` is the row space of a matrix with `k` rows.  The
minors with `k` columns of this matrix are its Plücker coordinates.  Another basis multiplies all of
them by the same factor.

## Main definitions

* `Published3.pluckerCoordinate w i`: the Plücker coordinate with the columns `i₁, …, i_k`.
-/

namespace Published3

variable {K : Type*} [Field K] {ι : Type*} {k : ℕ}

/-- The **Plücker coordinate** `p_{i₁ … i_k}` of the subspace of `K^ι` spanned by `w₁, …, w_k`: the
determinant of the matrix of the coordinates `i₁, …, i_k` of these vectors.

See more: standard textbooks
Convention: the columns `i₁, …, i_k` may come in any order and may repeat; a permutation of them multiplies the coordinate by its sign. -/
def pluckerCoordinate (w : Fin k → ι → K) (i : Fin k → ι) : K :=
  Module.Grassmannian.pluckerCoord (fun a => LinearMap.proj (i a)) w

end Published3
