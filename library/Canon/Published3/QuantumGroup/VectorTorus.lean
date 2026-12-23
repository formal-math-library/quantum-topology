/-
The weights of the vector representation of a classical Lie algebra, and the action of the torus of
the quantum group on it.
-/
import Canon.Hopf.FRT.Classical.VectorRep

/-!
# The torus on the vector representation

The classical Lie algebras of a series act on the column vectors, and the diagonal matrices among
them form a Cartan subalgebra.  Its coordinates `ε 0, …, ε (n - 1)` are the first entries, up to the
order of the basis, and the standard basis vectors are weight vectors: in the orthogonal and
symplectic series opposite basis vectors have opposite weights.  The elements `K γ` of the quantum
group act on the vector representation by diagonal matrices, through the pairing of `γ` with these
weights.

## Main definitions

* `Published3.vectorWeight S n a`: the weight of the `a`-th basis vector.
* `Published3.vectorTorus S n p γ`: the diagonal matrix by which `K γ` acts.
-/

namespace Published3

open Matrix

/-- The **weights of the vector representation** of the classical Lie algebra of the series `S`: the
coordinates, in the basis `ε 0, …, ε (n - 1)` of the dual of the Cartan subalgebra of diagonal
matrices, of the weight of the `a`-th standard basis vector.  In the orthogonal and symplectic
series, with `N` basis vectors, it is `-ε a` for `a < n` and `ε (N - 1 - a)` for `N - n ≤ a`, and
`0` for the middle vector of `so (2 n + 1)`.  In type `A` it is `ε (n - 1 - a)`.

Convention: the basis vectors are numbered from zero and the last one has the highest weight `ε 0`, where the source takes the basis in which `ε i` and `-ε i` are the places `i` and `n + i`; `sl n` is given by the `n` coordinates of `gl n`.

See more: kirillov-jr-lie-groups-lie-algebras p.125
See more: kirillov-jr-lie-groups-lie-algebras p.127
See more: kirillov-jr-lie-groups-lie-algebras p.128 -/
def vectorWeight (S : ClassicalSeries) (n : ℕ) (a : Fin (S.dim n)) : Fin n → ℤ :=
  S.vectorWeight n a

/-- The **torus action on the vector representation** of the quantum group of the series `S`: the
diagonal matrix of `K γ`, whose entry at the `a`-th basis vector is `p` to the power `(γ, μ)` for
the weight `μ` of that vector.  Here `γ` is given by its coordinates in the basis `ε l`, in which
the pairing is the dot product.

Convention: `p` is the parameter `q` of the quantum group for which `K i` acts on a vector of weight `μ` by `q` to the power `(α i, μ)`, with the form for which the `ε l` are orthonormal; in type `B` it is the square of the short-root parameter.

Original citation: Klimyk, Schmüdgen, Quantum Groups and Their Representations.
See more: standard notion (Martin and Tsymbaliuk, Two-parameter quantum groups and R-matrices: classical types,
arXiv:2407.01450, Section 3.1: the vector representations) -/
def vectorTorus {k : Type*} [Field k] (S : ClassicalSeries) (n : ℕ) (p : kˣ) (γ : Fin n → ℤ) :
    Matrix (Fin (S.dim n)) (Fin (S.dim n)) k :=
  diagonal fun a => ((p ^ (γ ⬝ᵥ vectorWeight S n a) : kˣ) : k)

end Published3
