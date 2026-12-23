import Mathlib.Algebra.Order.Group.Int
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.Data.Matrix.Mul

/-!
# Coefficient matrices of the Poisson brackets of a cluster algebra

Gekhtman, Shapiro and Vainshtein find the Poisson brackets for which every extended cluster of a
cluster algebra of geometric type is log-canonical.  In an extended cluster `x` such a bracket is
given by its coefficient matrix `Ω`, where `{x i, x j} = Ω i j x i x j`.

## Main definitions

* `Published3.Cluster.IsPoissonCompatible`: the condition on `Ω` and on the exchange matrix under
  which the neighbouring extended clusters are log-canonical too.
* `Published3.Cluster.mutatedCoefficients`: the coefficient matrix in a neighbouring extended
  cluster.
-/

namespace Published3.Cluster

open Matrix

variable {R m n : Type*} [CommRing R] [Fintype m] [DecidableEq m]

/-- The skew-symmetric matrix `Ω` of coefficients is **compatible with the exchange matrix** `B`
in the sense of Gekhtman, Shapiro and Vainshtein: `Bᵀ Ω = (Δ 0)` for a diagonal matrix `Δ`.  The
columns of `B` are labelled by `n`, its rows by `m`, and `f` says which row each column label names;
so `Δ` stands in the columns of `Bᵀ Ω` that `f` names, and the other columns are zero.

See more: gsv-cluster-algebras-poisson p.6
Convention: the columns of `B` belong to the cluster variables, as in Berenstein and Zelevinsky, so `B` is the transpose of the source's matrix `Z`; the coefficients lie in any commutative ring, and entries of `Δ` may be zero. -/
def IsPoissonCompatible (f : n → m) (B : Matrix m n ℤ) (Ω : Matrix m m R) : Prop :=
  Ωᵀ = -Ω ∧ ∃ d : n → R,
    (B.map (Int.cast : ℤ → R))ᵀ * Ω = of fun k i => if i = f k then d k else 0

/-- **The coefficient matrix after a mutation.** Let `Ω` be the coefficient matrix of a Poisson
bracket in an extended cluster `x` with the exchange matrix `B`, and let the two be compatible. In
the neighbouring extended cluster in the direction `k`, where the variable `x (f k)` is exchanged
for a new one, the coefficient of the new variable and the variable `x j` is
`(∑ B i k > 0, B i k * Ω i j) - Ω (f k) j`, and that of any two old variables is kept.

See more: gsv-cluster-algebras-poisson p.6
Convention: `f` sends each column label of `B` to the row that it names; the first monomial of the exchange relation is used, and the second one gives the same matrix when `Ω` and `B` are compatible. -/
def mutatedCoefficients (f : n → m) (B : Matrix m n ℤ) (Ω : Matrix m m R) (k : n) : Matrix m m R :=
  let new (j : m) : R := (∑ i with 0 < B i k, (B i k : R) * Ω i j) - Ω (f k) j
  of fun i j =>
    if i = f k then (if j = f k then 0 else new j) else if j = f k then -new i else Ω i j

end Published3.Cluster
