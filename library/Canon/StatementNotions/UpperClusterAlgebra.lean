/-
Upper cluster algebras.
-/
import Canon.Cluster.SemifieldSeed

/-!
# Upper cluster algebras

By the Laurent phenomenon a cluster algebra lies in the ring of Laurent polynomials of each of its
clusters. The elements of the ambient field that are Laurent polynomials in every cluster form a
larger algebra, the upper cluster algebra. It is defined over any ground ring.

## Main definition

* `StatementNotions.upperClusterAlgebra c hx hK y hB`: the upper cluster algebra of the seed
  `(x, y, B)`.
-/

noncomputable section

namespace StatementNotions

open Cluster ClusterAlgebra

variable {P : Type*} [CoefficientSemifield P] {ι : Type*} [Fintype ι] [DecidableEq ι]
  {R K : Type*} [CommRing R] [Field K] [Algebra R K]

/-- The seed `(x', y', B')` that the mutation in direction `k` makes of the seed `(x, y, B)` in the
field `K`, where `c` gives the values of the coefficients in the ground ring `R`. The formulas are
those of `Cluster.SemifieldSeed.mutate`. -/
def upperClusterAlgebra.mutate (c : P →* R) (S : (ι → K) × (ι → P) × Matrix ι ι ℤ) (k : ι) :
    (ι → K) × (ι → P) × Matrix ι ι ℤ :=
  let (x, y, B) := S
  (Function.update x k
      ((algebraMap R K (c (y k)) * ∏ i, x i ^ (B i k).toNat + ∏ i, x i ^ (-B i k).toNat) /
        (algebraMap R K (c (y k + 1)) * x k)),
    fun j => if j = k then (y k)⁻¹ else y j * y k ^ max (B k j) 0 * (y k + 1) ^ (-B k j),
    matrixMutation id B k)

/-- The **upper cluster algebra** over the ground ring `R` of the cluster algebra with the initial
seed `(x, y, B)`: the intersection, over all seeds `(x', y', B')` that finitely many mutations make
of `(x, y, B)`, of the rings `R[x'₁^±1, …, x'ₙ^±1]` of Laurent polynomials in their clusters.

A seed consists of a free generating set `x` of the field `K` over the field of fractions of `R`, of
coefficients `y` and of a skew-symmetrizable integer matrix `B`.

See more: moon-wong-consequences-compatibility-skein p.11
See more: Berenstein, Fomin and Zelevinsky, Cluster algebras III: Upper bounds and double Bruhat cells (2005), Section 1
Convention: a seed may have a skew-symmetrizable `B`, and coefficients `y` in a semifield `P` with values `c` in `R`; Moon and Wong have `B` skew-symmetric and no `y`, so `c = 1`; where an exchange relation makes a variable zero, as for an isolated label in characteristic two, its inverse counts as zero. -/
def upperClusterAlgebra (c : P →* R) {x : ι → K} (_hx : AlgebraicIndependent R x)
    (_hK : Subfield.closure (Set.range (algebraMap R K) ∪ Set.range x) = ⊤) (y : ι → P)
    {B : Matrix ι ι ℤ} (_hB : B.IsSkewSymmetrizable) : Subalgebra R K :=
  ⨅ ks : List ι,
    let x' := (ks.foldl (upperClusterAlgebra.mutate c) (x, y, B)).1
    Algebra.adjoin R (Set.range x' ∪ Set.range fun i => (x' i)⁻¹)

end StatementNotions
