/-
The lattices of a feed and of its symplectic double, with their forms and mutations.
-/
import Canon.Cluster.RationalFeed
import Mathlib.LinearAlgebra.Matrix.BilinearForm

/-!
# Cluster linear algebra

A feed `(I, ε, d)` is the same as the lattice `Λ` with basis `e i`, `i ∈ I`, the multipliers `d i`
and the skew-symmetric form with `(e i, e j) = ε i j / d j`.  The lattice of the symplectic double
is `Λ ⊕ Λ*`, where `Λ*` has the quasidual basis `f i = (d i)⁻¹ • (e i)*`.  A mutation changes the
two bases, and its monomial part is the change of basis.

The lattices are taken with coefficients in a commutative `ℚ`-algebra `R`: a vector of `R ^ I` is
the combination of the basis with these coefficients.  For `R = ℝ` the vectors are the linear
combinations of the generators of the Heisenberg algebras.

## Main definitions

* `Published2.QuantumCluster.latticeForm`: the form of the lattice of a feed.
* `Published2.QuantumCluster.doubleForm`: the form of the lattice of the symplectic double.
* `Published2.QuantumCluster.oppositeVector`: the vector of the generator `x̃ p` of the double.
* `Published2.QuantumCluster.mutatedBasis`: the mutation of a basis.
* `Published2.QuantumCluster.monomialMap`, `Published2.QuantumCluster.doubleMonomialMap`: the
  monomial part of a mutation for the feed and for the double.
-/

open Cluster

namespace Published2.QuantumCluster

variable {I : Type*} [DecidableEq I]

/-- The mutation in the direction `k` of a basis `e i`, `i ∈ I`, of a lattice, for the exchange
matrix `ε`: `e k` becomes `-e k`, and `e i` becomes `e i + [ε i k]₊ e k` for `i ≠ k`, where
`[a]₊` is the larger of `a` and `0`.

See more: fock-goncharov-cluster-ensembles p.7
See more: fock-goncharov-quantum-dilogarithm p.18 -/
def mutatedBasis {Λ : Type*} [AddCommGroup Λ] (ε : Matrix I I ℤ) (k : I) (e : I → Λ) : I → Λ :=
  fun i => if i = k then -e k else e i + max (ε i k) 0 • e k

variable [Fintype I] (R : Type*) [CommRing R]

/-- The monomial part of the mutation in the direction `k` for the exchange matrix `ε`, from the
lattice of the mutated feed to that of the feed, both with the basis `I`: each basis vector goes to
that of the mutated basis, so that `e k` goes to `-e k` and `e i` to `e i + [ε i k]₊ e k` for
`i ≠ k`.

See more: fock-goncharov-quantum-dilogarithm p.19 -/
def monomialMap (ε : Matrix I I ℤ) (k : I) : (I → R) →ₗ[R] (I → R) :=
  Fintype.linearCombination R (mutatedBasis ε k fun i => (Pi.single i 1 : I → R))

/-- The monomial part of the mutation in the direction `k` for the symplectic double: it is
`Published2.QuantumCluster.monomialMap` on the first components of the vectors, with the basis
`e i`, and on the second ones, with the basis `f i`, it takes `f k` to `-f k + ∑ [-ε k j]₊ f j` and
fixes `f i` for `i ≠ k`.

See more: fock-goncharov-quantum-dilogarithm p.19
See more: fock-goncharov-quantum-dilogarithm p.18 -/
def doubleMonomialMap (ε : Matrix I I ℤ) (k : I) : (I → R) × (I → R) →ₗ[R] (I → R) × (I → R) :=
  (monomialMap R ε k).prodMap <| Fintype.linearCombination R fun i =>
    if i = k then -Pi.single k 1 + ∑ j, max (-ε k j) 0 • Pi.single j 1 else Pi.single i 1

/-- The image `e p + ∑ ε p q f q` of the basis vector `e p` under the canonical involution of the
lattice of the symplectic double of a feed. It is the vector of the generator
`x̃ p = x p + ∑ ε p q b q` of the Heisenberg algebra.

See more: fock-goncharov-quantum-dilogarithm p.16
See more: fock-goncharov-quantum-dilogarithm p.33 -/
def oppositeVector (f : RationalFeed I) (p : I) : (I → R) × (I → R) :=
  (Pi.single p 1, fun q => (f.ε p q : R))

variable [Algebra ℚ R]

/-- The skew-symmetric form of the lattice of a feed `(I, ε, d)`, whose value at two basis vectors
is `(e i, e j) = ε i j / d j`.  The generators of the Heisenberg algebra of the feed have the
commutators `[x i, x j] = 2πiħ (e i, e j)`.

See more: fock-goncharov-quantum-dilogarithm p.16
See more: fock-goncharov-quantum-dilogarithm p.8 -/
def latticeForm (f : RationalFeed I) : LinearMap.BilinForm R (I → R) :=
  Matrix.toBilin' (Matrix.of fun i j => algebraMap ℚ R (f.ε i j / f.d j))

/-- The skew-symmetric form of the lattice of the symplectic double of a feed `(I, ε, d)`, on pairs
of a combination of the `e i` and one of the `f i`: it has the values `(e i, e j) = ε i j / d j`,
`(e i, f j) = δ i j / d i` and `(f i, f j) = 0`.

See more: fock-goncharov-quantum-dilogarithm p.17
See more: fock-goncharov-quantum-dilogarithm p.33 -/
def doubleForm (f : RationalFeed I) : LinearMap.BilinForm R ((I → R) × (I → R)) :=
  let pairing : LinearMap.BilinForm R (I → R) :=
    Matrix.toBilin' (Matrix.diagonal fun i => algebraMap ℚ R (f.d i)⁻¹)
  (latticeForm R f).comp (.fst R _ _) (.fst R _ _) + pairing.comp (.fst R _ _) (.snd R _ _) -
    pairing.comp (.snd R _ _) (.fst R _ _)

end Published2.QuantumCluster
