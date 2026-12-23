/-
The isomorphism of the radicals of a feed and of a mutated feed.
-/
import Canon.Lemmas.Links2.QuantumCluster.Lattice

/-!
# The radicals of the forms of two feeds related by a mutation

The monomial part of a mutation carries the form of the mutated feed to that of the feed.  So it
restricts to an isomorphism of the radicals of the two forms, which are the kernels of the maps
`p*` of the two feeds.

## Main definitions

* `Published2.QuantumCluster.radicalEquiv`: this isomorphism.
-/

noncomputable section

open Cluster

namespace Published2.QuantumCluster

variable {I : Type*} [DecidableEq I] [Fintype I] (R : Type*) [CommRing R] [Algebra ℚ R]

/-- The isomorphism from the radical of the form of the mutated feed `μ_k f` to the radical of the
form of the feed `f`, the restriction of `Published2.QuantumCluster.monomialMap`.  Here the radical
of a skew-symmetric form is the space of the vectors orthogonal to all vectors.

See more: fock-goncharov-quantum-dilogarithm p.18
See more: fock-goncharov-quantum-dilogarithm p.19
Convention: the coefficients lie in a commutative ring over the rationals, as those of the Heisenberg algebras do; over the rationals the isomorphism restricts to one of the lattices of the integer vectors. -/
def radicalEquiv (f : RationalFeed I) (k : I) :
    LinearMap.ker (latticeForm R (RationalFeed.ClusterTransformation.mutation f k)) ≃ₗ[R]
      LinearMap.ker (latticeForm R f) :=
  (LinearEquiv.ofInvolutive _ (monomialMap_involutive f.ε k)).ofSubmodules _ _
    (map_monomialMap_radical f k)

end Published2.QuantumCluster
