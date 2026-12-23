import Canon.LambdaLattice.Basic

/-!
# The union of a row of a λ-lattice

The algebras `A i j` of a λ-lattice increase with `j`. Their union is a `*`-algebra for each `i`.
For the standard invariant of a subfactor `N ⊆ M` the first two of these algebras are the unions of
the higher relative commutants of `N` and of `M`, whose closures form the core of the subfactor.

## Main definition

* `Published3.TracialLattice.rowUnion L i`: the union of the algebras `A i j` over all `j`.
-/

namespace Published3.TracialLattice

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]

/-- **The union of the `i`-th row** `A i i ⊆ A i (i + 1) ⊆ A i (i + 2) ⊆ …` of the algebras of a
λ-lattice, as a `*`-subalgebra of the union `𝔄` of all the algebras. It is the `*`-subalgebra that
the row generates.

See more: standard textbooks -/
def rowUnion (L : LambdaLattice 𝔄) (i : ℕ) : StarSubalgebra ℂ 𝔄 :=
  ⨆ j, L.alg i j

end Published3.TracialLattice
