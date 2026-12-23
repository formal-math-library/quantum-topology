/-
Nets of local algebras indexed by the finite sets of sites of a lattice.
-/
import Mathlib.Analysis.CStarAlgebra.Classes

/-!
# Local nets on a lattice

The observables of a quantum system on a lattice come with C*-subalgebras, one for each finite set
of sites. They increase with the set, and observables of disjoint sets commute.

* `Published.QuantumLattice.IsLocalNet 𝔄`: the subalgebras `𝔄 X` have these properties.
-/

namespace Published.QuantumLattice

variable {V A : Type*} [CStarAlgebra A]

/-- The subalgebras `𝔄 X` of a C*-algebra, for the finite sets `X` of sites, form a *local net*:
they are C*-subalgebras containing the unit, they increase with `X` (isotony), and for disjoint sets
of sites they commute elementwise (locality). The closure of their union is then a quasi-local
algebra.

Original citation: Bratteli, Robinson, Operator Algebras and Quantum Statistical Mechanics 1.
See more: standard notion (Jones, DHR bimodules of quasi-local algebras and symmetric quantum cellular
automata, arXiv:2304.00068, Definition 2.2; Halvorson, Müger, Algebraic Quantum Field Theory,
arXiv:math-ph/0602036; Naaijkens, Quantum Spin Systems on Infinite Lattices, arXiv:1311.2717)
Convention: all observables are even, so the local algebras of disjoint sets commute; the union of the local algebras need not be dense in the ambient algebra. -/
structure IsLocalNet (𝔄 : Finset V → StarSubalgebra ℂ A) : Prop where
  /-- The local algebras are closed in norm. -/
  isClosed (X : Finset V) : IsClosed (𝔄 X : Set A)
  /-- Isotony: a larger set of sites has a larger algebra. -/
  monotone : Monotone 𝔄
  /-- Locality: the algebras of disjoint sets of sites commute. -/
  commute {X Y : Finset V} (h : Disjoint X Y) {a b : A} (ha : a ∈ 𝔄 X) (hb : b ∈ 𝔄 Y) :
    Commute a b

end Published.QuantumLattice
