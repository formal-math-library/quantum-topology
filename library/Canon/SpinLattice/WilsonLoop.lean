import Canon.SpinLattice.KitaevHamiltonian
import Mathlib.Combinatorics.SimpleGraph.Coloring.EdgeLabeling
import Mathlib.Combinatorics.SimpleGraph.Walk.Basic

/-!
# Path operators and Wilson loops of a spin lattice

A lattice of spins 1/2 whose links carry the direction labels `x`, `y`, `z` is a simple graph `G`
on the sites with an edge labelling with values in `Fin 3`. For linked sites `j`, `k` the operator
`K_jk` is the product `σ_j^α σ_k^α` of the Pauli operators of the two spins in the direction `α`
of the link; the path operator of a sequence of sites, each linked to the one before, is the
product of the operators `K` of its steps, and the Wilson loop of a closed path is its path
operator.

## Main definitions

* `SpinLattice.wilsonLoop.bond σ C h`: the expression `σ_j^α σ_k^α` of the link `h` between `j`
  and `k` in a family `σ`.
* `SpinLattice.wilsonLoop.pathOperator σ C p`: the product of these expressions along the walk
  `p`.
* `SpinLattice.wilsonLoop C p`: the Wilson loop of the closed walk `p`, an operator on the state
  space of the spins.
-/

namespace SpinLattice

namespace wilsonLoop

variable {V : Type*} {G : SimpleGraph V} {A : Type*} [Monoid A]

/-- The expression `K_jk = σ_j^α σ_k^α` of two linked sites `j` and `k` in a family `σ_j^α` of
elements of a monoid, where `α` is the direction label of the link between them. -/
def bond (σ : Fin 3 → V → A) (C : G.EdgeLabeling (Fin 3)) {j k : V} (h : G.Adj j k) : A :=
  σ (C.get j k h) j * σ (C.get j k h) k

/-- The expression `W(j_0, …, j_n) = K_{j_n j_{n-1}} ⋯ K_{j_1 j_0}` of a sequence of sites
`j_0, …, j_n` in which each site is linked to the one before, in a family `σ_j^α` of elements of
a monoid: the product of the expressions `K` of the steps of the path, the first step on the
right. -/
def pathOperator (σ : Fin 3 → V → A) (C : G.EdgeLabeling (Fin 3)) : {j k : V} → G.Walk j k → A
  | _, _, .nil => 1
  | _, _, .cons h p => pathOperator σ C p * bond σ C h.symm

end wilsonLoop

/-- The Wilson loop of a closed path `j_0, j_1, …, j_n = j_0` in a lattice of spins 1/2 whose
links carry direction labels `x`, `y`, `z`: the path operator of the path, that is the product
`K_{j_n j_{n-1}} ⋯ K_{j_1 j_0}` of the operators `K_jk = σ_j^α σ_k^α` of its steps, where `α` is
the label of the link between `j` and `k` and `σ_j^α` is the Pauli matrix `σ^α` acting on the
spin at the site `j`, the identity on the other spins. It is an operator on the tensor product
of the planes `ℂ²` of the spins.

See more: kitaev-anyons p.14
Convention: the lattice is a finite simple graph with an edge labelling in `Fin 3` (`x`, `y`, `z` = `0`, `1`, `2`): for an infinite lattice, a finite part containing the path; a closed path is a closed walk. The Majorana form `∏ (-i û)` is not part of the definition: it is proved in the tests. -/
noncomputable def wilsonLoop {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (C : G.EdgeLabeling (Fin 3)) {j : V} (p : G.Walk j j) :
    EuclideanSpace ℂ (V → ZMod 2) →L[ℂ] EuclideanSpace ℂ (V → ZMod 2) :=
  wilsonLoop.pathOperator kitaevHamiltonian.pauli C p

end SpinLattice
