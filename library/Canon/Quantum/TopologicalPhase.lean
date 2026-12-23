import Canon.Quantum.GroundSpace
import Canon.Bordism.UnitaryTQFT
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Setoid.Partition

/-!
# Topological phases of matter

A topological phase of matter is a class, under an equivalence relation, of lattice Hamiltonians
or else of their ground states, that realizes a unitary topological quantum field theory at low
energy. The equivalence relation and the meaning of realization at low energy are given with the
context.

Nothing restricts the lattices: they may lie in a space of any dimension, on manifolds of any
topology, and there may be one lattice or a whole family of them, such as the finite chains or
the triangulations of the closed surfaces. A system gives every lattice of the family a
Hamiltonian, and its ground states are the spaces of lowest energy.

## Main definitions

* `Quantum.LatticeMember`: the lattice Hamiltonians, or their ground states, on a family of
  lattices.
* `Quantum.IsTopologicalPhase`: the sets of lattice Hamiltonians, or of their ground states,
  that are topological phases of matter.
-/

namespace Quantum

open BordismB

variable {Λ : Type} {X : Λ → Type} [∀ l, Fintype (X l)] [∀ l, DecidableEq (X l)]
  {L : ∀ l, X l → Type} [∀ l x, Fintype (L l x)] {m : ℕ}

/-- A lattice Hamiltonian `H` has the spaces `G l` as its ground states: on every lattice `l`
the operator `H l` is Hermitian and `G l` is its space of lowest energy. -/
def IsGroundStates (G : ∀ l, Submodule ℂ (EuclideanSpace ℂ (∀ x, L l x))) : Prop :=
  ∃ H : ∀ l, EuclideanSpace ℂ (∀ x, L l x) →L[ℂ] EuclideanSpace ℂ (∀ x, L l x),
    (∀ l, IsSelfAdjoint (H l)) ∧ ∀ l, G l = groundSpace (H l)

/-- The members that a topological phase may have, on the lattices `l : Λ` with the finite sets
of sites `X l` and the sets `L l x` of basis states at a site `x`. For `false` they are the
lattice Hamiltonians: on every lattice a Hermitian operator on the tensor product
`EuclideanSpace ℂ (∀ x, L l x)` of the local spaces. For `true` they are the families of spaces
of ground states that some lattice Hamiltonian has. -/
abbrev LatticeMember (L : ∀ l, X l → Type) [∀ l x, Fintype (L l x)] :
    (groundState : Bool) → Type
  | false => {H : ∀ l, EuclideanSpace ℂ (∀ x, L l x) →L[ℂ] EuclideanSpace ℂ (∀ x, L l x) //
      ∀ l, IsSelfAdjoint (H l)}
  | true => {G : ∀ l, Submodule ℂ (EuclideanSpace ℂ (∀ x, L l x)) // IsGroundStates G}

/-- The set `P` of lattice Hamiltonians, or else of ground states of lattice Hamiltonians, is a
*topological phase of matter*, for an equivalence relation `r` on members of that kind and a
relation `Realizes` between classes and theories that says what it is to realize a theory at low
energy: `P` is a class of `r`, and it realizes some unitary topological quantum field theory `Z`
over the complex numbers, one whose hermitian forms are positive definite.

No condition ties `r` and `Realizes` to the physics of the system; that is left to whoever chooses
them. If every class realizes every theory, then every class of `r` is a phase.

See more: rowell-wang-math-tqc p.7
See more: rowell-wang-math-tqc p.29
See more: rowell-wang-math-tqc p.7
Convention: equivalence, realization, undefined in the source, are parameters; `groundState`: Hamiltonians (`false`) or ground states (`true`); a system is on any family of finite lattices, any dimension, given by sites and local spaces, no locality imposed; unitary includes positive definite hermitian forms. -/
def IsTopologicalPhase (groundState : Bool) (r : Setoid (LatticeMember L groundState))
    (Realizes : Set (LatticeMember L groundState) → TQFT m (ModuleCat.{0} ℂ) → Prop)
    (P : Set (LatticeMember L groundState)) : Prop :=
  P ∈ r.classes ∧ ∃ (Z : TQFT m (ModuleCat.{0} ℂ))
    (h : ∀ S : ClosedOrientedManifold m, Z.obj S →ₗ⋆[ℂ] Z.obj S →ₗ[ℂ] ℂ),
    TQFT.IsUnitary Z h ∧ (∀ S x, x ≠ 0 → 0 < (h S x x).re) ∧ Realizes P Z

end Quantum
