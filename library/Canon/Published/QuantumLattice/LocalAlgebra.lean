/-
The local algebras of a quantum lattice system.
-/
import Canon.Lemmas.Links.QuantumLattice.Support

/-!
# Local algebras

A quantum lattice system attaches a Hilbert space to every site, and a finite system of sites has
their tensor product. The operators `A ⊗ 1` that act only on some of the sites form a star
subalgebra of the algebra of all operators, the local algebra of these sites.

* `Published.QuantumLattice.localAlgebra L S`: the local algebra of the set `S` of sites.
-/

open Quantum (support)

namespace Published.QuantumLattice

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- The *local algebra* of a set `S` of sites, in a finite system with basis states `L x` at the
site `x`: the star subalgebra of all operators whose support lies in `S`. They are the operators
`A ⊗ 1`, with `A` on the tensor factors in `S` and the identity on the other factors.

See more: bmns-automorphic-equivalence-within p.11
See more: bmns-automorphic-equivalence-within p.23
Convention: the local algebra is taken as a subalgebra of the algebra of the whole finite system, where `A` is identified with `A ⊗ 1`; the Hilbert spaces of the sites are finite-dimensional, the case of quantum spin systems, and given with bases. -/
def localAlgebra (L : X → Type*) [∀ x, Fintype (L x)] [∀ x, DecidableEq (L x)] (S : Set X) :
    StarSubalgebra ℂ (EuclideanSpace ℂ (∀ x, L x) →L[ℂ] EuclideanSpace ℂ (∀ x, L x)) where
  carrier := {O | support O ⊆ S}
  mul_mem' h h' := (support_mul_subset _ _).trans (Set.union_subset h h')
  add_mem' h h' := (support_add_subset _ _).trans (Set.union_subset h h')
  algebraMap_mem' c := (support_algebraMap c).trans_subset (Set.empty_subset _)
  star_mem' h := (support_star_subset _).trans h

end Published.QuantumLattice
