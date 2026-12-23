/-
Integral forms of the modules of a quantum group.
-/
import Canon.Tilting.WeylModule
import Canon.QuantumGroup.RestrictedWeight
import Canon.Lemmas.QuantumGroup.RestrictedRelations
import Mathlib.Algebra.Module.Lattice

/-!
# Integral forms of the modules of a quantum group

Let `V` be a module of the quantum group with divided powers at a unit `ζ` of a commutative ring
`B`, and let `A` be a subring of `B`. In the source `B` is the field `ℚ(s)` and `A` the ring
`ℤ[s, s⁻¹]`, and `ζ` is a power of `s`. An integral form of `V` is a lattice over `A` in `V` that is
stable under the divided powers. The highest weight vector of a Weyl module generates one.

## Main definitions

* `Published3.IsIntegralForm ρ M`: the `A`-submodule `M` is an integral form of the module `V`.
* `Published3.weylLattice C A ζ x`: the integral form of the Weyl module of highest weight `x` that
  its highest weight vector generates.
-/

namespace Published3

open _root_.QuantumGroup

variable {I B : Type*} [CommRing B]

/-- An *integral form* over the subring `A` of `B` of a module `V` of the quantum group at `ζ`: a
lattice `M` over `A` in `V`, that is, a finitely generated `A`-submodule that spans `V`, which
Lusztig's integral form of the quantum group maps to itself and which is the sum of its
intersections with the weight spaces of `V`.

See more: sawin-roots-of-unity p.7
Convention: B is meant to be the field of fractions of A, and then V is the extension of scalars of M; the integral forms of the source are moreover free over A. -/
structure IsIntegralForm {C : CartanDatum I} {ζ : Bˣ} {V : Type*} [AddCommGroup V] [Module B V]
    (ρ : RestrictedUq (RootDatum.rootLattice C) B ζ →ₐ[B] Module.End B V) {A : Subring B}
    (M : Submodule A V) : Prop extends Submodule.IsLattice B M where
  /-- It is stable under the divided powers and the elements `K_μ`. -/
  map_mem : ∀ u, ∀ m ∈ M, ρ (RestrictedUq.ofLusztigForm (RootDatum.rootLattice C) B ζ u) m ∈ M
  /-- It is spanned by weight vectors. -/
  le_iSup_weightSpace : M ≤ ⨆ x, M ⊓ (RestrictedUq.weightSpace ρ x).restrictScalars A

/-- The lattice over the subring `A` of `B` in the Weyl module of highest weight `x` at `ζ` that the
highest weight vector generates under Lusztig's integral form of the quantum group.

See more: sawin-roots-of-unity p.7 -/
noncomputable def weylLattice (C : CartanDatum I) (A : Subring B) (ζ : Bˣ) (x : I → ℤ) :
    Submodule A (Tilting.WeylModule C B ζ x) :=
  Submodule.span A (Set.range fun u => RestrictedUq.ofLusztigForm (RootDatum.rootLattice C) B ζ u •
    Tilting.WeylModule.highestWeightVector C B ζ x)

end Published3
