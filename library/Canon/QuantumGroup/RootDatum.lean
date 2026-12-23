/-
The former name of the lattice data of a quantum group.
-/
import Canon.QuantumGroup.CartanDatum

/-!
# Lattice data under their former name

The lattice data `QuantumGroup.LatticeDatum C Λ` of a quantum group were first called
`QuantumGroup.RootDatum C Λ`, and tests written under that name still state their results for
it.  This file keeps the name as an abbreviation, with `RootDatum.root`, `RootDatum.pairing` and
`RootDatum.mk` for `LatticeDatum.root`, `LatticeDatum.pairing` and `LatticeDatum.mk`.

The name is historical: no perfect pairing between two lattices is asked, so this is not a root
datum in Lusztig's sense; see the description of `LatticeDatum`.
-/

namespace QuantumGroup

/-- The lattice data `LatticeDatum C Λ` of a quantum group: a family
`root i` of elements of the abelian group `Λ` and a family `pairing i : Λ →+ ℤ` of additive maps
with `pairing j (root i) = d i * a i j`. -/
abbrev RootDatum {I : Type*} (C : CartanDatum I) (Λ : Type*) [AddCommGroup Λ] : Type _ :=
  LatticeDatum C Λ

namespace RootDatum

variable {I : Type*} {C : CartanDatum I} {Λ : Type*} [AddCommGroup Λ]

/-- The elements of `Λ` with `K_i = K_(root i)`. -/
abbrev root (R : RootDatum C Λ) : I → Λ :=
  LatticeDatum.root R

/-- The integer pairing with the `i`-th simple root, for lattice data under their former
name. -/
abbrev pairing (R : RootDatum C Λ) : I → Λ →+ ℤ :=
  LatticeDatum.pairing R

/-- The lattice data with given elements `root i` and additive maps `pairing i`, under their
former name. -/
abbrev mk (root : I → Λ) (pairing : I → Λ →+ ℤ)
    (h : ∀ i j, pairing j (root i) = (C.d i : ℤ) * C.cartan i j) : RootDatum C Λ :=
  LatticeDatum.mk root pairing h

/-- Compatibility: `pairing j (root i) = d i * a i j`. -/
theorem pairing_root (R : RootDatum C Λ) (i j : I) :
    R.pairing j (R.root i) = (C.d i : ℤ) * C.cartan i j :=
  LatticeDatum.pairing_root R i j

end RootDatum

end QuantumGroup
