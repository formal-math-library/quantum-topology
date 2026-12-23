/-
The Weyl modules of the Lusztig quantum group at a power of a unit.
-/
import Canon.Tilting.WeylModule

/-!
# The Weyl module of the Lusztig quantum group at `q = s ^ L`

In the setting of quantum groups at roots of unity one fixes a positive integer `L` and works
over a ring `B` with a unit `s`; the quantum parameter is `q = s ^ L`.  The Lusztig quantum group
`U^res_s(𝔤)` is the restricted quantum group at `q`, the base change of Lusztig's integral form
over `A = ℤ[q, q⁻¹]` along `q ↦ s ^ L`, and its Weyl module `W^λ_s` of highest weight `λ` is the
base change along the same map of the lattice `W^λ_A = U_A v` that the integral form generates
from a highest weight vector `v` of the simple module `W^λ` of the generic quantum group.

## Main definitions

* `QuantumGroup.RestrictedUq.WeylModuleAtRoot C L B s x`: the Weyl module `W^x_s`, a module over
  the restricted quantum group at `s ^ L`.
-/

namespace QuantumGroup

namespace RestrictedUq

variable {I : Type*} (C : CartanDatum I) (L : ℕ) (B : Type*) [CommRing B] (s : Bˣ) (x : I → ℤ)

/-- The quantum parameter `q = s ^ L` of the Lusztig quantum group at a unit `s`: the image of
the variable `q` under the ring homomorphism `ℤ[q, q⁻¹] → B` that passes through `ℤ[s, s⁻¹]`,
with `q ↦ s ^ L`. -/
def WeylModuleAtRoot.parameter (L : ℕ) {B : Type*} [CommRing B] (s : Bˣ) : Bˣ :=
  s ^ L

/-- The Weyl module `W^λ_s` of the Lusztig quantum group `U^res_s(𝔤)`, for a unit `s` of a
commutative ring `B` and the quantum parameter `q = s ^ L`: the module over the restricted
quantum group at `q` obtained by base change, along the ring homomorphism `ℤ[q, q⁻¹] → B` with
`q ↦ s ^ L`, from the lattice `W^λ_A = U_A v` that Lusztig's integral form `U_A` generates from
a highest weight vector `v` of the simple module of highest weight `λ` of the generic quantum
group.  Passing first to `ℤ[s, s⁻¹]` by `q ↦ s ^ L` and then to `B` gives the same module.  In
the source `B = ℚ[s]` for a primitive root of unity `s` of order `l L`.

See more: sawin-roots-of-unity p.6
See more: sawin-roots-of-unity p.7
See more: sawin-roots-of-unity p.7
Convention: a weight is the vector of its coordinates in the fundamental weights; stated for every commutative ring `B`, unit `s`, natural number `L` and weight, where the source has the rationals with a primitive root of unity `s` of order `l L` adjoined, `L` positive and the weight dominant. -/
noncomputable def WeylModuleAtRoot :
    ModuleCat (RestrictedUq (RootDatum.rootLattice C) B (WeylModuleAtRoot.parameter L s)) :=
  Tilting.WeylModule C B (WeylModuleAtRoot.parameter L s) x

namespace WeylModuleAtRoot

noncomputable instance instModuleBase : Module B (WeylModuleAtRoot C L B s x) := by
  delta WeylModuleAtRoot; infer_instance

instance instIsScalarTower :
    IsScalarTower B (RestrictedUq (RootDatum.rootLattice C) B (parameter L s))
      (WeylModuleAtRoot C L B s x) := by
  delta WeylModuleAtRoot; infer_instance

end WeylModuleAtRoot

end RestrictedUq

end QuantumGroup
