/-
Weight spaces for the elements `K_i` of a quantum group at a value of the parameter.
-/
import Canon.QuantumGroup.Restricted
import Mathlib.LinearAlgebra.Eigenspace.Basic

/-!
# Weight spaces for the elements `K_i`

## Main definition

* `Published3.QuantumGroup.kWeightSpace ρ x`: the vectors on which each `K_i` acts as `ζ_i ^ x i`,
  in a representation of Lusztig's form of the quantum group at the value `ζ` of the parameter.
-/

noncomputable section

namespace Published3.QuantumGroup

open _root_.QuantumGroup _root_.QuantumGroup.RestrictedUq

/-- The **weight space** of weight `x` of a representation `ρ` of Lusztig's form of the quantum
group at the value `ζ` of the parameter: the vectors `v` with `K_i v = ζ_i ^ x i v` for every `i`,
where `ζ_i = ζ ^ d i`.

See more: kolb-quantum-symmetric-kac p.15
Convention: the weight is given by its values `x i` on the simple coroots, and the parameter `q` of the source by any unit `ζ` of a commutative ring. Only the elements `K_i` are asked about, so at a root of unity several weights have the same weight space. -/
def kWeightSpace {I : Type*} {C : CartanDatum I} {B : Type*} [CommRing B] {ζ : Bˣ} {V : Type*}
    [AddCommGroup V] [Module B V]
    (ρ : RestrictedUq (RootDatum.rootLattice C) B ζ →ₐ[B] Module.End B V) (x : I → ℤ) :
    Submodule B V :=
  ⨅ i : I, (ρ (K (RootDatum.rootLattice C) B ζ ((RootDatum.rootLattice C).root i))).eigenspace
    (((ζ ^ C.d i) ^ x i : Bˣ) : B)

end Published3.QuantumGroup

end
