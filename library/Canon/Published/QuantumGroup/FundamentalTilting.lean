/-
The fundamental tilting module of quantum `sl₂`.
-/
import Canon.QuantumSl2.Lusztig

/-!
# The fundamental tilting module of quantum `sl₂`

The two-dimensional module `V` of quantum `sl₂`, with its divided powers, is a tilting module, and
every tilting module is a summand of a sum of tensor powers of `V`.

* `Published.QuantumGroup.fundamentalTilting q`: the module `V` as an object of the category of
  tilting modules.
-/

namespace Published.QuantumGroup

open QuantumSl2

universe u

/-- The fundamental module `V` of quantum `sl₂` as an object of the category of tilting modules:
the module with two basis vectors `v₀`, `v₁`, on which `E v₀ = 0`, `F v₀ = v₁`, `K v₀ = q v₀`,
`E v₁ = v₀`, `F v₁ = 0`, `K v₁ = q⁻¹ v₁`, and on which the divided powers `E^(r)` and `F^(r)`
vanish for `r ≥ 2`.

See more: bpw-quantum-link-homology p.69
Convention: the source has the generators `E`, `F`, `K` alone, over any ring; here `V` carries the divided powers of Lusztig's form too, through which it is a tilting module, and the ring is a field. -/
def fundamentalTilting {k : Type u} [Field k] (q : kˣ) : TiltingCat q :=
  ⟨LusztigModule.std q, isTilting_std⟩

end Published.QuantumGroup
