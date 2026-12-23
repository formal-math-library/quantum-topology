/-
The triangular subalgebras of the quantum group, as one family.
-/
import Mathlib.Data.Sign.Defs
import Canon.QuantumGroup.Triangular

/-!
# The triangular subalgebras `U⁻`, `U⁰`, `U⁺` of `U_q(𝔤)`

Berenstein and Zelevinsky single out three subalgebras of the quantized enveloping algebra
`U = QuantumGroup.Uq k q R`: the least subalgebras containing all `F_i`, all `K_λ`, and all
`E_i`.

## Main definitions

* `QuantumGroup.Uq.triangularPart k q R`: the three subalgebras as a family indexed by the
  sign, `-1 ↦ U⁻`, `0 ↦ U⁰`, `1 ↦ U⁺`.  The members are `Uq.negPart`, `Uq.cartanPart` and
  `Uq.posPart` of `Canon.QuantumGroup.Triangular`.
-/

namespace QuantumGroup

namespace Uq

variable {I : Type*} {Λ : Type*} [AddCommGroup Λ]
variable (k : Type*) [Field k] (q : kˣ) {C : CartanDatum I} (R : LatticeDatum C Λ)

/-- The **triangular subalgebras** `U⁻`, `U⁰`, `U⁺` of the quantized enveloping algebra
`U = U_q(𝔤)`, as a family of `k`-subalgebras of `U` indexed by the sign:

* the member at `-1` is `U⁻ = Uq.negPart`, the least subalgebra containing all the `F_i`;
* the member at `0` is `U⁰ = Uq.cartanPart`, the least subalgebra containing all the `K_λ`,
  `λ` in the lattice `Λ`;
* the member at `1` is `U⁺ = Uq.posPart`, the least subalgebra containing all the `E_i`.

See more: berenstein-zelevinsky-quantum-cluster p.31
See more: berenstein-zelevinsky-quantum-cluster p.30
See more: berenstein-zelevinsky-quantum-cluster p.31
Convention: any field `k` and any unit `q` of `k` replace `ℚ(q)` and its indeterminate; the Cartan matrix with its symmetrizers is the Cartan datum, and the lattice of the `K_λ`, which is the weight lattice `P` in the source, is that of the lattice datum `R`; the three subalgebras form one family, indexed by the signs `-1`, `0`, `1` for `U⁻`, `U⁰`, `U⁺`. -/
noncomputable def triangularPart : SignType → Subalgebra k (Uq k q R)
  | .neg => negPart k q R
  | .zero => cartanPart k q R
  | .pos => posPart k q R

end Uq

end QuantumGroup
