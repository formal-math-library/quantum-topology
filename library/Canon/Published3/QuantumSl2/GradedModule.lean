/-
Weight modules of the quantum group of `sl₂`, as graded modules with two operators.
-/
import Canon.QuantumGroup.QNumber
import Mathlib.Algebra.DirectSum.Module

/-!
# Weight modules of quantum `sl₂` without a basis

## Main definition

* `Published3.QuantumSl2.IsWeightModule q 𝒱 E F`: the operators `E` and `F` make the direct sum of
  the submodules `𝒱 m`, `m` an integer, a weight module of `U_q(sl₂)`.
-/

namespace Published3.QuantumSl2

/-- A module `V` with submodules `𝒱 m`, one for each integer `m`, and operators `E` and `F` is a
**weight module of the quantum group `U_q(sl₂)`** with the weight spaces `𝒱 m`: it is the direct sum
of them, `E` raises the weight by two, `F` lowers it by two, and `E F - F E` is the quantum integer
`[m] = (q^m - q^(-m)) / (q - q⁻¹)` on the vectors of weight `m`.  The generator `K` acts on them as
`q^m`.

See more: kolb-quantum-symmetric-kac p.34
See more: egno-tensor-categories p.118
See more: queffelec-rose-athfraksl-n-foam p.29
Convention: for `sl₂`, whose weights are the integers `m = (α, μ)`; `K`, which acts as `q^m` on the vectors of weight `m`, is no datum; any commutative ring and unit `q` are allowed, the quantum integer being `q^(m-1) + ⋯ + q^(1-m)` for `m ≥ 0` also where `q² = 1`. -/
structure IsWeightModule {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V] (q : kˣ)
    (𝒱 : ℤ → Submodule k V) (E F : Module.End k V) : Prop where
  /-- The module is the direct sum of its weight spaces. -/
  isInternal : DirectSum.IsInternal 𝒱
  /-- `E` raises the weight by two. -/
  E_mem (m : ℤ) {v : V} (hv : v ∈ 𝒱 m) : E v ∈ 𝒱 (m + 2)
  /-- `F` lowers the weight by two. -/
  F_mem (m : ℤ) {v : V} (hv : v ∈ 𝒱 m) : F v ∈ 𝒱 (m - 2)
  /-- The commutator of `E` and `F` acts on the vectors of weight `m` as the quantum integer of
  `m`. -/
  comm (m : ℤ) {v : V} (hv : v ∈ 𝒱 m) : E (F v) - F (E v) = QuantumGroup.qInt q m • v

end Published3.QuantumSl2
