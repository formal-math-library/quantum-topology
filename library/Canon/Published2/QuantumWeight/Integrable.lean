/-
Integrable modules over a quantum group.
-/
import Canon.QuantumGroup.WeightModule

/-!
# Integrable modules

An integrable module over a quantum group is a sum of weight spaces on which the generators `E_i`
and `F_i` are locally nilpotent.  For one simple root `α` it is an integrable module of quantum
`𝔰𝔩₂`: the operators `E` and `F` shift the weights by `±α`, and `E F - F E` is the quantum integer
`⟨μ, α^∨⟩` on the space of the weight `μ`.

## Main definition

* `Published2.QuantumWeight.IsIntegrable q R V`: the module `V` is integrable.
-/

namespace Published2.QuantumWeight

open QuantumGroup

/-- The module `V` over the quantum group is *integrable*: it is the sum of its weight spaces for
the integral weights, and for every vector `v` and every `i` some power of `E_i` and some power of
`F_i` kill `v`.

See more: rouquier-2-kac-moody p.34
See more: kamnitzer-tingley-crystal-commutor-r-matrix p.8
Convention: `q` is not a root of unity, as in the source, where it is an indeterminate; at a root of unity the divided powers would be needed. -/
structure IsIntegrable {I Λ : Type*} [AddCommGroup Λ] {C : CartanDatum I} {k : Type*} [Field k]
    (q : kˣ) (R : LatticeDatum C Λ) (V : Type*) [AddCommGroup V] [Module k V] [Module (Uq k q R) V]
    [IsScalarTower k (Uq k q R) V] : Prop where
  /-- The module is the sum of its weight spaces. -/
  isTypeOne : IsTypeOne q R V
  /-- The operators `E_i` are locally nilpotent. -/
  exists_E_pow_smul : ∀ i (v : V), ∃ n : ℕ, Uq.E k q R i ^ n • v = 0
  /-- The operators `F_i` are locally nilpotent. -/
  exists_F_pow_smul : ∀ i (v : V), ∃ n : ℕ, Uq.F k q R i ^ n • v = 0

end Published2.QuantumWeight
