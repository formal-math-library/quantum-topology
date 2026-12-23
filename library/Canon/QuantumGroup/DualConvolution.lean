/-
The convolution product on the dual of the quantum group.
-/
import Canon.QuantumGroup.CoOpposite

/-!
# The convolution product on the dual of `U_q(𝔤)`

The dual space `U* = Hom_k(U, k)` of the quantized enveloping algebra `U = QuantumGroup.Uq k q R`
is an algebra: two linear functionals are multiplied by evaluating them on the two tensor factors
of the comultiplication.

## Main definitions

* `QuantumGroup.Uq.dualConvolution k q R f g`: the product `f g` of `f, g ∈ U*`, the functional
  `u ↦ (f ⊗ g)(Δ u)`.

The comultiplication is that of Berenstein–Zelevinsky, `Uq.bialgebraCop`; with that of
`Canon.QuantumGroup.Hopf` one gets the product with the two factors in the other order.
-/

open scoped TensorProduct

namespace QuantumGroup

namespace Uq

variable {I : Type*} {Λ : Type*} [AddCommGroup Λ]
variable (k : Type*) [Field k] (q : kˣ) {C : CartanDatum I} (R : LatticeDatum C Λ)

/-- The **convolution product** `f g` of two linear functionals `f`, `g` on the quantized
enveloping algebra `U = U_q(𝔤)`: the linear functional obtained by first applying the
comultiplication `Δ : U → U ⊗ U` and then evaluating `f` on the first tensor factor and `g` on
the second, `(f g)(u) = (f ⊗ g)(Δ u)`; for `Δ u = ∑ u₁ ⊗ u₂` this is `∑ f(u₁) g(u₂)`.  The
comultiplication is that of the bialgebra structure `Uq.bialgebraCop`, with
`Δ E_i = E_i ⊗ 1 + K_{α_i} ⊗ E_i`, and the value `f(u₁) ⊗ g(u₂)` in `k ⊗ k` is read in `k` as
the product `f(u₁) g(u₂)`.

See more: berenstein-zelevinsky-quantum-cluster p.31
See more: berenstein-zelevinsky-quantum-cluster p.32
See more: berenstein-zelevinsky-quantum-cluster p.31
Convention: any field `k` and any unit `q` of `k` replace `ℚ(q)` and its indeterminate, and the lattice of the `K_λ` is that of the lattice datum `R`; the comultiplication is that of Berenstein–Zelevinsky, `Uq.bialgebraCop`, the opposite of the instance of this library, for which the two factors of the product would be exchanged. -/
noncomputable def dualConvolution (f g : Module.Dual k (Uq k q R)) : Module.Dual k (Uq k q R) :=
  LinearMap.mul' k k ∘ₗ TensorProduct.map f g ∘ₗ (bialgebraCop k q R).comul

end Uq

end QuantumGroup
