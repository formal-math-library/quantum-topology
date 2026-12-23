import Canon.RepresentationTheory.QuantumGroup.HabiroLe.CartanDatum.TraceValue
import Canon.RepresentationTheory.QuantumGroup.HabiroLe.CartanDatum.CablingYangBaxter

open TensorProduct

namespace QuantumGroup.QuantumEnhancement

open DrinfeldJimbo WeightCartan TraceValue CablingYangBaxter

section Unit

variable (k : Type*) [Field k] {ι : Type*} [Fintype ι] [DecidableEq ι] (D : _root_.CartanDatum ι)

/-- The unit `K_β` of `U_q(g)` of a Cartan datum, with inverse `K_{-β}`: the group-like element
whose action is the enhancement `μ` (for `β = -2ρ`, `K_{-2ρ}`; p. 8 prints no `K`, only
`µ^i_j = δ_{i,j} q^{(2i−N+1)/2}`).

See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
noncomputable def unitK (β : ι → ℤ) : (UqRoot k (Matrix.of D.pairing))ˣ where
  val := K β
  inv := K (-β)
  val_inv := HopfWitness.K_mul_K_neg β
  inv_val := HopfWitness.K_neg_mul_K β

end Unit

section Enhancement

variable {k : Type*} [Field k] {ι : Type*} [Fintype ι] [DecidableEq ι] {D : _root_.CartanDatum ι}
  {V : Type*} [AddCommGroup V] [Module (RatFunc k) V]

/-- The enhancement `μ = ρ(K_β)` as an automorphism of `V`, with inverse `ρ(K_{-β})`.

See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
noncomputable def muEquiv (ρ : UqRoot k (Matrix.of D.pairing) →ₐ[RatFunc k] Module.End (RatFunc k) V) (β : ι → ℤ) :
    V ≃ₗ[RatFunc k] V :=
  LinearEquiv.ofLinearMap (ρ (unitK k D β)) (ρ ↑(unitK k D β)⁻¹)
    (by rw [← Module.End.mul_eq_comp, ← map_mul, Units.mul_inv, map_one, Module.End.one_eq_id])
    (by rw [← Module.End.mul_eq_comp, ← map_mul, Units.inv_mul, map_one, Module.End.one_eq_id])

/-- `μ = ρ(K_β)` as an endomorphism.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem muEquiv_toLinearMap (ρ : UqRoot k (Matrix.of D.pairing) →ₐ[RatFunc k] Module.End (RatFunc k) V)
    (β : ι → ℤ) : (muEquiv ρ β).toLinearMap = ρ (K β) :=
  rfl

variable [FiniteDimensional (RatFunc k) V]
  {ρ : UqRoot k (Matrix.of D.pairing) →ₐ[RatFunc k] Module.End (RatFunc k) V}
  {S : Finset (ι → ℤ)} {π : (ι → ℤ) → Module.End (RatFunc k) V}

end Enhancement

end QuantumGroup.QuantumEnhancement
