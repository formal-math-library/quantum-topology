import Canon.Other.Proofs.QuantumGroup.PivotalElement
import Canon.Other.Proofs.QuantumGroup.SpecialisationModule
import Canon.Other.Proofs.QuantumGroup.WeightForm
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.TensorProduct.Basic

/-!
# Vector bases

The properties of the vector representations of orthogonal and symplectic type from which their
braiding and its skein relation follow: a basis of weight vectors with opposite weights at
opposite places, generated from its first vector, and an invariant vector in the square.
-/

noncomputable section

open TensorProduct

namespace Canon.LusztigSpecialisation

variable {I : Type*} [Fintype I] {D : CartanDatum I} {k : Type*} [Field k] [CharZero k]
  {ζ : kˣ} {V : Type*} [AddCommGroup V] [Module k V] [Module (LusztigSpecialisation D ζ) V]
  [IsScalarTower k (LusztigSpecialisation D ζ) V]

/-- The basis `e`, with weights `μ`, is that of a vector representation with sign `ε`, braiding
eigenvalue `q` at the top and twist `A`, for `s ^ L = ζ`. -/
structure IsVectorBasis (s q A ε : kˣ) {m : ℕ} (e : Module.Basis (Fin (m + 2)) k V)
    (μ : Fin (m + 2) → I → ℤ) : Prop where
  sign : ε = 1 ∨ ε = -1
  mem : ∀ a, e a ∈ weightSpace D ζ V (μ a)
  injective : Function.Injective μ
  weight_rev : ∀ a, μ a.rev = -μ a
  highest : ∀ i, ofForm D ζ (lusztigForm.dividedE D i 1) • e 0 = 0
  lowering : ∀ a, a ≠ 0 → ∃ i b, b < a ∧ ∃ t : k, t ≠ 0 ∧
    ofForm D ζ (lusztigForm.dividedF D i 1) • e b = t • e a
  raising : ∀ a, a ≠ 0 → ∃ i b, b < a ∧ ∃ t : k, t ≠ 0 ∧
    ofForm D ζ (lusztigForm.dividedE D i 1) • e a = t • e b
  singular : ∀ a, (∀ i, μ 0 i = 0 → ofForm D ζ (lusztigForm.dividedE D i 1) • e a = 0) →
    a = 0 ∨ a = Fin.last (m + 1) ∨
      ∃ i, ∃ t : k, t ≠ 0 ∧ ofForm D ζ (lusztigForm.dividedF D i 1) • e 0 = t • e a
  top_exponent : s ^ (D.symmetriserGcd * D.weightExponent (μ 0) (μ 0)) = q
  middle : ∀ a i, ∀ t : k, t ≠ 0 → a ≠ Fin.last (m + 1) →
    ofForm D ζ (lusztigForm.dividedF D i 1) • e 0 = t • e a →
      D.weightExponent (μ 0) (μ a) = 0 ∧ (ζ ^ D.d i) ^ μ 0 i = q
  pivot_top : ∃ p : kˣ, q * p = A ∧ pivotalElement D ζ • e 0 = (p : k) • e 0
  cup : ∃ c : Fin (m + 2) → k, (∀ a, c a ≠ 0) ∧
    (∀ a, pivotalElement D ζ • e a = (ε : k) • (c a / c a.rev) • e a) ∧
    (∀ i, ∑ a, c a • ((ofForm D ζ (lusztigForm.dividedE D i 1) • e a) ⊗ₜ[k]
        (ofForm D ζ (lusztigForm.K D (Finsupp.single i 1)) • e a.rev) +
      e a ⊗ₜ[k] (ofForm D ζ (lusztigForm.dividedE D i 1) • e a.rev)) = 0) ∧
    ∀ i, ∑ a, c a • ((ofForm D ζ (lusztigForm.dividedF D i 1) • e a) ⊗ₜ[k] e a.rev +
      (ofForm D ζ (lusztigForm.K D (-Finsupp.single i 1)) • e a) ⊗ₜ[k]
        (ofForm D ζ (lusztigForm.dividedF D i 1) • e a.rev)) = 0
  qdim : ((q : k) - ↑q⁻¹) *
      (LinearMap.trace k V (DistribSMul.toLinearMap k V (pivotalElement D ζ)) - (ε : k)) =
    (A : k) - ↑A⁻¹

end Canon.LusztigSpecialisation

end
