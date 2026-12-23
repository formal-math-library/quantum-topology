import Canon.RepresentationTheory.QuantumGroup.RootOfUnity.Representation.SpecializationGrading


noncomputable section

open scoped DirectSum

universe v

namespace RootPairing.Base

open QuantumGroup QuantumGroup.DrinfeldJimbo

variable {ιR M N : Type*} [AddCommGroup M] [AddCommGroup N] {Pr : RootPairing ιR ℤ M N}
  (b : Pr.Base) {ι : Type*} [Fintype ι] [DecidableEq ι]
  {A P C : Matrix ι ι ℤ} (w : List ι) {k : Type*} [Field k]
  (ζ : kˣ) (p : ℕ) (e : b.support ≃ ι)

omit [DecidableEq ι] in
theorem rootLatticeToWeight_injective : Function.Injective (b.rootLatticeToWeight e) := by
  rw [injective_iff_map_eq_zero]
  intro ν hν
  have hli : LinearIndependent ℤ fun α : b.support => Pr.root α := b.linearIndepOn_root
  have h : ∑ α : b.support, ν (e α) • Pr.root α = 0 := by
    rw [← hν]
    show _ = ∑ i, ν i • Pr.root (e.symm i)
    exact Fintype.sum_equiv e _ _ fun α => by rw [Equiv.symm_apply_apply]
  funext i
  have := Fintype.linearIndependent_iff.1 hli (fun α => ν (e α)) h (e.symm i)
  simpa using this

variable (hA0 : ∀ i, 0 < A i i) (hdvd : ∀ i j, A i i ∣ 2 * A j i) (hsymm : A.IsSymm)
  (hneg : ∀ i j, j ≠ i → A i j ≤ 0)

variable [DecidableEq M]

variable (d : Pr.RootSymmetriser)

def IsCaseTwoRegime [CharZero k] : Prop :=
  1 < p ∧ (∀ α β : b.support, Pr.pairing α β ≠ 0 → Nat.Coprime p (Pr.pairing α β).natAbs) ∧
    IsPrimitiveRoot (ζ : k) p ∧ ∀ x : k, ∃ q : Polynomial ℚ, q.eval₂ (Rat.castHom k) (ζ : k) = x

end RootPairing.Base
