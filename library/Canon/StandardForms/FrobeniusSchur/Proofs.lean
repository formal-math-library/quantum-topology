/-
The Frobenius–Schur theorem for semisimple Hopf algebras over an algebraically closed field:
proof.
-/
import Canon.StandardForms.FrobeniusSchur.Statements
import Canon.Lemmas.HandleCalculus.Cosemisimple
import Canon.Lemmas.StandardForms.FrobeniusSchur.CharacterSum
import Canon.Lemmas.StandardForms.FrobeniusSchur.EtingofGelaki
import Canon.Lemmas.StandardForms.FrobeniusSchur.Indicator

/-!
# The Frobenius–Schur theorem: proof

The antipode is an involution and the dimension is not zero in the field: by Larson and Radford
in characteristic zero, by the lifting theorem of Etingof and Gelaki in positive characteristic.
The second indicator is then read from the line of invariant forms, and the trace of the antipode
from Radford's trace formula and the decomposition of the regular trace.
-/

universe u v w

open Coalgebra

namespace StandardForms.FrobeniusSchur

variable {k : Type u} {H : Type v} [Field k] [IsAlgClosed k] [Ring H] [HopfAlgebra k H]
  [FiniteDimensional k H] [IsSemisimpleRing H]

/-- Under the hypotheses of the theorem the antipode is an involution and the dimension is not
zero in the field. -/
private theorem isInvolutory_and_finrank_ne_zero
    (hk : ∀ p : ℕ, p ≠ 0 → CharP k p → p ≠ 2 ∧ HandleCalculus.IsCosemisimple k H) :
    Hopf.IsInvolutory k H ∧ (Module.finrank k H : k) ≠ 0 := by
  obtain ⟨p, hp⟩ := CharP.exists k
  rcases CharP.char_is_prime_or_zero k p with hpp | rfl
  · have := Fact.mk hpp
    have hdual : IsSemisimpleRing (Hopf.Dual k H) :=
      HandleCalculus.Coalg.isSemisimpleRing_dual_iff.2 (hk p hpp.ne_zero hp).2
    obtain ⟨φ, hφ, hφ1⟩ := exists_integralOn_of_isSemisimpleRing_dual (k := k) (H := H)
    have hS := isInvolutory_of_cosemisimple hφ hφ1 p
    exact ⟨hS, finrank_ne_zero hS hdual⟩
  · have := CharP.charP_to_charZero k
    have : Nontrivial H := nontrivial_of_ne 1 0 (Hopf.one_ne_zero_of_hopfAlgebra k H)
    exact ⟨Hopf.isInvolutory_of_isSemisimpleRing k H, Nat.cast_ne_zero.2 Module.finrank_pos.ne'⟩

/-- The Frobenius–Schur theorem of Linchenko and Montgomery for a semisimple Hopf algebra over an
algebraically closed field, with the three statements of the source.

Route: that the antipode is an involution is `Hopf.isInvolutory_of_isSemisimpleRing`
(Larson–Radford) in characteristic zero and `isInvolutory_of_cosemisimple` (Etingof–Gelaki, proved
here by lifting to Witt vectors) in positive characteristic, where cosemisimplicity is turned into
semisimplicity of the dual algebra by `HandleCalculus.Coalg.isSemisimpleRing_dual_iff`. Departures: the matrix blocks,
Albert's theorem and the dual bases of the source are replaced, for (1) and (2), by Schur's lemma
on invariant forms with the flip (`indicator_two_cases`) and, for (3), by Radford's trace formula
with the decomposition of the regular character (`exists_trace_antipode_eq_sum`); Larson's theorem
on the degrees of the irreducible modules is then not needed, only that the dimension is not zero
in the field (`finrank_ne_zero`). -/
theorem frobeniusSchur_theorem_proved {k : Type u} {H : Type v} [Field k] [IsAlgClosed k] [Ring H]
    [HopfAlgebra k H] [FiniteDimensional k H] [IsSemisimpleRing H]
    (hk : ∀ p : ℕ, p ≠ 0 → CharP k p → p ≠ 2 ∧ HandleCalculus.IsCosemisimple k H) :
    (∀ (V : Type w) [AddCommGroup V] [Module k V] (ρ : H →ₐ[k] Module.End k V),
      Hopf.IsIrreducibleRep ρ →
        FiniteDimensional k V ∧
          (Hopf.frobeniusSchurIndicator 2 ρ = 0 ∨ Hopf.frobeniusSchurIndicator 2 ρ = 1 ∨
            Hopf.frobeniusSchurIndicator 2 ρ = -1) ∧
          (Hopf.frobeniusSchurIndicator 2 ρ ≠ 0 ↔
            ∃ e : V ≃ₗ[k] Module.Dual k V, Hopf.IsRepHom ρ (Hopf.dualRep ρ) e.toLinearMap) ∧
          (Hopf.frobeniusSchurIndicator 2 ρ = 1 ↔
            ∃ b : LinearMap.BilinForm k V,
              b.Nondegenerate ∧ Hopf.IsInvariantForm ρ b ∧ ∀ x y, b y x = b x y) ∧
          (Hopf.frobeniusSchurIndicator 2 ρ = -1 ↔
            ∃ b : LinearMap.BilinForm k V,
              b.Nondegenerate ∧ Hopf.IsInvariantForm ρ b ∧ ∀ x y, b y x = -b x y)) ∧
    ∃ (m : ℕ) (d : Fin m → ℕ) (ρ : ∀ i, H →ₐ[k] Module.End k (Fin (d i) → k)),
      (∀ i, Hopf.IsIrreducibleRep (ρ i)) ∧
      (Function.Injective fun i (h : H) => LinearMap.trace k (Fin (d i) → k) (ρ i h)) ∧
      (∀ (e : ℕ) (σ : H →ₐ[k] Module.End k (Fin e → k)),
        Hopf.IsIrreducibleRep σ → ∃ i, ∀ h : H,
          LinearMap.trace k (Fin e → k) (σ h) = LinearMap.trace k (Fin (d i) → k) (ρ i h)) ∧
      LinearMap.trace k H (HopfAlgebra.antipode k) =
        ∑ i, Hopf.frobeniusSchurIndicator 2 (ρ i) *
          LinearMap.trace k (Fin (d i) → k) (ρ i 1) := by
  obtain ⟨hS, hd⟩ := isInvolutory_and_finrank_ne_zero hk
  exact ⟨fun V _ _ ρ hρ => indicator_two_cases hS hd ρ hρ, exists_trace_antipode_eq_sum hS hd⟩

end StandardForms.FrobeniusSchur
