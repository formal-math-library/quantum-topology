/-
The theorem of Frobenius and Schur for semisimple Hopf algebras: proof.
-/
import Canon.RingTheory.HopfAlgebra.KashinaSommerhauserZhu.Statements
import Canon.Lemmas.RefHopf.FiniteDimensional
import Canon.Lemmas.StandardForms.FrobeniusSchur.Indicator

/-!
# The Frobenius–Schur trichotomy: proof

* `Hopf.frobeniusSchur_trichotomy_proved`: the three values of the second indicator of a simple
  module single out the three cases.
-/

namespace Hopf

/-- A simple module is not self-dual, orthogonal or symplectic, exclusively, and its second
indicator is then `0`, `1` or `-1`.

Route: Larson–Radford is `Hopf.isInvolutory_of_isSemisimpleRing`, after finite dimension by
`Hopf.finiteDimensional_of_isSemisimpleRing`. Departure: in place of Albert's theorem on
involutions of matrix algebras, the flip acts on the line of invariant forms by the indicator
(`StandardForms.FrobeniusSchur.indicator_two_cases`). -/
theorem frobeniusSchur_trichotomy_proved {K H V : Type*} [Field K] [IsAlgClosed K] [CharZero K]
    [Ring H] [HopfAlgebra K H] [IsSemisimpleRing H] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (ρ : H →ₐ[K] Module.End K V) (hρ : IsIrreducibleRep ρ) :
    let a := ¬ ∃ e : V ≃ₗ[K] Module.Dual K V, IsRepHom ρ (dualRep ρ) e.toLinearMap
    let b := ∃ B : V →ₗ[K] V →ₗ[K] K,
      Function.Bijective B ∧ IsInvariantForm ρ B ∧ ∀ x y, B y x = B x y
    let c := ∃ B : V →ₗ[K] V →ₗ[K] K,
      Function.Bijective B ∧ IsInvariantForm ρ B ∧ ∀ x y, B y x = -B x y
    ((a ∨ b ∨ c) ∧ ¬ (a ∧ b) ∧ ¬ (a ∧ c) ∧ ¬ (b ∧ c)) ∧
      (a → frobeniusSchurIndicator 2 ρ = 0) ∧ (b → frobeniusSchurIndicator 2 ρ = 1) ∧
        (c → frobeniusSchurIndicator 2 ρ = -1) := by
  intro a b c
  have hH := finiteDimensional_of_isSemisimpleRing K H
  have : Nontrivial H := nontrivial_of_ne 1 0 (one_ne_zero_of_hopfAlgebra K H)
  have hd : (Module.finrank K H : K) ≠ 0 := Nat.cast_ne_zero.2 Module.finrank_pos.ne'
  obtain ⟨-, hmem, h0, h1, hm1⟩ :=
    StandardForms.FrobeniusSchur.indicator_two_cases (isInvolutory_of_isSemisimpleRing K H) hd
      ρ hρ
  -- a bijective form is nondegenerate, and a nondegenerate one is bijective
  have hbij : ∀ B : V →ₗ[K] V →ₗ[K] K, Function.Bijective B →
      LinearMap.BilinForm.Nondegenerate B := fun B hB => nondegenerate_of_bijective hB
  have hnd : ∀ B : LinearMap.BilinForm K V, B.Nondegenerate → IsInvariantForm ρ B →
      Function.Bijective B := fun B hB hi =>
    hρ.bijective_of_isRepHom (isRepHom_dualRep_iff_invariant.2 hi) <| by
      rintro rfl
      have := hρ.1
      obtain ⟨v, hv⟩ := exists_ne (0 : V)
      exact hv (hB.1 v fun w => rfl)
  have ha : a → frobeniusSchurIndicator 2 ρ = 0 := fun h => by
    by_contra hne
    exact h (h0.1 hne)
  have hb : b → frobeniusSchurIndicator 2 ρ = 1 := fun ⟨B, hB, hi, hs⟩ =>
    h1.2 ⟨B, hbij B hB, hi, hs⟩
  have hc : c → frobeniusSchurIndicator 2 ρ = -1 := fun ⟨B, hB, hi, hs⟩ =>
    hm1.2 ⟨B, hbij B hB, hi, hs⟩
  refine ⟨⟨?_, fun h => one_ne_zero ((hb h.2).symm.trans (ha h.1)),
    fun h => (neg_ne_zero.2 one_ne_zero) ((hc h.2).symm.trans (ha h.1)),
    fun h => ?_⟩, ha, hb, hc⟩
  · rcases hmem with e | e | e
    · exact Or.inl fun he => h0.2 he e
    · obtain ⟨B, hB, hi, hs⟩ := h1.1 e
      exact Or.inr (Or.inl ⟨B, hnd B hB hi, hi, hs⟩)
    · obtain ⟨B, hB, hi, hs⟩ := hm1.1 e
      exact Or.inr (Or.inr ⟨B, hnd B hB hi, hi, hs⟩)
  · have e : (1 : K) = -1 := (hb h.1).symm.trans (hc h.2)
    exact two_ne_zero (α := K) (by linear_combination e)

end Hopf
