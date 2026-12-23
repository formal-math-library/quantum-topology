/-
Tests for the shift of the spectral parameter.
-/
import Canon.Lemmas.Links2.QCharacter.SpectralShift
import Canon.Published2.QCharacter.SpectralShift

/-!
# Tests for the shift of the spectral parameter

The values on the variables `Y_{i,a}` and on the monomials `A_{i,a}`, the composition of two shifts,
and the q-character of a module whose spectral parameter is shifted.
-/

namespace Published2.QCharacter.SpectralShiftSanity

open QuantumGroup QuantumGroup.QuantumAffine

variable {I : Type} {C : CartanDatum I} {q : ℂˣ}

/-- Value. The variable `Y_{i,a}` goes to `Y_{i,a t}`. -/
theorem spectralShift_variable (t : ℂˣ) (i : I) (a : ℂˣ) :
    spectralShift I t (AddMonoidAlgebra.single (Finsupp.single (i, a) 1) 1) =
      AddMonoidAlgebra.single (Finsupp.single (i, a * t) 1) 1 := by
  rw [spectralShift_single, translatePoints_single]

/-- Value. The monomial `A_{i,a}` goes to `A_{i,a t}`. -/
theorem spectralShift_aExponent [Fintype I] [DecidableEq I] (t : ℂˣ) (i : I) (a : ℂˣ) :
    spectralShift I t (AddMonoidAlgebra.single (aExponent C q i a) 1) =
      AddMonoidAlgebra.single (aExponent C q i (a * t)) 1 := by
  rw [spectralShift_single, translatePoints_aExponent]

/-- Property. The shifts are an action of the group of complex units. -/
theorem spectralShift_mul (s t : ℂˣ) (P : QCharacterRing I) :
    spectralShift I (s * t) P = spectralShift I s (spectralShift I t P) ∧ spectralShift I 1 P = P := by
  induction P using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add P Q hP hQ => exact ⟨by rw [map_add, hP.1, hQ.1, map_add, map_add], by rw [map_add, hP.2, hQ.2]⟩
  | single m n =>
    simp only [spectralShift_single]
    constructor
    · congr 1
      suffices translatePoints (I := I) (s * t) = (translatePoints s).comp (translatePoints t) from
        DFunLike.congr_fun this m
      exact Finsupp.addHom_ext fun x n => by simp [mul_comm s, mul_assoc]
    · congr 1
      suffices translatePoints (I := I) 1 = AddMonoidHom.id _ from DFunLike.congr_fun this m
      exact Finsupp.addHom_ext fun x n => by simp

/-- Property. If `φ^±_{i,n}` acts on `W` as `t ^ n` times the operator `φ^±_{i,n}` of `V`, as on the
pull-back `W = V(t)`, then the q-character of `W` is the one of `V` shifted by `t`. -/
theorem qCharacter_shift {V W : Type*} [AddCommGroup V] [Module ℂ V] [Module (QuantumAffine C q) V]
    [IsScalarTower ℂ (QuantumAffine C q) V] [AddCommGroup W] [Module ℂ W]
    [Module (QuantumAffine C q) W] [IsScalarTower ℂ (QuantumAffine C q) W] {t : ℂˣ} (e : V ≃ₗ[ℂ] W)
    (he : ∀ s i n v, phi C q s i n • e v = ((t ^ n : ℂˣ) : ℂ) • e (phi C q s i n • v)) :
    qCharacter C q W = spectralShift I t (qCharacter C q V) :=
  qCharacter_eq_spectralShift e he

end Published2.QCharacter.SpectralShiftSanity
