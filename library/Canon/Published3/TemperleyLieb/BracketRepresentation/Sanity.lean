import Canon.Lemmas.Links3.TemperleyLieb.BracketRepresentation
import Canon.Published3.TemperleyLieb.BracketRepresentation
import Mathlib.Data.ZMod.Basic

/-!
# Tests for the bracket representation

The matrix of a crossing of two strands; a crossing is resolved into two vertical strands and a cap
followed by a cup; the skein relation; a crossing at a cap is a curl.
-/

namespace Published3.TemperleyLieb.BracketRepresentationSanity

open TemperleyLiebB

variable {R : Type*} [CommRing R] (A : Rˣ) {n : ℕ}

/-- The crossing of two strands in coordinates: equal letters are multiplied by `A`, and on
`v₀ ⊗ v₁` and `v₁ ⊗ v₀` the matrix has the rows `0, A⁻¹` and `A⁻¹, A - A⁻³`. -/
theorem two_strands (f : (Fin 2 → Fin 2) → R) :
    bracketRep A 2 (BraidGroup.sigma 0) f ![0, 0] = A * f ![0, 0] ∧
      bracketRep A 2 (BraidGroup.sigma 0) f ![1, 1] = A * f ![1, 1] ∧
      bracketRep A 2 (BraidGroup.sigma 0) f ![0, 1] = ((A⁻¹ : Rˣ) : R) * f ![1, 0] ∧
      bracketRep A 2 (BraidGroup.sigma 0) f ![1, 0] =
        ((A⁻¹ : Rˣ) : R) * f ![0, 1] + (A - ((A⁻¹ : Rˣ) : R) ^ 3) * f ![1, 0] := by
  have h : ∀ s, bracketRep A 2 (BraidGroup.sigma 0) f s = A * f s + ((A⁻¹ : Rˣ) : R) *
      if s 0 = s 1 then 0 else (if s 0 = 0 then -(A : R) ^ 2 else -((A⁻¹ : Rˣ) : R) ^ 2) * f s +
        f (s ∘ Equiv.swap 0 1) := fun s => by
    rw [bracketRep_sigma]
    exact congrArg (fun x => (A : R) * f s + ((A⁻¹ : Rˣ) : R) * x)
      (cupCapOp_apply_eq (A ^ 2) (by decide) f s)
  have h1 : (![0, 1] : Fin 2 → Fin 2) ∘ Equiv.swap 0 1 = ![1, 0] := by decide
  have h2 : (![1, 0] : Fin 2 → Fin 2) ∘ Equiv.swap 0 1 = ![0, 1] := by decide
  refine ⟨by simp [h], by simp [h], ?_, ?_⟩
  · rw [h, h1]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, zero_ne_one, if_false, if_true]
    linear_combination -(A : R) * f ![0, 1] * A.inv_mul
  · rw [h, h2]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_ne_zero, if_false]
    ring

/-- The crossing for `A = 3` in the field with seven elements: `v₀ ⊗ v₀` goes to `3 v₀ ⊗ v₀`. -/
theorem equal_letters :
    bracketRep (⟨3, 5, by decide, by decide⟩ : (ZMod 7)ˣ) 2 (BraidGroup.sigma 0)
      (Pi.single ![0, 0] 1) ![0, 0] = 3 :=
  (two_strands _ _).1.trans (by simp)

/-- The crossing for `A = 3` in the field with seven elements: `v₁ ⊗ v₀` has the coefficient `5` in
the image of `v₀ ⊗ v₁`. -/
theorem different_letters :
    bracketRep (⟨3, 5, by decide, by decide⟩ : (ZMod 7)ˣ) 2 (BraidGroup.sigma 0)
      (Pi.single ![0, 1] 1) ![1, 0] = 5 :=
  (two_strands _ _).2.2.2.trans (by simp)

/-- A crossing is `A` times two vertical strands plus `A⁻¹` times a cap followed by a cup. -/
theorem crossing (i : Fin (n - 1)) :
    bracketRep A n (BraidGroup.sigma i) = (A : R) • 1 + ((A⁻¹ : Rˣ) : R) •
      Matrix.toLin' (tensorMatrix (quantumForm (-A ^ 2))
        (Diagram.cupCap (n := n) i (Nat.add_lt_of_lt_sub i.isLt))) := by
  rw [bracketRep_sigma, ← tlTensorAction_e, Export.tlTensorAction, TemperleyLieb.Model.lift_e]

/-- The skein relation of a crossing, its mirror image and two vertical strands. -/
theorem skein (i : Fin (n - 1)) :
    (A : R) • bracketRep A n (BraidGroup.sigma i) -
      ((A⁻¹ : Rˣ) : R) • bracketRep A n (BraidGroup.sigma i)⁻¹ =
        ((A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) • 1 := by
  rw [bracketRep_sigma, bracketRep_sigma_inv]
  simp only [smul_add, smul_smul, Units.mul_inv, Units.inv_mul]
  module

/-- A cap after a crossing of its two strands is a curl, and gives `-A⁻³` times the cap. -/
theorem curl (i : Fin (n - 1)) :
    Export.tlTensorAction (A ^ 2) n (TemperleyLieb.e R _ n i) *
      bracketRep A n (BraidGroup.sigma i) =
        (-((A⁻¹ : Rˣ) : R) ^ 3) • Export.tlTensorAction (A ^ 2) n (TemperleyLieb.e R _ n i) := by
  have h : Export.tlTensorAction (A ^ 2) n (TemperleyLieb.e R _ n i) =
      Export.cupCapOp (A ^ 2) (Export.leftPos i) (Export.rightPos i) :=
    TemperleyLieb.Model.lift_e ..
  have h1 : Export.leftPos i ≠ Export.rightPos i := by simp [Fin.ext_iff, Export.leftPos,
    Export.rightPos]
  have h2 : ((A ^ 2 : Rˣ) : R) = (A : R) ^ 2 := rfl
  have h3 : (((A ^ 2)⁻¹ : Rˣ) : R) = ((A⁻¹ : Rˣ) : R) ^ 2 := rfl
  rw [h, bracketRep_sigma, mul_add, mul_smul_comm, mul_smul_comm, mul_one,
    Export.cupCapOp_sq _ h1, smul_smul, ← add_smul, h2, h3]
  congr 1
  linear_combination -(A : R) * A.inv_mul

end Published3.TemperleyLieb.BracketRepresentationSanity
