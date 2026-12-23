import Canon.Other.Proofs.Lemmas.Skein.Bigon.HalfTurn
import Canon.Other.Proofs.Lemmas.Skein.Splitting.Triangle.SquareAlgebra

/-!
# Injectivity of the map onto the bigon algebra

An arc of the bigon, seen as a corner arc of the triangle, has as its value an entry of one copy
of `O_q(SL(2))` acting on the tensor square, with the two signs exchanged and products reversed.
A homomorphism with these values shows that no nonzero element of `O_{q²}(SL(2))` is sent to zero
by the map that sends the four entries to the four arcs.

## Main results

* `Canon.Skein.BigonSkeinAlgebra.injective_fromEntries_of_values`
-/

noncomputable section

open Finset MulOpposite TensorProduct

namespace Canon.Skein.BigonSkeinAlgebra

open QuantumTrace

variable {R : Type*} [CommRing R] {u : Rˣ}

/-- The cup weights at the inverse parameter are those with the two signs exchanged, rescaled. -/
lemma cupWeight_inv_parameter (a b : ℤˣ) :
    cupWeight u⁻¹ a b = -(u : R) ^ 6 * cupWeight u b a := by
  have h := u.mul_inv
  rcases Int.units_eq_one_or a with rfl | rfl <;> rcases Int.units_eq_one_or b with rfl | rfl <;>
    simp [cupWeight] <;> grind

variable (u) in
/-- The transposition `O_{q⁻¹}(SL(2)) → O_q(SL(2))`, which reverses products. -/
def transposeHom : CoordinateSL2 (u⁻¹ ^ 4) →ₐ[R] (CoordinateSL2 (u ^ 4))ᵐᵒᵖ :=
  cupLift u⁻¹ (fun p q => op (standardEntry (u ^ 4) q p))
    (fun p q => by
      refine unop_injective ?_
      rw [unop_sum, sum_congr rfl fun a _ => unop_sum _ _]
      simp only [unop_smul, unop_mul, unop_op, unop_one, cupWeight_inv_parameter, mul_smul]
      rw [sum_comm]
      simp only [← smul_sum, sum_cupWeight_standardEntry_left])
    (fun p q => by
      refine unop_injective ?_
      rw [unop_sum, sum_congr rfl fun a _ => unop_sum _ _]
      simp only [unop_smul, unop_mul, unop_op, unop_one, cupWeight_inv_parameter, mul_smul]
      rw [sum_comm]
      simp only [← smul_sum, sum_cupWeight_standardEntry_right])

/-- If the arcs have as values the entries of the first copy of the tensor square, the signs
exchanged and the products reversed, the map from `O_{q²}(SL(2))` onto the arcs is injective. -/
theorem injective_fromEntries_of_values
    (f : BigonSkeinAlgebra u →ₐ[R]
      (Module.End R (CoordinateSL2 (u⁻¹ ^ 4) ⊗[R] CoordinateSL2 (u⁻¹ ^ 4)))ᵐᵒᵖ)
    (hf : ∀ ν μ, f (arc u ν μ) = op (squareLeft u⁻¹ (standardEntry (u⁻¹ ^ 4) μ ν))) :
    Function.Injective (fromEntries u) := by
  have key : ∀ z, ∃ x, squareLeft u⁻¹ x = unop (f (fromEntries u z)) ∧
      transposeHom u x = op z := fun z => by
    induction z using standardEntry_induction u with
    | scalar r =>
      exact ⟨algebraMap R _ r, by simp only [AlgHom.commutes, MulOpposite.algebraMap_apply,
        unop_op], by rw [AlgHom.commutes, MulOpposite.algebraMap_apply]⟩
    | entry p q =>
      exact ⟨standardEntry _ q p, by rw [fromEntries_standardEntry, hf, unop_op],
        cupLift_standardEntry _ _ _ _⟩
    | add x y hx hy =>
      obtain ⟨a, ha, ha'⟩ := hx
      obtain ⟨b, hb, hb'⟩ := hy
      exact ⟨a + b, by simp [ha, hb], by simp [ha', hb']⟩
    | mul x y hx hy =>
      obtain ⟨a, ha, ha'⟩ := hx
      obtain ⟨b, hb, hb'⟩ := hy
      exact ⟨b * a, by simp [ha, hb], by simp [ha', hb']⟩
  refine (injective_iff_map_eq_zero (fromEntries u)).2 fun z hz => ?_
  obtain ⟨x, hx, hx'⟩ := key z
  rw [hz, map_zero, unop_zero] at hx
  have h₁ : x ⊗ₜ[R] (1 : CoordinateSL2 (u⁻¹ ^ 4)) = 0 := by
    simpa using LinearMap.congr_fun hx (1 ⊗ₜ[R] (1 : CoordinateSL2 (u⁻¹ ^ 4)))
  have h₂ := congrArg (fun w => TensorProduct.rid R (CoordinateSL2 (u⁻¹ ^ 4))
    (CoordinateSL2.counit.toLinearMap.lTensor (CoordinateSL2 (u⁻¹ ^ 4)) w)) h₁
  simp only [LinearMap.lTensor_tmul, AlgHom.toLinearMap_apply, map_one, TensorProduct.rid_tmul,
    one_smul, map_zero] at h₂
  rw [h₂, map_zero] at hx'
  exact op_injective hx'.symm

end Canon.Skein.BigonSkeinAlgebra

end
