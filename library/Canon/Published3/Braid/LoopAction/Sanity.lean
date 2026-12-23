import Canon.Published3.Braid.LoopAction
import Canon.Braid.ArtinRepresentation
import Canon.Lemmas.Braid.Combing.Basic
import Mathlib.Tactic

/-!
# Tests of the action of the braid group on the loops of an extra strand

The values on the free generators, the order in which a product acts, the fixed product of all
free generators, faithfulness, and the comparison with Artin's representation.
-/

namespace Published3.Braid.LoopActionSanity

open _root_.Braid BraidGroup

open FreeGroup (of)

variable {n : ℕ}

/-- The generator `σ i` sends `x_i` to `x_{i+1}`. -/
theorem loopAction_left (i : Fin (n - 1)) :
    loopAction n (σ i) (of ⟨i.val, by omega⟩) = of ⟨i.val + 1, by omega⟩ := by
  rw [loopAction, artin_σ, Combing.swapAut_of (by simp), Combing.swapFun_left]

/-- The generator `σ i` sends `x_{i+1}` to `x_{i+1}⁻¹ x_i x_{i+1}`. -/
theorem loopAction_right (i : Fin (n - 1)) :
    loopAction n (σ i) (of ⟨i.val + 1, by omega⟩) =
      (of ⟨i.val + 1, by omega⟩)⁻¹ * of ⟨i.val, by omega⟩ * of ⟨i.val + 1, by omega⟩ := by
  rw [loopAction, artin_σ, Combing.swapAut_of (by simp), Combing.swapFun_right (by simp)]

/-- The generator `σ i` fixes the other free generators. -/
theorem loopAction_of_ne (i : Fin (n - 1)) (j : Fin n) (h₁ : j.val ≠ i.val)
    (h₂ : j.val ≠ i.val + 1) : loopAction n (σ i) (of j) = of j := by
  rw [loopAction, artin_σ, Combing.swapAut_of (by simp),
    Combing.swapFun_of_ne (by simpa [Fin.ext_iff]) (by simpa [Fin.ext_iff])]

/-- On three strands the product `σ 0 * σ 1` sends `x_1` to `x_2`: the right factor acts first. -/
theorem loopAction_mul : loopAction 3 (σ 0 * σ 1) (of 1) = of 2 := by
  have h1 : loopAction 3 (σ 1) (of 1) = of 2 := loopAction_left (n := 3) 1
  have h2 : loopAction 3 (σ 0) (of 2) = of 2 :=
    loopAction_of_ne (n := 3) 0 2 (by decide) (by decide)
  rw [map_mul, MulAut.mul_apply, h1, h2]

/-- A generator acts by the inverse of its image under Artin's representation. -/
theorem loopAction_σ_eq_inv (i : Fin (n - 1)) :
    loopAction n (σ i) = (artinRepresentation n (σ i))⁻¹ := by
  have h (x : FreeGroup (Fin n)) : artinRepresentation n (σ i) x =
      FreeGroup.artinHom ⟨i.val, by omega⟩ ⟨i.val + 1, by omega⟩ x := by
    rw [artinRepresentation, lift_σ]
    rfl
  refine eq_inv_of_mul_eq_one_left (Combing.mulAut_ext fun j => ?_)
  rw [MulAut.mul_apply, MulAut.one_apply, h, FreeGroup.artinHom, FreeGroup.lift_apply_of,
    FreeGroup.artinFun]
  split_ifs with h₁ h₂
  · subst h₁
    rw [map_mul, map_mul, map_inv, loopAction_left, loopAction_right]
    group
  · subst h₂
    exact loopAction_left i
  · exact loopAction_of_ne i j (fun h => h₁ (Fin.ext h)) (fun h => h₂ (Fin.ext h))

/-- Every braid fixes the loop around all punctures, the product of all free generators; here on
three strands. -/
theorem loopAction_product (β : BraidGroup 3) :
    loopAction 3 β (of 0 * of 1 * of 2) = of 0 * of 1 * of 2 := by
  have hβ : β ∈ Subgroup.closure (Set.range (σ : Fin (3 - 1) → BraidGroup 3)) := by
    rw [closure_range_σ]; trivial
  induction hβ using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    rcases (by decide : ∀ i : Fin 2, i = 0 ∨ i = 1) i with rfl | rfl
    · have h0 : loopAction 3 (σ 0) (of 0) = of 1 := loopAction_left (n := 3) 0
      have h1 : loopAction 3 (σ 0) (of 1) = (of 1)⁻¹ * of 0 * of 1 := loopAction_right (n := 3) 0
      have h2 : loopAction 3 (σ 0) (of 2) = of 2 :=
        loopAction_of_ne (n := 3) 0 2 (by decide) (by decide)
      rw [map_mul, map_mul, h0, h1, h2]
      group
    · have h0 : loopAction 3 (σ 1) (of 0) = of 0 :=
        loopAction_of_ne (n := 3) 1 0 (by decide) (by decide)
      have h1 : loopAction 3 (σ 1) (of 1) = of 2 := loopAction_left (n := 3) 1
      have h2 : loopAction 3 (σ 1) (of 2) = (of 2)⁻¹ * of 1 * of 2 := loopAction_right (n := 3) 1
      rw [map_mul, map_mul, h0, h1, h2]
      group
  | one => rw [map_one, MulAut.one_apply]
  | mul x y _ _ hx hy => rw [map_mul (loopAction 3), MulAut.mul_apply, hy, hx]
  | inv x _ hx => rw [map_inv, MulAut.inv_apply, MulEquiv.symm_apply_eq, hx]

/-- The action is faithful. -/
theorem loopAction_injective (n : ℕ) : Function.Injective (loopAction n) :=
  artin_injective n

end Published3.Braid.LoopActionSanity
