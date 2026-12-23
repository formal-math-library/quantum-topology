import Canon.Braid.ArtinRepresentation
import Canon.Lemmas.Braid.ArtinEndomorphism
import Canon.Published3.Braid.CyclicProductAction
import Canon.Published3.Braid.HurwitzAction
import Mathlib.Tactic

/-!
# Tests of the braid action on free products of cyclic groups

The action is the quotient of Artin's representation, with which it agrees for `k = 0`. On tuples of
elements with trivial `k`-th powers it is the Hurwitz action. Two strands and involutions.
-/

namespace Published3.CyclicProductActionSanity

open CyclicProduct Braid

variable {k n : ℕ}

/-- The generator `σ i` acts as the Hurwitz move of the factors `i` and `i + 1`. -/
theorem braidAction_σ (i : Fin (n - 1)) :
    braidAction n k (BraidGroup.σ i) = twist ⟨i, by omega⟩ ⟨i + 1, by omega⟩ :=
  BraidGroup.lift_σ _ _ _ i

/-- The action is induced by Artin's representation, along the homomorphism from the free group with
`x_j ↦ x_j`. -/
theorem lift_artinRepresentation (β : BraidGroup n) (x : FreeGroup (Fin n)) :
    FreeGroup.lift (gen : Fin n → CyclicProduct (Fin n) k) (artinRepresentation n β x) =
      braidAction n k β (FreeGroup.lift gen x) := by
  have hβ : β ∈ Subgroup.closure (Set.range (BraidGroup.σ : Fin (n - 1) → BraidGroup n)) :=
    BraidGroup.closure_range_σ n ▸ Subgroup.mem_top β
  induction hβ using Subgroup.closure_induction generalizing x with
  | mem β hβ =>
    obtain ⟨i, rfl⟩ := hβ
    refine DFunLike.congr_fun (f := (FreeGroup.lift gen).comp
      (artinRepresentation n (BraidGroup.σ i)).toMonoidHom) (g := (braidAction n k
        (BraidGroup.σ i)).toMonoidHom.comp (FreeGroup.lift gen)) (FreeGroup.ext_hom _ _ fun j => ?_) x
    have hne : (⟨i, by omega⟩ : Fin n) ≠ ⟨i + 1, by omega⟩ := Fin.ne_of_val_ne (by simp)
    rw [MonoidHom.comp_apply, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
      MulEquiv.coe_toMonoidHom, artinRepresentation, BraidGroup.lift_σ, FreeGroup.artinEquiv_apply,
      braidAction_σ, FreeGroup.lift_apply_of]
    rcases eq_or_ne j ⟨i, by omega⟩ with rfl | h₁
    · rw [FreeGroup.artinHom_of_left, twist_gen_left]
      simp
    rcases eq_or_ne j ⟨i + 1, by omega⟩ with rfl | h₂
    · rw [FreeGroup.artinHom_of_right hne, twist_gen_right, FreeGroup.lift_apply_of]
    · rw [FreeGroup.artinHom_of_ne h₁ h₂, twist_gen_of_ne h₁ h₂, FreeGroup.lift_apply_of]
  | one => simp
  | mul β γ _ _ hβ hγ => rw [map_mul, map_mul, MulAut.mul_apply, MulAut.mul_apply, hβ, hγ]
  | inv β _ hβ =>
    rw [map_inv, map_inv, MulAut.inv_apply, MulAut.inv_apply, MulEquiv.eq_symm_apply, ← hβ,
      MulEquiv.apply_symm_apply]

/-- For `k = 0` the free product is the free group and the action is Artin's, which is faithful. -/
theorem braidAction_zero_injective (n : ℕ) : Function.Injective (braidAction n 0) := by
  set f : CyclicProduct (Fin n) 0 →* FreeGroup (Fin n) :=
    lift FreeGroup.of (fun _ => pow_zero _) with hf
  have h0 : f.comp (FreeGroup.lift gen) = MonoidHom.id _ := FreeGroup.ext_hom _ _ fun a => by
    rw [MonoidHom.comp_apply, FreeGroup.lift_apply_of, hf, lift_gen, MonoidHom.id_apply]
  have h1 (x : FreeGroup (Fin n)) : f (FreeGroup.lift gen x) = x := DFunLike.congr_fun h0 x
  intro β γ h
  refine artinRepresentation_injective (ρ := artinRepresentation n)
    (fun i x => by rw [artinRepresentation, BraidGroup.lift_σ]; rfl) (MulEquiv.ext fun x => ?_)
  rw [← h1 (artinRepresentation n β x), lift_artinRepresentation, h, ← lift_artinRepresentation, h1]

/-- A homomorphism to a group is a tuple of elements with trivial `k`-th powers. On these tuples a
generator of the braid group makes the Hurwitz move. -/
theorem hom_braidAction_σ {G : Type*} [Group G] (f : CyclicProduct (Fin n) k →* G)
    (i : Fin (n - 1)) :
    (fun j => f (braidAction n k (BraidGroup.σ i) (gen j))) =
      hurwitzMove (Quandle.Conj G) i fun j => f (gen j) := by
  funext j
  rw [braidAction_σ]
  rcases eq_or_ne j ⟨i, by omega⟩ with rfl | h₁
  · rw [twist_gen_left]
    simp [hurwitzMove]
  rcases eq_or_ne j ⟨i + 1, by omega⟩ with rfl | h₂
  · rw [twist_gen_right]
    simp [hurwitzMove]
  · rw [twist_gen_of_ne h₁ h₂]
    simp [hurwitzMove, Fin.ext_iff.not.1 h₁, Fin.ext_iff.not.1 h₂]

/-- Three strands: `σ 0` sends `x_0, x_1, x_2` to `x_0 x_1 x_0⁻¹, x_0, x_2`. -/
theorem braidAction_three :
    braidAction 3 k (BraidGroup.σ 0) (gen 0) = gen 0 * gen 1 * (gen 0)⁻¹ ∧
      braidAction 3 k (BraidGroup.σ 0) (gen 1) = gen 0 ∧
      braidAction 3 k (BraidGroup.σ 0) (gen 2) = gen 2 := by
  rw [braidAction_σ]
  exact ⟨twist_gen_left _ _, twist_gen_right _ _, twist_gen_of_ne (by decide) (by decide)⟩

/-- The square of the generator on two strands is not trivial for involutions: it moves `x_1`. -/
theorem braidAction_two_ne : braidAction 2 2 (BraidGroup.σ 0 ^ 2) (gen 1) ≠ gen 1 := by
  have h1 : braidAction 2 2 (BraidGroup.σ 0 ^ 2) (gen 1) = gen 0 * gen 1 * (gen 0)⁻¹ := by
    rw [map_pow, sq, MulAut.mul_apply, braidAction_σ]
    exact (congrArg _ (twist_gen_right _ _)).trans (twist_gen_left _ _)
  intro h
  have h2 := congrArg (lift (![Equiv.swap 0 1, Equiv.swap 1 2] : Fin 2 → Equiv.Perm (Fin 3))
    (by decide)) (h1.symm.trans h)
  rw [map_mul, map_mul, map_inv, lift_gen, lift_gen] at h2
  revert h2
  decide

end Published3.CyclicProductActionSanity
