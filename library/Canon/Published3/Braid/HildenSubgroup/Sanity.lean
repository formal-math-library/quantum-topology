import Canon.Braid.Perm
import Canon.Lemmas.Links3.Braid.HildenPlat
import Canon.Published3.Braid.FourStrandsToSL
import Canon.Published3.Braid.HildenSubgroup

/-!
# Tests of the subgroup that preserves plat closures

Braids that differ by factors of the subgroup have the same plat closures.  The permutation of a
braid of the subgroup carries neighbouring pairs of ends to neighbouring pairs.  On two strands all
braids belong to the subgroup.  On four strands the full twist of the middle strands, which closes
to the Hopf link, has a suitable permutation but does not belong to it.
-/

namespace Published3.Braid.HildenSubgroupTests

open _root_.Braid BraidGroup
open scoped Manifold MatrixGroups

variable {n : ℕ}

/-- Factors of the subgroup on the left and on the right do not change the plat closures. -/
theorem isPlatClosure_mul_mul {g h β : BraidGroup (2 * n)} (hg : g ∈ hildenSubgroup n)
    (hh : h ∈ hildenSubgroup n) {k : ℕ}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k} :
    IsPlatClosure (g * β * h) L ↔ IsPlatClosure β L :=
  isPlatClosure_mul_mul_iff hg hh

theorem val_adjSwap (k : Fin (n - 1)) (i : Fin n) : (adjSwap n k i : ℕ) =
    if (i : ℕ) = k then k.val + 1 else if (i : ℕ) = k + 1 then k.val else i := by
  simp only [adjSwap, Equiv.swap_apply_def, Fin.ext_iff]
  split_ifs <;> rfl

/-- Ends that form a pair are carried to ends that form a pair. -/
theorem toPerm_pairs {g : BraidGroup (2 * n)} (hg : g ∈ hildenSubgroup n) (i j : Fin (2 * n)) :
    (toPerm _ g i : ℕ) / 2 = (toPerm _ g j : ℕ) / 2 ↔ (i : ℕ) / 2 = (j : ℕ) / 2 := by
  induction hg using Subgroup.closure_induction generalizing i j with
  | mem g hg =>
    obtain (⟨h, rfl⟩ | ⟨h, rfl⟩) | ⟨k, h, rfl⟩ := hg
    · simp only [toPerm, lift_σ, val_adjSwap]
      split_ifs <;> lia
    · have h1 (i : Fin (2 * n)) : (toPerm _ (σ ⟨1, h⟩ * σ ⟨0, by lia⟩ ^ 2 * σ ⟨1, h⟩) i : ℕ) = i := by
        simp only [toPerm, map_mul, lift_σ, sq, Equiv.Perm.mul_apply, val_adjSwap]
        split_ifs <;> lia
      rw [h1, h1]
    · have h1 (i : Fin (2 * n)) : (toPerm _ (σ ⟨2 * k + 1, by lia⟩ * σ ⟨2 * k, by lia⟩ *
          σ ⟨2 * k + 2, h⟩ * σ ⟨2 * k + 1, by lia⟩) i : ℕ) =
          if (i : ℕ) / 2 = k then i.val + 2 else if (i : ℕ) / 2 = k + 1 then i.val - 2 else i := by
        simp only [toPerm, map_mul, lift_σ, Equiv.Perm.mul_apply]
        have a := val_adjSwap ⟨2 * k + 1, by lia⟩ i
        generalize adjSwap (2 * n) ⟨2 * k + 1, by lia⟩ i = x at a ⊢
        have b := val_adjSwap ⟨2 * k + 2, h⟩ x
        generalize adjSwap (2 * n) ⟨2 * k + 2, h⟩ x = y at b ⊢
        have c := val_adjSwap ⟨2 * k, by lia⟩ y
        generalize adjSwap (2 * n) ⟨2 * k, by lia⟩ y = z at c ⊢
        rw [val_adjSwap]
        dsimp only at a b c ⊢
        split_ifs at a <;> lia
      rw [h1, h1]
      lia
  | one => simp
  | mul x y _ _ hx hy => rw [map_mul, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hx, hy]
  | inv x _ hx =>
    rw [← hx, map_inv, Equiv.Perm.inv_def, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- All braids on two strands belong to the subgroup. -/
theorem hildenSubgroup_one : hildenSubgroup 1 = ⊤ := by
  rw [eq_top_iff, ← closure_range_σ, Subgroup.closure_le]
  rintro _ ⟨i, rfl⟩
  exact Subgroup.subset_closure (.inl (.inl ⟨by decide, congrArg σ (Fin.ext (by lia))⟩))

/-- On four strands the matrices of the braids of the subgroup are upper triangular. -/
theorem fourStrandsToSL_mem {g : BraidGroup 4} (hg : g ∈ hildenSubgroup 2) :
    (fourStrandsToSL g) 1 0 = 0 := by
  induction hg using Subgroup.closure_induction with
  | mem g hg =>
    obtain (⟨h, rfl⟩ | ⟨h, rfl⟩) | ⟨k, h, rfl⟩ := hg
    · simp [fourStrandsToSL]
    · rw [map_mul, map_mul, map_pow, fourStrandsToSL, lift_σ, lift_σ]
      decide +revert
    · obtain rfl : k = 0 := by lia
      simp only [fourStrandsToSL, map_mul, lift_σ]
      decide +revert
  | one => simp
  | mul x y _ _ hx hy => simp [Matrix.mul_apply, hx, hy]
  | inv x _ hx => simp [Matrix.SpecialLinearGroup.SL2_inv_expl, hx]

/-- The full twist of the two middle strands, which closes to the Hopf link, does not belong to the
subgroup. -/
theorem sq_notMem_hildenSubgroup : (σ 1 ^ 2 : BraidGroup 4) ∉ hildenSubgroup 2 := by
  intro h
  have h1 := fourStrandsToSL_mem h
  rw [map_pow, fourStrandsToSL, lift_σ] at h1
  revert h1
  decide

end Published3.Braid.HildenSubgroupTests
