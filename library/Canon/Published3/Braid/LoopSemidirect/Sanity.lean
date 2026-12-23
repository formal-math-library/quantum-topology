import Canon.Published3.Braid.LoopExtension.Sanity
import Canon.Published3.Braid.LoopSemidirect

/-!
# Tests of the semidirect product of a free group and a braid group

The semidirect product is isomorphic to the group of the braids on one strand more that fix the
first end; without other strands it is trivial. In it a crossing carries a loop to the next one, and
the relation of the annular braid group holds.
-/

namespace Published3.Braid.LoopSemidirectSanity

open _root_.Braid BraidGroup SemidirectProduct

open FreeGroup (of)

/-- The semidirect product is isomorphic to the group of the braids on the strands `0, …, n` whose
permutation fixes `0`; the free generator `x_j` becomes the pure braid in which the strand `0` runs
once around the strand `j + 1`. -/
theorem exists_mulEquiv (n : ℕ) :
    ∃ e : LoopExtension n ≃* (MulAction.stabilizer (Equiv.Perm (Fin (n + 1)))
        (0 : Fin (n + 1))).comap (toPerm (n + 1)),
      ∀ j, (e (inl (of j)) : BraidGroup (n + 1)) = PureBraidGroup.A 0 j.succ :=
  ⟨LoopExtensionSanity.equivFixingFirst n, LoopExtensionSanity.toBraid_of⟩

/-- If there is no strand but the extra one, the group is trivial. -/
theorem subsingleton_zero : Subsingleton (LoopExtension 0) := by
  have h0 : IsEmpty (Fin (0 - 1)) := Fin.isEmpty
  have h : Subsingleton (BraidGroup 0) := subsingleton_of_forall_eq 1 fun β => by
    have h1 : β ∈ Subgroup.closure (Set.range (σ (n := 0))) := by
      rw [closure_range_σ]
      exact Subgroup.mem_top β
    rwa [Set.range_eq_empty, Subgroup.closure_empty, Subgroup.mem_bot] at h1
  exact ⟨fun x y => SemidirectProduct.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)⟩

/-- The crossing `σ 0` carries the loop `x_0` to the loop `x_1`. -/
theorem crossing_loop :
    (inr (σ 0) * inl (of 0) : LoopExtension 2) = inl (of 1) * inr (σ 0) := by
  have h : loopAction 2 (σ 0) (of 0) = of 1 := by
    rw [loopAction, artin_σ, Combing.swapAut_of (by simp)]
    exact Combing.swapFun_left 0 1
  rw [← h, inl_aut, map_inv, inv_mul_cancel_right]

/-- The relation of the annular braid group between the loop `t = x_0` and the first crossing
`s = σ 0` of the other strands: `t s t s = s t s t`. -/
theorem annular_relation :
    (inl (of 0) * inr (σ 0) * inl (of 0) * inr (σ 0) : LoopExtension 2) =
      inr (σ 0) * inl (of 0) * inr (σ 0) * inl (of 0) := by
  have h0 : loopAction 2 (σ 0) (of 0) = of 1 := by
    rw [loopAction, artin_σ, Combing.swapAut_of (by simp)]
    exact Combing.swapFun_left 0 1
  have h1 : loopAction 2 (σ 0) (of 1) = (of 1)⁻¹ * of 0 * of 1 := by
    rw [loopAction, artin_σ, Combing.swapAut_of (by simp)]
    exact Combing.swapFun_right (a := 0) (b := 1) (by decide)
  have h (x : FreeGroup (Fin 2)) :
      (inr (σ 0) * inl x : LoopExtension 2) = inl (loopAction 2 (σ 0) x) * inr (σ 0) := by
    rw [inl_aut, map_inv, inv_mul_cancel_right]
  calc (inl (of 0) * inr (σ 0) * inl (of 0) * inr (σ 0) : LoopExtension 2)
      = inl (of 0 * of 1) * inr (σ 0) * inr (σ 0) := by
        rw [mul_assoc (inl (of 0)), h, h0, ← mul_assoc, ← map_mul]
    _ = inr (σ 0) * inl (of 0) * inr (σ 0) * inl (of 0) := by
        rw [mul_assoc _ (inr (σ 0)) (inl (of 0)), h, h0, ← mul_assoc,
          mul_assoc (inl (of 1)) (inr (σ 0)) (inl (of 1)), h, h1, ← mul_assoc, ← map_mul,
          show (of 1 * ((of 1)⁻¹ * of 0 * of 1) : FreeGroup (Fin 2)) = of 0 * of 1 by group]

end Published3.Braid.LoopSemidirectSanity
