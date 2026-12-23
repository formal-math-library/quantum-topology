import Canon.Lemmas.Braid.PureGenerators
import Canon.Published2.Braid.StrandLoops
import Canon.Published2.PureBraid.Loops

/-!
# Tests for the loops of one strand

* `strandLoops_of_lt`, `strandLoops_of_ge`: the letters belong to the other strands, in their order.
* `strandLoops_last`: for the last strand this is `Published2.PureBraid.lastStrandHom`.
* `σ_mul_strandLoops`: when a strand changes places with its neighbour, its loops become the loops
  of the new place.
* `strandLoops_injective`: the full twists of one strand with the others are free generators.
* `normal_range_strandLoops`: they generate a normal subgroup of the pure braid group.
* `exponentSum_strandLoops`: each letter counts for two crossings.
* `strandLoops_one`: with two strands, the square of the generator.
-/

namespace Published2.Braid.StrandLoopsSanity

open _root_.Braid BraidGroup PureBraidGroup

variable {n : ℕ}

/-- The letter `k` belongs to the strand `k` for a strand on the left. -/
theorem strandLoops_of_lt {i : Fin (n + 1)} {k : Fin n} (h : k.castSucc < i) :
    (strandLoops i (.of k) : BraidGroup (n + 1)) = A k.castSucc i := by
  rw [strandLoops, FreeGroup.lift_apply_of, Subtype.coe_mk, Fin.succAbove_of_castSucc_lt _ _ h,
    A_symm]

/-- The letter `k` belongs to the strand `k + 1` for a strand on the right. -/
theorem strandLoops_of_ge {i : Fin (n + 1)} {k : Fin n} (h : i ≤ k.castSucc) :
    (strandLoops i (.of k) : BraidGroup (n + 1)) = A i k.succ := by
  rw [strandLoops, FreeGroup.lift_apply_of, Subtype.coe_mk, Fin.succAbove_of_le_castSucc _ _ h]

/-- For the last strand this is the free subgroup in Artin's combing. -/
theorem strandLoops_last (n : ℕ) : strandLoops (Fin.last n) = PureBraid.lastStrandHom n := by
  refine FreeGroup.ext_hom _ _ fun k => Subtype.ext ?_
  rw [strandLoops_of_lt (Fin.castSucc_lt_last k), PureBraid.lastStrandHom, FreeGroup.lift_apply_of]

/-- When the strand `i` changes places with its right neighbour, its loops become the loops of the
strand `i + 1`. -/
theorem σ_mul_strandLoops (i : Fin n) (x : FreeGroup (Fin n)) :
    σ (n := n + 1) i * strandLoops i.castSucc x * (σ (n := n + 1) i)⁻¹ = strandLoops i.succ x := by
  suffices h : (MulAut.conj (σ (n := n + 1) i)).toMonoidHom.comp
      ((PureBraidGroup (n + 1)).subtype.comp (strandLoops i.castSucc)) =
        (PureBraidGroup (n + 1)).subtype.comp (strandLoops i.succ) from DFunLike.congr_fun h x
  refine FreeGroup.ext_hom _ _ fun k => ?_
  change σ (n := n + 1) i * (strandLoops i.castSucc (.of k) : BraidGroup (n + 1)) *
    (σ (n := n + 1) i)⁻¹ = (strandLoops i.succ (.of k) : BraidGroup (n + 1))
  rcases lt_trichotomy k i with h | rfl | h
  · rw [strandLoops_of_lt (Fin.castSucc_lt_castSucc_iff.2 h),
      strandLoops_of_lt (Fin.castSucc_lt_succ_iff.2 h.le)]
    exact (A_succ_right (Fin.castSucc_lt_castSucc_iff.2 h) (Nat.succ_lt_succ i.isLt)).symm
  · rw [strandLoops_of_ge le_rfl, strandLoops_of_lt Fin.castSucc_lt_succ]
    have h1 : A k.castSucc k.succ = σ (n := n + 1) k ^ 2 := A_adjacent (n := n + 1) k
    rw [h1]
    group
  · rw [strandLoops_of_ge (Fin.castSucc_le_castSucc_iff.2 h.le),
      strandLoops_of_ge (Fin.succ_le_castSucc_iff.2 h), A_eq_band_sq, A_eq_band_sq, ← conj_pow,
      band_comm, band_comm i.succ]
    have h1 : band i.succ i.castSucc = σ (n := n + 1) i := band_succ (n := n + 1) i
    have h2 := band_mul_band (t := k.succ) (s := i.succ) (r := i.castSucc) Fin.castSucc_lt_succ
      (Fin.succ_lt_succ_iff.2 h)
    have h3 := band_mul_band' (t := k.succ) (s := i.succ) (r := i.castSucc) Fin.castSucc_lt_succ
      (Fin.succ_lt_succ_iff.2 h)
    rw [h3, h1] at h2
    rw [← h2, mul_inv_cancel_right]

/-- Some braid carries the loops of the strand `i` to the loops of the last strand. -/
theorem exists_conj_strandLoops (i : Fin (n + 1)) : ∃ u : BraidGroup (n + 1), ∀ x,
    u * strandLoops i x * u⁻¹ = PureBraid.lastStrandHom n x := by
  induction i using Fin.reverseInduction with
  | last => exact ⟨1, fun x => by rw [strandLoops_last]; group⟩
  | cast i ih =>
    obtain ⟨u, hu⟩ := ih
    refine ⟨u * σ (n := n + 1) i, fun x => ?_⟩
    rw [← hu, ← σ_mul_strandLoops]
    group

/-- In Artin's combing the loops of the last strand are the free factor. -/
theorem lastStrandHom_eq (x : FreeGroup (Fin n)) :
    PureBraid.lastStrandHom n x = (combing n).symm (SemidirectProduct.inl x) := by
  refine Subtype.ext ?_
  rw [combing_symm_inl, ← lift_A_last_eq_freeToBraid]
  refine DFunLike.congr_fun (f := (PureBraidGroup (n + 1)).subtype.comp (PureBraid.lastStrandHom n))
    (FreeGroup.ext_hom _ _ fun k => ?_) x
  rw [MonoidHom.comp_apply, PureBraid.lastStrandHom, FreeGroup.lift_apply_of,
    FreeGroup.lift_apply_of]
  rfl

/-- The full twists of one strand with the others are free generators. -/
theorem strandLoops_injective (i : Fin (n + 1)) : Function.Injective (strandLoops i) := by
  obtain ⟨u, hu⟩ := exists_conj_strandLoops i
  intro x y h
  have h1 : PureBraid.lastStrandHom n x = PureBraid.lastStrandHom n y :=
    Subtype.ext (by rw [← hu, ← hu, h])
  rw [lastStrandHom_eq, lastStrandHom_eq] at h1
  exact SemidirectProduct.inl_injective ((combing n).symm.injective h1)

/-- The full twists of one strand with the others generate a normal subgroup of the pure braid
group. -/
theorem normal_range_strandLoops (i : Fin (n + 1)) : (strandLoops i).range.Normal := by
  obtain ⟨u, hu⟩ := exists_conj_strandLoops i
  refine ⟨?_⟩
  rintro _ ⟨x, rfl⟩ g
  set g' : ↥(PureBraidGroup (n + 1)) := ⟨u * g * u⁻¹, (instNormal _).conj_mem _ g.2 u⟩ with hg'
  have h1 : combing n (g' * PureBraid.lastStrandHom n x * g'⁻¹) ∈
      (SemidirectProduct.inl : FreeGroup (Fin n) →* _).range := by
    rw [SemidirectProduct.range_inl_eq_ker_rightHom, MonoidHom.mem_ker, lastStrandHom_eq]
    simp
  obtain ⟨y, hy⟩ := h1
  refine ⟨y, Subtype.ext ?_⟩
  have h2 : PureBraid.lastStrandHom n y = g' * PureBraid.lastStrandHom n x * g'⁻¹ := by
    rw [lastStrandHom_eq y, hy, MulEquiv.symm_apply_apply]
  have h3 := congrArg Subtype.val h2
  rw [← hu, Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv, ← hu, hg'] at h3
  have h4 := congrArg (fun z => u⁻¹ * z * u) h3
  simp only [mul_assoc, mul_inv_rev, inv_inv, inv_mul_cancel_left, inv_mul_cancel, mul_one] at h4
  rw [h4, Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv, mul_assoc]

/-- Each letter counts for two crossings. -/
theorem exponentSum_strandLoops (i : Fin (n + 1)) (k : Fin n) :
    exponentSum (n + 1) (strandLoops i (.of k)) = Multiplicative.ofAdd 2 := by
  rw [strandLoops, FreeGroup.lift_apply_of]
  exact exponentSum_A (Fin.succAbove_ne i k).symm

/-- With two strands the loop is the square of the generator, for either strand. -/
theorem strandLoops_one (i : Fin 2) :
    (strandLoops i (.of 0) : BraidGroup 2) = σ (0 : Fin 1) ^ 2 := by
  have h : A (0 : Fin 2) 1 = σ (0 : Fin 1) ^ 2 := A_adjacent (n := 2) 0
  fin_cases i
  · exact (strandLoops_of_ge (n := 1) (i := 0) (k := 0) le_rfl).trans h
  · exact (strandLoops_of_lt (n := 1) (i := 1) (k := 0) (by decide)).trans h

end Published2.Braid.StrandLoopsSanity
