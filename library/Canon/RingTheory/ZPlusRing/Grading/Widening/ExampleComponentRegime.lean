import Canon.RingTheory.ZPlusRing.Grading

noncomputable section

namespace ZPlusRingGradingComponentRegime

variable {ι A : Type*} [Ring A] [Fintype ι] {G : Type*} [Group G]

/-- For a fusion ring faithfully graded by a finite group, `R_g` has the coordinate `FPdim(bᵢ)` at
each `bᵢ ∈ B_g` and `0` at every other basis element. -/
theorem componentRegularElement_of_faithful [Finite G] [DecidableEq G] (R : FusionRing ι A)
    (gr : R.toBasedRing.Grading G) (_hf : ∀ g, (gr.componentIndices g).Nonempty) (g : G)
    (i : ι) :
    R.componentRegularElement gr g i =
      if gr.deg i = g then ZPlusRingB.FPdim R.basis (R.basis i) else 0 := by
  unfold FusionRing.componentRegularElement
  by_cases h : gr.deg i = g
  · rw [Set.indicator_of_mem (show i ∈ gr.componentIndices g from h), if_pos h]
  · rw [Set.indicator_of_notMem (show i ∉ gr.componentIndices g from h), if_neg h]

/-- Every fusion ring has the trivial grading `deg ≡ 1` by the infinite group
`Multiplicative ℤ`, so the probe below is not vacuous. -/
theorem exists_trivialGrading_int (R : FusionRing ι A) :
    ∃ gr : R.toBasedRing.Grading (Multiplicative ℤ), ∀ i, gr.deg i = 1 :=
  ⟨⟨fun _ => 1, fun _ _ _ _ => (mul_one (1 : Multiplicative ℤ)).symm⟩, fun _ => rfl⟩

/-- Outside the printed regime: for the trivial grading of a fusion ring by the infinite group
`Multiplicative ℤ`, the component of degree `t = ofAdd 1` is empty (the grading is not
faithful), and the definitions still return `R_t = 0` and `FPdim(A_t) = 0`. -/
theorem trivialGrading_int_component (R : FusionRing ι A)
    (gr : R.toBasedRing.Grading (Multiplicative ℤ)) (h : ∀ i, gr.deg i = 1) :
    gr.componentIndices (Multiplicative.ofAdd 1) = ∅ ∧
      R.componentRegularElement gr (Multiplicative.ofAdd 1) = 0 ∧
      R.componentFrobeniusPerronDim gr (Multiplicative.ofAdd 1) = 0 := by
  have he : gr.componentIndices (Multiplicative.ofAdd 1) = ∅ :=
    Set.eq_empty_of_forall_notMem fun i hi =>
      one_ne_zero (ofAdd_eq_one.1 ((h i).symm.trans hi).symm)
  have hR : R.componentRegularElement gr (Multiplicative.ofAdd 1) = 0 := by
    unfold FusionRing.componentRegularElement
    rw [he, Set.indicator_empty]
    rfl
  refine ⟨he, hR, ?_⟩
  rw [FusionRing.componentFrobeniusPerronDim]
  simp only [hR, Pi.zero_apply, zero_mul, Finset.sum_const_zero]

end ZPlusRingGradingComponentRegime

end
