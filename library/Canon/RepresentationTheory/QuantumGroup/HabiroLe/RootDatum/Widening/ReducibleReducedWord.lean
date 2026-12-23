import Canon.RepresentationTheory.QuantumGroup.HabiroLe.RootDatum


noncomputable section

namespace HabiroLeRootDatumWidening.ReducibleReducedWord

open RootPairing

def dotQ : ℚ × ℚ →ₗ[ℚ] ℚ × ℚ →ₗ[ℚ] ℚ :=
  LinearMap.mk₂ ℚ (fun x y => x.1 * y.1 + x.2 * y.2)
    (fun _ _ _ => by simp only [Prod.fst_add, Prod.snd_add]; ring)
    (fun _ _ _ => by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring)
    (fun _ _ _ => by simp only [Prod.fst_add, Prod.snd_add]; ring)
    (fun _ _ _ => by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring)

theorem dotQ_apply (x y : ℚ × ℚ) : dotQ x y = x.1 * y.1 + x.2 * y.2 := rfl

theorem isPerfPair_dotQ : dotQ.IsPerfPair :=
  LinearMap.IsPerfPair.of_injective (p := dotQ)
    (fun x x' h => by
      have h1 := LinearMap.congr_fun h (1, 0)
      have h2 := LinearMap.congr_fun h (0, 1)
      simp only [dotQ_apply, mul_one, mul_zero, add_zero, zero_add] at h1 h2
      exact Prod.ext h1 h2)
    (fun y y' h => by
      have h1 := LinearMap.congr_fun h (1, 0)
      have h2 := LinearMap.congr_fun h (0, 1)
      simp only [LinearMap.flip_apply, dotQ_apply, one_mul, zero_mul, add_zero, zero_add] at h1 h2
      exact Prod.ext h1 h2)

def pA1A1 : RootPairing (Fin 4) ℚ (ℚ × ℚ) (ℚ × ℚ) where
  toLinearMap := dotQ
  isPerfPair_toLinearMap := isPerfPair_dotQ
  root := ⟨![(1, 0), (-1, 0), (0, 1), (0, -1)], by decide⟩
  coroot := ⟨![(2, 0), (-2, 0), (0, 2), (0, -2)], by decide⟩
  root_coroot_two := by
    intro i
    fin_cases i <;> simp [dotQ_apply]
  reflectionPerm := ![Equiv.swap 0 1, Equiv.swap 0 1, Equiv.swap 2 3, Equiv.swap 2 3]
  reflectionPerm_root := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [dotQ_apply, Equiv.swap_apply_def, Prod.ext_iff] <;> norm_num
  reflectionPerm_coroot := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [dotQ_apply, Equiv.swap_apply_def, Prod.ext_iff] <;> norm_num

instance isRootSystem_pA1A1 : pA1A1.IsRootSystem where
  span_root_eq_top := by
    rw [eq_top_iff]
    rintro ⟨a, c⟩ -
    have h0 : ((1 : ℚ), (0 : ℚ)) ∈ Submodule.span ℚ (Set.range pA1A1.root) :=
      Submodule.subset_span ⟨0, by simp [pA1A1]⟩
    have h2 : ((0 : ℚ), (1 : ℚ)) ∈ Submodule.span ℚ (Set.range pA1A1.root) :=
      Submodule.subset_span ⟨2, by simp [pA1A1]⟩
    have h := Submodule.add_mem _ (Submodule.smul_mem _ a h0) (Submodule.smul_mem _ c h2)
    simpa using h
  span_coroot_eq_top := by
    rw [eq_top_iff]
    rintro ⟨a, c⟩ -
    have h0 : ((2 : ℚ), (0 : ℚ)) ∈ Submodule.span ℚ (Set.range pA1A1.coroot) :=
      Submodule.subset_span ⟨0, by simp [pA1A1]⟩
    have h2 : ((0 : ℚ), (2 : ℚ)) ∈ Submodule.span ℚ (Set.range pA1A1.coroot) :=
      Submodule.subset_span ⟨2, by simp [pA1A1]⟩
    have h := Submodule.add_mem _ (Submodule.smul_mem _ (a / 2) h0)
      (Submodule.smul_mem _ (c / 2) h2)
    convert h using 1
    ext <;> simp

def baseA1A1 : pA1A1.Base where
  support := {0, 2}
  linearIndepOn_root := by
    rw [Finset.coe_insert, Finset.coe_singleton,
      LinearIndepOn.pair_iff _ (by decide : (0 : Fin 4) ≠ 2)]
    intro c d h
    simpa [pA1A1, Prod.ext_iff] using h
  linearIndepOn_coroot := by
    rw [Finset.coe_insert, Finset.coe_singleton,
      LinearIndepOn.pair_iff _ (by decide : (0 : Fin 4) ≠ 2)]
    intro c d h
    simpa [pA1A1, Prod.ext_iff] using h
  root_mem_or_neg_mem i := by
    rw [Finset.coe_insert, Finset.coe_singleton, Set.image_insert_eq, Set.image_singleton]
    fin_cases i
    · exact Or.inl (AddSubmonoid.subset_closure (by simp [pA1A1]))
    · exact Or.inr (AddSubmonoid.subset_closure (by simp [pA1A1]))
    · exact Or.inl (AddSubmonoid.subset_closure (by simp [pA1A1]))
    · exact Or.inr (AddSubmonoid.subset_closure (by simp [pA1A1]))
  coroot_mem_or_neg_mem i := by
    rw [Finset.coe_insert, Finset.coe_singleton, Set.image_insert_eq, Set.image_singleton]
    fin_cases i
    · exact Or.inl (AddSubmonoid.subset_closure (by simp [pA1A1]))
    · exact Or.inr (AddSubmonoid.subset_closure (by simp [pA1A1]))
    · exact Or.inl (AddSubmonoid.subset_closure (by simp [pA1A1]))
    · exact Or.inr (AddSubmonoid.subset_closure (by simp [pA1A1]))

theorem not_isIrreducible_pA1A1 : ¬ pA1A1.IsIrreducible := by
  intro h
  have hq : LinearMap.ker (LinearMap.snd ℚ ℚ ℚ) = ⊤ := by
    refine h.eq_top_of_invtSubmodule_reflection _ (fun i => ?_) ?_
    · rw [Module.End.mem_invtSubmodule]
      intro x hx
      simp only [LinearMap.mem_ker, LinearMap.snd_apply, Submodule.mem_comap] at hx ⊢
      fin_cases i <;> simp [reflection_apply, pA1A1, dotQ_apply, hx]
    · intro hb
      have h10 : ((1 : ℚ), (0 : ℚ)) ∈ LinearMap.ker (LinearMap.snd ℚ ℚ ℚ) := by simp
      rw [hb] at h10
      simp at h10
  have h01 : ((0 : ℚ), (1 : ℚ)) ∈ LinearMap.ker (LinearMap.snd ℚ ℚ ℚ) := by
    rw [hq]
    exact Submodule.mem_top
  simp at h01

instance isReduced_pA1A1 : pA1A1.IsReduced where
  eq_or_eq_neg i j h := by
    fin_cases i <;> fin_cases j <;> first
      | (simp [pA1A1]; done)
      | exact absurd (LinearIndependent.pair_iff.2 fun s t hst => by
          simp [pA1A1, Prod.ext_iff] at hst
          tauto) h

theorem isReducedWordOfLongest_baseA1A1 : baseA1A1.IsReducedWordOfLongest [0, 2] := by
  classical
  have h0 : baseA1A1.IsPos 0 := baseA1A1.isPos_of_mem_support (by simp [baseA1A1])
  have h2 : baseA1A1.IsPos 2 := baseA1A1.isPos_of_mem_support (by simp [baseA1A1])
  have h1 : ¬ baseA1A1.IsPos 1 := by
    have h : baseA1A1.height (pA1A1.reflectionPerm 0 0) = -baseA1A1.height 0 :=
      baseA1A1.height_reflectionPerm_self 0
    have hp : pA1A1.reflectionPerm 0 0 = 1 := by simp [pA1A1]
    rw [hp, baseA1A1.height_one_of_mem_support (i := 0) (by simp [baseA1A1])] at h
    rw [Base.isPos_iff, h]
    decide
  have h3 : ¬ baseA1A1.IsPos 3 := by
    have h : baseA1A1.height (pA1A1.reflectionPerm 2 2) = -baseA1A1.height 2 :=
      baseA1A1.height_reflectionPerm_self 2
    have hp : pA1A1.reflectionPerm 2 2 = 3 := by simp [pA1A1]
    rw [hp, baseA1A1.height_one_of_mem_support (i := 2) (by simp [baseA1A1])] at h
    rw [Base.isPos_iff, h]
    decide
  have hs : ∀ (i : Fin 4) (v : ℚ × ℚ), weylGroup.ofIdx pA1A1 i • v = pA1A1.reflection i v :=
    fun _ _ => rfl
  have hw0 : (([0, 2] : List (Fin 4)).map (weylGroup.ofIdx pA1A1)).prod • pA1A1.root 0 =
      pA1A1.root 1 := by
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, mul_smul, hs]
    simp [reflection_apply, pA1A1, dotQ_apply]
    norm_num
  have hw2 : (([0, 2] : List (Fin 4)).map (weylGroup.ofIdx pA1A1)).prod • pA1A1.root 2 =
      pA1A1.root 3 := by
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, mul_smul, hs]
    simp [reflection_apply, pA1A1, dotQ_apply]
    norm_num
  refine ⟨by simp [baseA1A1], fun i hi => ?_, ?_⟩
  · fin_cases i
    · show ¬ baseA1A1.IsPos (pA1A1.weylGroupToPerm _ 0)
      rw [pA1A1.root.injective ((pA1A1.weylGroup_apply_root _ 0).symm.trans hw0)]
      exact h1
    · exact absurd hi h1
    · show ¬ baseA1A1.IsPos (pA1A1.weylGroupToPerm _ 2)
      rw [pA1A1.root.injective ((pA1A1.weylGroup_apply_root _ 2).symm.trans hw2)]
      exact h3
    · exact absurd hi h3
  · rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    have hS : Finset.univ.filter baseA1A1.IsPos = {0, 2} := by
      ext i
      fin_cases i <;> simp [h0, h1, h2, h3]
    rw [hS]
    decide

end HabiroLeRootDatumWidening.ReducibleReducedWord
