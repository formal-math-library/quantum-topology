/-
Tests of the positive nilpotent subalgebra.
-/
import Canon.Published.Lie.PositiveNilpotent
import Canon.Lemmas.Lie.Sl2Roots
import Canon.Lemmas.Lie.StandardParabolic
import Canon.RepresentationTheory.Lie.ParabolicWeights

namespace Published.Lie.PositiveNilpotentSanity

open LieAlgebra LieModule

section General

variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L] [FiniteDimensional K L]
  [IsKilling K L] {H : LieSubalgebra K L} [H.IsCartanSubalgebra] [IsTriangularizable K H L]
  (b : (IsKilling.rootSystem H).Base)

/-- Property. The root space of a root lies in `𝔫₊` exactly when the root is positive. -/
theorem rootSpace_le_iff (α : H.root) :
    (rootSpace H (α.1 : H → K)).toSubmodule ≤ (positiveNilpotent b).toSubmodule ↔ b.IsPos α := by
  refine ⟨fun h ↦ ?_, fun h ↦ le_iSup (fun β : {β : H.root // b.IsPos β} ↦
    (rootSpace H (β.1.1 : H → K)).toSubmodule) ⟨α, h⟩⟩
  by_contra hα
  have hind : iSupIndep fun χ : Weight K H L ↦ (rootSpace H (χ : H → K)).toSubmodule :=
    LieSubmodule.iSupIndep_toSubmodule.2 (iSupIndep_genWeightSpace' K H L)
  have hdisj := hind.disjoint_biSup (x := α.1)
    (y := {χ | ∃ β : H.root, b.IsPos β ∧ β.1 = χ}) fun ⟨β, hβ, hβα⟩ ↦ hα (Subtype.ext hβα ▸ hβ)
  refine α.1.genWeightSpace_ne_bot' ((LieSubmodule.toSubmodule_eq_bot _).1
    (le_bot_iff.1 (hdisj le_rfl (h.trans ?_))))
  exact iSup_le fun β ↦ le_biSup (fun χ : Weight K H L ↦ (rootSpace H (χ : H → K)).toSubmodule)
    ⟨β.1, β.2, rfl⟩

/-- Property. `𝔫₊` is the derived subalgebra of the Borel subalgebra of the base. -/
theorem eq_derived_standardParabolic :
    positiveNilpotent b = (IsKilling.standardParabolic H b ∅).derived := by
  have hborel : (IsKilling.standardParabolic H b ∅).toSubmodule =
      H.toSubmodule ⊔ (positiveNilpotent b).toSubmodule := by
    rw [IsKilling.standardParabolic_toSubmodule b (Set.empty_subset _)]
    have h1 : ⨆ i : H.root, ⨆ (_ : (IsKilling.rootSystem H).root i ∈
        AddSubmonoid.closure ((IsKilling.rootSystem H).root '' ∅)),
        (rootSpace H (-(i.1 : H → K))).toSubmodule = ⊥ := by
      simp
    rw [h1, sup_bot_eq, iSup_subtype']
    rfl
  have hlie : ∀ h ∈ H, ∀ x ∈ positiveNilpotent b, ⁅h, x⁆ ∈ positiveNilpotent b := by
    intro h hh x hx
    induction hx using Submodule.iSup_induction' with
    | zero => rw [lie_zero]; exact zero_mem _
    | add x y _ _ hx hy => rw [lie_add]; exact add_mem hx hy
    | mem α x hx =>
      exact Submodule.mem_iSup_of_mem α ((rootSpace H (α.1.1 : H → K)).lie_mem (x := ⟨h, hh⟩) hx)
  have hmem : ∀ x ∈ IsKilling.standardParabolic H b ∅,
      ∃ h ∈ H, ∃ n ∈ positiveNilpotent b, h + n = x := fun x hx ↦
    Submodule.mem_sup.1 (hborel.le hx)
  have hle : positiveNilpotent b ≤ IsKilling.standardParabolic H b ∅ :=
    fun x hx ↦ hborel.ge (Submodule.mem_sup_right hx)
  have hH : H ≤ IsKilling.standardParabolic H b ∅ :=
    fun x hx ↦ hborel.ge (Submodule.mem_sup_left hx)
  apply le_antisymm
  · refine iSup_le (a := (IsKilling.standardParabolic H b ∅).derived.toSubmodule) fun α x hx ↦
      LieSubalgebra.subset_lieSpan ⟨(2⁻¹ : K) • (IsKilling.coroot α.1.1 : L), ?_, x, ?_, ?_⟩
    · exact Submodule.smul_mem _ _ (hH (IsKilling.coroot α.1.1).2)
    · exact hle (Submodule.mem_iSup_of_mem α hx)
    · rw [smul_lie, ← LieSubalgebra.coe_bracket_of_module,
        IsKilling.lie_eq_smul_of_mem_rootSpace hx,
        IsKilling.root_apply_coroot (H.isNonZero_coe_root α.1), smul_smul,
        inv_mul_cancel₀ two_ne_zero, one_smul]
  · refine LieSubalgebra.lieSpan_le.2 ?_
    rintro _ ⟨x, hx, y, hy, rfl⟩
    obtain ⟨h, hh, n, hn, rfl⟩ := hmem x hx
    obtain ⟨h', hh', n', hn', rfl⟩ := hmem y hy
    have h0 : ⁅h, h'⁆ = 0 := congrArg Subtype.val (trivial_lie_zero H H ⟨h, hh⟩ ⟨h', hh'⟩)
    rw [add_lie, lie_add, lie_add, h0, zero_add, ← lie_skew n h']
    exact add_mem (hlie h hh n' hn') (add_mem (neg_mem (hlie h' hh' n hn))
      ((positiveNilpotent b).lie_mem hn hn'))

/-- Property. `𝔫₊` is a nilpotent Lie algebra. -/
theorem isNilpotent : LieRing.IsNilpotent (positiveNilpotent b) := by
  let N (k : ℕ) : Submodule K L := ⨆ α : {α : H.root // k < b.height α},
    (rootSpace H (α.1.1 : H → K)).toSubmodule
  have hlie (k : ℕ) {x y : L} (hx : x ∈ positiveNilpotent b) (hy : y ∈ N k) :
      ⁅x, y⁆ ∈ N (k + 1) := by
    induction hx using Submodule.iSup_induction' with
    | zero => rw [zero_lie]; exact Submodule.zero_mem _
    | add x₁ x₂ _ _ h₁ h₂ => rw [add_lie]; exact Submodule.add_mem _ h₁ h₂
    | mem α x hx =>
      induction hy using Submodule.iSup_induction' with
      | zero => rw [lie_zero]; exact Submodule.zero_mem _
      | add y₁ y₂ _ _ h₁ h₂ => rw [lie_add]; exact Submodule.add_mem _ h₁ h₂
      | mem β y hy =>
        have hxy : ⁅x, y⁆ ∈ rootSpace H ((α.1.1 : H → K) + (β.1.1 : H → K)) :=
          lie_mem_genWeightSpace_of_mem_genWeightSpace hx hy
        by_cases h0 : ⁅x, y⁆ = 0
        · rw [h0]; exact Submodule.zero_mem _
        let γ : Weight K H L := ⟨(α.1.1 : H → K) + (β.1.1 : H → K), fun h ↦
          h0 ((LieSubmodule.mem_bot _).1 (h.le hxy))⟩
        have hα : 0 < b.height α.1 := α.2
        have hβ := β.2
        have hγ : γ.IsNonZero := fun h ↦ by
          have hr : (IsKilling.rootSystem H).root β.1 = -(IsKilling.rootSystem H).root α.1 := by
            ext z; exact (neg_eq_of_add_eq_zero_right (congrFun h z)).symm
          let := (IsKilling.rootSystem H).indexNeg
          have hβα : β.1 = -α.1 := (IsKilling.rootSystem H).root_eq_neg_iff.1 hr
          rw [hβα, b.height_reflectionPerm_self α.1] at hβ
          lia
        refine Submodule.mem_iSup_of_mem (⟨⟨γ, by simpa using hγ⟩, ?_⟩ :
          {α : H.root // ((k + 1 : ℕ) : ℤ) < b.height α}) hxy
        have := b.height_add (i := α.1) (j := β.1) (k := ⟨γ, by simpa using hγ⟩) (by ext z; rfl)
        rw [this]
        push_cast
        lia
  have hlcs (k : ℕ) : ∀ x ∈ lowerCentralSeries K (positiveNilpotent b) (positiveNilpotent b) k,
      (x : L) ∈ N k := by
    induction k with
    | zero => exact fun x _ ↦ x.2
    | succ k ih =>
      intro x hx
      rw [lowerCentralSeries_succ, ← LieSubmodule.mem_toSubmodule,
        LieSubmodule.lieIdeal_oper_eq_linear_span'] at hx
      induction hx using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨y, -, z, hz, rfl⟩ := hx
        exact hlie k y.2 (ih z hz)
      | zero => exact Submodule.zero_mem _
      | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
      | smul c x _ hx => exact Submodule.smul_mem _ c hx
  obtain ⟨m, hm⟩ := (Set.finite_range b.height).bddAbove
  refine (LieModule.isNilpotent_iff K _ _).2 ⟨m.toNat, eq_bot_iff.2 fun x hx ↦ ?_⟩
  have hN : N m.toNat = ⊥ := iSup_eq_bot.2 fun α ↦
    absurd (hm ⟨α.1, rfl⟩) (by have := α.2; lia)
  exact (LieSubmodule.mem_bot _).2 (Subtype.ext ((Submodule.mem_bot K).1 (hN ▸ hlcs _ x hx)))

end General

/-- Property. For the base of a family of Chevalley generators, `𝔫₊` is generated by the raising
generators. -/
theorem base_eq_borelUpper {ι K L : Type*} [Fintype ι] [Field K] [CharZero K] [LieRing L]
    [LieAlgebra K L] [FiniteDimensional K L] [IsKilling K L] {H : LieSubalgebra K L}
    [H.IsCartanSubalgebra] [IsTriangularizable K H L] (B : LieAlgebra.Basis ι H) :
    (positiveNilpotent B.base).toSubmodule = B.borelUpper.toSubmodule := by
  have hsupp : (IsKilling.rootSystem H).root '' B.base.support = Set.range B.baseSupp := by
    ext φ
    constructor
    · rintro ⟨j, hj, rfl⟩
      exact ⟨B.baseSupportEquiv.symm ⟨j, hj⟩, by
        rw [← B.coe_baseSupportEquiv_apply, Equiv.apply_symm_apply]; rfl⟩
    · rintro ⟨i, rfl⟩
      exact ⟨B.baseSupportEquiv i, (B.baseSupportEquiv i).2, B.coe_baseSupportEquiv_apply i⟩
  have hpos (α : H.root) : B.base.IsPos α ↔
      ∃ n : ι → ℕ, ∑ i, n i • B.baseSupp i = (IsKilling.rootSystem H).root α := by
    rw [RootPairing.Base.isPos_iff_mem_closure, hsupp, ← Submodule.span_nat_eq_addSubmonoidClosure,
      Submodule.mem_toAddSubmonoid, Submodule.mem_span_range_iff_exists_fun]
  have hfun (n : ι → ℕ) : ∑ i, n i • ⇑(B.baseSupp i) = ⇑(∑ i, n i • B.baseSupp i) := by
    ext z; simp
  rw [B.borelUpper_eq, LieSubmodule.iSup_toSubmodule]
  apply le_antisymm
  · refine iSup_le fun α ↦ ?_
    obtain ⟨n, hn⟩ := (hpos α.1).1 α.2
    refine le_iSup_of_le n ?_
    rw [LieSubmodule.iSup_toSubmodule]
    refine le_iSup_of_le (fun h0 ↦ (IsKilling.rootSystem H).ne_zero α.1 (by simp [← hn, h0])) ?_
    rw [hfun, hn]
    rfl
  · refine iSup_le fun n ↦ ?_
    rw [LieSubmodule.iSup_toSubmodule]
    refine iSup_le fun hn ↦ ?_
    rw [hfun]
    by_cases hbot : rootSpace H ⇑(∑ i, n i • B.baseSupp i) = ⊥
    · rw [hbot, LieSubmodule.bot_toSubmodule]
      exact bot_le
    let γ : Weight K H L := ⟨_, hbot⟩
    have hγ : γ.IsNonZero := fun h ↦ hn <| by
      have h0 : ∑ i, (n i : K) • B.baseSupp i = 0 := by
        simp only [Nat.cast_smul_eq_nsmul]
        exact LinearMap.ext fun z ↦ congrFun h z
      exact funext fun i ↦ by
        simpa using Fintype.linearIndependent_iff.1 B.linearIndependent_baseSupp _ h0 i
    exact le_iSup_of_le (⟨⟨γ, by simpa using hγ⟩, (hpos _).2 ⟨n, rfl⟩⟩ :
      {α : H.root // B.base.IsPos α}) le_rfl

open Sl2Chevalley in
/-- Value. In `sl₂` with its usual Chevalley generators, `𝔫₊` is the algebra of strictly upper
triangular matrices. -/
theorem sl_two : positiveNilpotent (basis ℚ).base = strictUpper ℚ := by
  have h : LieSubalgebra.lieSpan ℚ _ (Set.range (basis ℚ).e) = strictUpper ℚ := by
    refine le_antisymm (LieSubalgebra.lieSpan_le.2 ?_)
      (strictUpper_le ℚ (LieSubalgebra.subset_lieSpan ⟨(), rfl⟩))
    rintro _ ⟨i, rfl⟩
    exact ⟨(e_val ℚ).2.2, (e_val ℚ).1⟩
  rw [← LieSubalgebra.toSubmodule_inj, base_eq_borelUpper, ← h]
  rfl

end Published.Lie.PositiveNilpotentSanity
