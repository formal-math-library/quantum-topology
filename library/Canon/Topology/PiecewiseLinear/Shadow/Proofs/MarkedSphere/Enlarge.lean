/-
Discs in a cell about a given point, and larger discs.
-/
import Canon.Bridge.Proofs.PiecewiseLinear.Ends.CubeMoves
import Canon.Bridge.Proofs.PiecewiseLinear.Ends.Shell

/-!
# Larger discs

A cell which has a complementary cell with the same rim is the middle half of a larger disc.

## Main results

* `Canon.MarkedSphere.exists_chart_at`: a disc chart about a given interior point.
* `Canon.MarkedSphere.exists_enlarge`: larger discs.
-/

noncomputable section

open Set Topology Metric Filter

namespace Canon.MarkedSphere

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A disc chart about a given interior point. -/
theorem exists_chart_at {C ρ : Set E} (hC : Ends.IsPLCell 1 C ρ) {x₀ : E} (hx : x₀ ∈ C)
    (hx' : x₀ ∉ ρ) :
    ∃ χ, IsPiecewiseAffineBijOn χ (plBall 2) C ∧ χ '' plSphere 1 = ρ ∧ χ 0 = x₀ := by
  obtain ⟨j, p, hj, hp, hpj, hjs, -⟩ := hC.exists_chart
  have hn : ‖p x₀‖ < 1 := by
    have h1 := hp.bijOn.mapsTo hx
    rw [plBall_eq_closedBall, mem_closedBall_zero_iff] at h1
    refine h1.lt_of_ne fun h ↦ hx' ?_
    rw [← hpj.2 hx]
    exact hjs.bijOn.mapsTo (by rw [plSphere_eq_sphere, mem_sphere_zero_iff_norm]; exact h)
  obtain ⟨τ, hτ, hτs, hτ0⟩ := Ends.exists_translate hn
  refine ⟨j ∘ τ, hj.comp hτ, ?_, ?_⟩
  · rw [image_comp, hτs.image_eq, image_id, hjs.bijOn.image_eq]
  · rw [Function.comp_apply, hτ0.self_of_nhds, add_zero, hpj.2 hx]

/-- **Larger discs.**  A cell which has a complementary cell with the same rim is the middle half
of a disc that avoids a given compact part of the complement. -/
theorem exists_enlarge {D C R P : Set E} (hD : Ends.IsPLCell 1 D R) (hC : Ends.IsPLCell 1 C R)
    (hDC : D ∩ C ⊆ R) (hP : IsCompact P) (hPC : P ⊆ C) (hPR : Disjoint P R) {x₀ : E}
    (hx₀ : x₀ ∈ D) (hx₀' : x₀ ∉ R) :
    ∃ j, IsPiecewiseAffineBijOn j (plBall 2) (j '' plBall 2) ∧
      MapsTo j (plBall 2) (D ∪ C) ∧ Disjoint (j '' plBall 2) P ∧
      j '' closedBall 0 (1 / 2) = D ∧ j 0 = x₀ := by
  obtain ⟨g, hg, hgR, hg0⟩ := exists_chart_at hD hx₀ hx₀'
  obtain ⟨χ, χ', hχ, hχ', hχinv, hχs, -⟩ := hC.exists_chart
  have hball : plBall 2 = closedBall (0 : Fin 2 → ℝ) 1 := plBall_eq_closedBall 2
  have hrim : ∀ {x : Fin 2 → ℝ}, x ∈ plSphere 1 ↔ ‖x‖ = 1 := fun {x} ↦ by
    rw [plSphere_eq_sphere, mem_sphere_zero_iff_norm]
  -- the compact part keeps away from the rim
  obtain ⟨M, hM, hMP⟩ : ∃ M < (1 : ℝ), ∀ y ∈ P, ‖χ' y‖ ≤ M := by
    rcases P.eq_empty_or_nonempty with rfl | hne
    · exact ⟨0, one_pos, fun y hy ↦ hy.elim⟩
    obtain ⟨y, hy, hmax⟩ := hP.exists_isMaxOn hne
      (continuous_norm.comp_continuousOn (hχ'.isPiecewiseAffineOn.1.mono hPC))
    refine ⟨‖χ' y‖, lt_of_le_of_ne ?_ fun h ↦ hPR.le_bot ⟨hy, ?_⟩, fun z hz ↦ hmax hz⟩
    · exact mem_closedBall_zero_iff.1 (hball ▸ hχ'.bijOn.mapsTo (hPC hy))
    · rw [← hχinv.2 (hPC hy)]
      exact hχs.bijOn.mapsTo (hrim.2 h)
  set a := min 1 (1 - M)
  have ha : 0 < a := lt_min one_pos (sub_pos.2 hM)
  have ha1 : a ≤ 1 := min_le_left _ _
  have haM : M < 1 - a / 2 := by linarith [min_le_right (1 : ℝ) (1 - M), hM]
  obtain ⟨σ, τ, hσ, hτ, hinv, hσ0, hnorm⟩ :=
    Ends.exists_shell_chart (m := 1) (ε := 1 / 2) (by norm_num) (by norm_num)
  set Z : Set ((Fin 2 → ℝ) × ℝ) := plSphere 1 ×ˢ Icc 0 (1 - 1 / 2)
  set Sh := Ends.cubeShell 1 (1 / 2)
  have hheight : ∀ x ∈ Sh, (τ x).2 = ‖x‖ - 1 / 2 := fun x hx ↦ by
    have := hnorm _ (hτ.bijOn.mapsTo hx)
    rw [hinv.2 hx] at this
    linarith
  have hshell : plSphere 1 ⊆ Sh := fun x hx ↦
    ⟨by rw [hrim.1 hx]; norm_num, (hrim.1 hx).le⟩
  have hgrim : ∀ y ∈ plSphere 1, g y ∈ R := fun y hy ↦ hgR ▸ mem_image_of_mem g hy
  have hgr : ∀ y ∈ plSphere 1, χ' (g y) ∈ plSphere 1 := fun y hy ↦ by
    obtain ⟨x, hx, he⟩ := hχs.bijOn.surjOn (hgrim y hy)
    rw [← he, hχinv.1 (plSphere_subset_plBall 1 hx)]
    exact hx
  set w : (Fin 2 → ℝ) → Fin 2 → ℝ := fun y ↦ (τ (χ' (g y))).1
  have hwm : MapsTo w (plSphere 1) (plSphere 1) := fun y hy ↦
    (hτ.bijOn.mapsTo (hshell (hgr y hy))).1
  have hwi : InjOn w (plSphere 1) := fun x hx y hy h ↦ by
    have h' : τ (χ' (g x)) = τ (χ' (g y)) := Prod.ext h (by
      rw [hheight _ (hshell (hgr x hx)), hheight _ (hshell (hgr y hy)), hrim.1 (hgr x hx),
        hrim.1 (hgr y hy)])
    exact hg.bijOn.injOn (plSphere_subset_plBall 1 hx) (plSphere_subset_plBall 1 hy)
      (hχ'.bijOn.injOn (hC.subset (hgrim x hx)) (hC.subset (hgrim y hy))
        (hτ.bijOn.injOn (hshell (hgr x hx)) (hshell (hgr y hy)) h'))
  have hwpl : IsPiecewiseAffineOn w (plSphere 1) :=
    (isPiecewiseAffineOn_continuousAffineMap
      (ContinuousLinearMap.fst ℝ (Fin 2 → ℝ) ℝ).toContinuousAffineMap univ).comp
      (hτ.isPiecewiseAffineOn.comp (hχ'.isPiecewiseAffineOn.comp
        (hg.isPiecewiseAffineOn.mono (plSphere_subset_plBall 1))
        fun y hy ↦ hC.subset (hgrim y hy)) fun y hy ↦ hshell (hgr y hy)) (mapsTo_univ _ _)
  have hfold : ∀ z ∈ Z, (w z.1, 1 / 2 - a * z.2) ∈ Z := fun z hz ↦ by
    refine ⟨hwm hz.1, ?_, ?_⟩ <;> norm_num <;> nlinarith [hz.2.1, hz.2.2]
  set h : (Fin 2 → ℝ) → E := fun x ↦ χ (σ (w (τ x).1, 1 / 2 - a * (τ x).2))
  have hσball : ∀ z ∈ Z, σ z ∈ plBall 2 := fun z hz ↦ Ends.cubeShell_subset (hσ.bijOn.mapsTo hz)
  have hhpl : IsPiecewiseAffineOn h Sh := by
    have h2 : IsPiecewiseAffineOn (fun x ↦ (w (τ x).1, 1 / 2 - a * (τ x).2)) Sh := by
      refine (hwpl.comp ((isPiecewiseAffineOn_continuousAffineMap
        (ContinuousLinearMap.fst ℝ (Fin 2 → ℝ) ℝ).toContinuousAffineMap univ).comp
          hτ.isPiecewiseAffineOn (mapsTo_univ _ _)) fun x hx ↦ (hτ.bijOn.mapsTo hx).1).prodMk ?_
      refine ((isPiecewiseAffineOn_continuousAffineMap
        (ContinuousAffineMap.const ℝ ((Fin 2 → ℝ) × ℝ) (1 / 2 : ℝ) -
          (a • ContinuousLinearMap.snd ℝ (Fin 2 → ℝ) ℝ).toContinuousAffineMap) univ).comp
          hτ.isPiecewiseAffineOn (mapsTo_univ _ _)).congr fun x _ ↦ by simp
    exact hχ.isPiecewiseAffineOn.comp (hσ.isPiecewiseAffineOn.comp h2
      fun x hx ↦ hfold _ (hτ.bijOn.mapsTo hx)) fun x hx ↦ hσball _ (hfold _ (hτ.bijOn.mapsTo hx))
  have hhi : InjOn h Sh := fun x hx y hy he ↦ by
    have hx' := hτ.bijOn.mapsTo hx
    have hy' := hτ.bijOn.mapsTo hy
    obtain ⟨h1, h2⟩ := Prod.mk.inj (hσ.bijOn.injOn (hfold _ hx') (hfold _ hy')
      (hχ.bijOn.injOn (hσball _ (hfold _ hx')) (hσball _ (hfold _ hy')) he))
    exact hτ.bijOn.injOn hx hy (Prod.ext (hwi hx'.1 hy'.1 h1)
      (mul_left_cancel₀ ha.ne' (sub_right_injective h2)))
  have hhnorm : ∀ x ∈ Sh, h x ∈ C ∧ ‖χ' (h x)‖ = 1 - a * (‖x‖ - 1 / 2) := fun x hx ↦ by
    have hz := hfold _ (hτ.bijOn.mapsTo hx)
    refine ⟨hχ.bijOn.mapsTo (hσball _ hz), ?_⟩
    simp only [h]
    rw [hχinv.1 (hσball _ hz), hnorm _ hz]
    simp only [hheight x hx]
    ring
  -- the two pieces
  set f : (Fin 2 → ℝ) → E := fun x ↦ g ((2 : ℝ) • x)
  have hdouble : BijOn (fun x : Fin 2 → ℝ ↦ (2 : ℝ) • x) (closedBall 0 (1 / 2)) (plBall 2) := by
    rw [hball]
    refine InvOn.bijOn (f' := fun x ↦ (1 / 2 : ℝ) • x)
      ⟨fun x _ ↦ by simp [smul_smul], fun x _ ↦ by simp [smul_smul]⟩ (fun x hx ↦ ?_) fun x hx ↦ ?_
    all_goals
      simp only [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs] at hx ⊢
      norm_num at hx ⊢
      linarith
  have hf : IsPiecewiseAffineBijOn f (closedBall 0 (1 / 2)) D :=
    hg.comp (.of_affine (((2 : ℝ) • ContinuousLinearMap.id ℝ (Fin 2 → ℝ)).toContinuousAffineMap)
      (hdouble.congr fun x _ ↦ by simp)) |>.congr fun x _ ↦ by simp [f]
  have hh : IsPiecewiseAffineBijOn h Sh (h '' Sh) := ⟨hhpl, hhi.bijOn_image⟩
  have hinner : ∀ x ∈ Sh, ‖x‖ = 1 / 2 → f x = h x := fun x hx hn ↦ by
    have hy := (hτ.bijOn.mapsTo hx).1
    have h2 : (τ x).2 = 0 := by rw [hheight x hx, hn, sub_self]
    have h3 : (2 : ℝ) • x = (τ x).1 := by
      have := hinv.2 hx
      rw [← Prod.mk.eta (p := τ x), h2, hσ0 _ hy] at this
      conv_lhs => rw [← this, smul_smul]
      norm_num
    have h4 : τ (χ' (g (τ x).1)) = (w (τ x).1, 1 / 2) := Prod.ext rfl (by
      rw [hheight _ (hshell (hgr _ hy)), hrim.1 (hgr _ hy)]; norm_num)
    simp only [f, h, h2, h3, mul_zero, sub_zero]
    rw [← h4, hinv.2 (hshell (hgr _ hy)), hχinv.2 (hC.subset (hgrim _ hy))]
  obtain ⟨j, hjb, hjf, hjh⟩ := IsPiecewiseAffineBijOn.exists_union isClosed_closedBall
    Ends.isCompact_cubeShell.isClosed hf hh (fun x hx ↦ hinner x hx.2
      (le_antisymm (mem_closedBall_zero_iff.1 hx.1) hx.2.1)) fun y hy ↦ by
      obtain ⟨hyD, x, hx, rfl⟩ := hy
      obtain ⟨hxC, hn⟩ := hhnorm x hx
      obtain ⟨z, hz, hze⟩ := hχs.bijOn.surjOn (hDC ⟨hyD, hxC⟩)
      rw [← hze, hχinv.1 (plSphere_subset_plBall 1 hz), hrim.1 hz] at hn
      have hx1 : ‖x‖ = 1 / 2 := by
        have : a * (‖x‖ - 1 / 2) = 0 := by linarith
        linarith [(mul_eq_zero.1 this).resolve_left ha.ne']
      exact ⟨x, ⟨mem_closedBall_zero_iff.2 hx1.le, hx⟩, hinner x hx hx1⟩
  have hcov : closedBall (0 : Fin 2 → ℝ) (1 / 2) ∪ Sh = plBall 2 := by
    ext x
    simp only [hball, mem_union, mem_closedBall_zero_iff, Sh, Ends.cubeShell, mem_ofPred_eq]
    exact ⟨fun h ↦ h.elim (fun h ↦ h.trans (by norm_num)) (·.2),
      fun h ↦ (le_total ‖x‖ (1 / 2)).imp id fun h' ↦ ⟨h', h⟩⟩
  rw [hcov] at hjb
  have himg : j '' plBall 2 = D ∪ h '' Sh := hjb.bijOn.image_eq
  refine ⟨j, himg.symm ▸ hjb, fun x hx ↦ ?_, ?_, ?_, ?_⟩
  · rcases himg.le (mem_image_of_mem j hx) with h' | ⟨z, hz, he⟩
    exacts [.inl h', .inr (he ▸ (hhnorm z hz).1)]
  · refine Set.disjoint_left.2 fun y hy hyP ↦ ?_
    rcases himg.le hy with h' | ⟨z, hz, rfl⟩
    · exact hPR.le_bot ⟨hyP, hDC ⟨h', hPC hyP⟩⟩
    · have h1 := hMP _ hyP
      rw [(hhnorm z hz).2] at h1
      nlinarith [hz.2]
  · rw [hjf.image_eq, hf.bijOn.image_eq]
  · rw [hjf (mem_closedBall_self (by norm_num))]
    simp only [f, smul_zero, hg0]

end Canon.MarkedSphere
