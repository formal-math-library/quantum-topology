/-
Loops of bijections of the square with a given motion of the rim.
-/
import Canon.Lemmas.Topology.LogChange
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.MarkedSphere.TwoPoints
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.MarkedSphere.Perimeter
import Canon.Bridge.Proofs.PiecewiseLinear.Ends.Shell

/-!
# Loops of bijections of the square

A loop of piecewise-affine bijections of the rim of the square is the trace on the rim of a loop of
bijections of the square, piecewise affine in the point and the time together, which keep the
distance from the centre.  The motion of the rim spreads inwards, and the twist which it leaves at
the end is undone by shrinking it to the centre.  Every point but the centre turns round it as a
point of the rim does.

## Main results

* `Canon.MarkedSphere.exists_disc_loop`: the loop.
* `Canon.MarkedSphere.logChange_eq_logChange_rim`: the turning.
-/

noncomputable section

open Set Topology Metric

namespace Canon.MarkedSphere

/-- **The loop of the square.** -/
theorem exists_disc_loop {ρ : (Fin 2 → ℝ) × ℝ → Fin 2 → ℝ} (hρ : IsFamily (plSphere 1) ρ)
    (hend : ∀ y ∈ plSphere 1, ρ (y, 0) = y ∧ ρ (y, 1) = y) :
    ∃ K, IsFamily (plBall 2) K ∧ (∀ x ∈ plBall 2, K (x, 0) = x ∧ K (x, 1) = x) ∧
      (∀ x ∈ plBall 2, ∀ t ∈ Icc (0 : ℝ) 1, ‖K (x, t)‖ = ‖x‖) ∧
      ∀ y ∈ plSphere 1, ∀ t ∈ Icc (0 : ℝ) 1, K (y, t) = ρ (y, t) := by
  classical
  have hball : plBall 2 = closedBall (0 : Fin 2 → ℝ) 1 := plBall_eq_closedBall 2
  have hrim : ∀ {x : Fin 2 → ℝ}, x ∈ plSphere 1 ↔ ‖x‖ = 1 := fun {x} ↦ by
    rw [plSphere_eq_sphere, mem_sphere_zero_iff_norm]
  have h0I : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1I : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  obtain ⟨σ, τ, hσ, hτ, hinv, -, hnorm⟩ :=
    Ends.exists_shell_chart (m := 1) (ε := 1 / 2) (by norm_num) (by norm_num)
  set Z : Set ((Fin 2 → ℝ) × ℝ) := plSphere 1 ×ˢ Icc 0 (1 - 1 / 2)
  set Sh := Ends.cubeShell 1 (1 / 2)
  have hheight : ∀ x ∈ Sh, (τ x).2 = ‖x‖ - 1 / 2 := fun x hx ↦ by
    have := hnorm _ (hτ.bijOn.mapsTo hx)
    rw [hinv.2 hx] at this
    linarith
  have htop : ∀ y ∈ plSphere 1, (y, (1 / 2 : ℝ)) ∈ Z := fun y hy ↦
    ⟨hy, by norm_num, by norm_num⟩
  have hshell : plSphere 1 ⊆ Sh := fun x hx ↦ by
    have := hrim.1 hx
    exact ⟨by rw [this]; norm_num, this.le⟩
  -- the rim read in the coordinates of the shell
  set p : (Fin 2 → ℝ) → Fin 2 → ℝ := fun y ↦ σ (y, 1 / 2)
  set p' : (Fin 2 → ℝ) → Fin 2 → ℝ := fun x ↦ (τ x).1
  have hτrim : ∀ x ∈ plSphere 1, τ x = (p' x, 1 / 2) := fun x hx ↦
    Prod.ext rfl (by rw [hheight x (hshell hx), hrim.1 hx]; norm_num)
  have hpm : MapsTo p (plSphere 1) (plSphere 1) := fun y hy ↦
    hrim.2 (by rw [hnorm _ (htop y hy)]; norm_num)
  have hp'm : MapsTo p' (plSphere 1) (plSphere 1) := fun x hx ↦
    (hτ.bijOn.mapsTo (hshell hx)).1
  have hpp' : InvOn p' p (plSphere 1) (plSphere 1) := by
    refine ⟨fun y hy ↦ congrArg Prod.fst (hinv.1 (htop y hy)), fun x hx ↦ ?_⟩
    show σ (p' x, 1 / 2) = x
    rw [← hτrim x hx, hinv.2 (hshell hx)]
  have hp : IsPiecewiseAffineBijOn p (plSphere 1) (plSphere 1) :=
    ⟨hσ.isPiecewiseAffineOn.comp ((isPiecewiseAffineOn_continuousAffineMap
      ((ContinuousAffineMap.id ℝ (Fin 2 → ℝ)).prod (ContinuousAffineMap.const ℝ _ (1 / 2 : ℝ)))
      _).congr fun y _ ↦ by simp) fun y hy ↦ htop y hy, hpp'.bijOn hpm hp'm⟩
  have hp' : IsPiecewiseAffineBijOn p' (plSphere 1) (plSphere 1) :=
    ⟨((isPiecewiseAffineOn_continuousAffineMap
      (ContinuousLinearMap.fst ℝ (Fin 2 → ℝ) ℝ).toContinuousAffineMap univ).comp
        (hτ.isPiecewiseAffineOn.mono hshell) (mapsTo_univ _ _)), hpp'.symm.bijOn hp'm hpm⟩
  set ρ' : (Fin 2 → ℝ) × ℝ → Fin 2 → ℝ := fun z ↦ p' (ρ (p z.1, z.2))
  have hρ' : IsFamily (plSphere 1) ρ' := hρ.transport hp' hp
  have hρ'0 : ∀ y ∈ plSphere 1, ρ' (y, 0) = y := fun y hy ↦ by
    simp only [ρ', (hend _ (hpm hy)).1, hpp'.1 hy]
  -- the motion spreads inwards
  set u : (Fin 2 → ℝ) × ℝ → ℝ := fun z ↦ max 0 (z.2 + 2 * (τ z.1).2 - 1)
  have hu : ∀ z ∈ Sh ×ˢ Icc (0 : ℝ) 1, u z ∈ Icc (0 : ℝ) 1 := fun z hz ↦ by
    refine ⟨le_max_left _ _, max_le zero_le_one ?_⟩
    rw [hheight _ hz.1]
    linarith [hz.1.2, hz.2.2]
  set C : (Fin 2 → ℝ) × ℝ → Fin 2 → ℝ := fun z ↦ σ (ρ' ((τ z.1).1, u z), (τ z.1).2)
  have hfst : IsPiecewiseAffineOn (fun z : (Fin 2 → ℝ) × ℝ ↦ z.1) (Sh ×ˢ Icc 0 1) :=
    isPiecewiseAffineOn_continuousAffineMap
      (ContinuousLinearMap.fst ℝ (Fin 2 → ℝ) ℝ).toContinuousAffineMap _
  have hτz : IsPiecewiseAffineOn (fun z : (Fin 2 → ℝ) × ℝ ↦ τ z.1) (Sh ×ˢ Icc 0 1) :=
    hτ.isPiecewiseAffineOn.comp hfst fun z hz ↦ hz.1
  have hτ1 : IsPiecewiseAffineOn (fun z : (Fin 2 → ℝ) × ℝ ↦ (τ z.1).1) (Sh ×ˢ Icc 0 1) :=
    (isPiecewiseAffineOn_continuousAffineMap
      (ContinuousLinearMap.fst ℝ (Fin 2 → ℝ) ℝ).toContinuousAffineMap univ).comp hτz
      (mapsTo_univ _ _)
  have hτ2 : IsPiecewiseAffineOn (fun z : (Fin 2 → ℝ) × ℝ ↦ (τ z.1).2) (Sh ×ˢ Icc 0 1) :=
    (isPiecewiseAffineOn_continuousAffineMap
      (ContinuousLinearMap.snd ℝ (Fin 2 → ℝ) ℝ).toContinuousAffineMap univ).comp hτz
      (mapsTo_univ _ _)
  have hupl : IsPiecewiseAffineOn u (Sh ×ˢ Icc 0 1) := by
    refine IsPiecewiseAffineOn.max ((isPiecewiseAffineOn_continuousAffineMap
      (ContinuousAffineMap.const ℝ ((Fin 2 → ℝ) × ℝ) (0 : ℝ)) _).congr fun _ _ ↦ rfl) ?_
    refine (Ends.isPiecewiseAffineOn_affine_comp
      ((ContinuousLinearMap.fst ℝ ℝ ℝ +
        (2 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ).toContinuousAffineMap -
          ContinuousAffineMap.const ℝ (ℝ × ℝ) 1)
      ((isPiecewiseAffineOn_continuousAffineMap
        (ContinuousLinearMap.snd ℝ (Fin 2 → ℝ) ℝ).toContinuousAffineMap _).prodMk hτ2)).congr
      fun z _ ↦ by simp
  have hCpl : IsPiecewiseAffineOn C (Sh ×ˢ Icc 0 1) :=
    hσ.isPiecewiseAffineOn.comp ((hρ'.isPiecewiseAffineOn.comp (hτ1.prodMk hupl) fun z hz ↦
      mk_mem_prod (hτ.bijOn.mapsTo hz.1).1 (hu z hz)).prodMk hτ2) fun z hz ↦
        mk_mem_prod ((hρ'.bijOn_level (hu z hz)).mapsTo (hτ.bijOn.mapsTo hz.1).1)
          (hτ.bijOn.mapsTo hz.1).2
  have hC : IsFamily Sh C := by
    refine .of_levels hCpl fun t ht ↦ ?_
    have hut : ∀ z ∈ Z, max 0 (t + 2 * z.2 - 1) ∈ Icc (0 : ℝ) 1 := fun z hz ↦
      ⟨le_max_left _ _, max_le zero_le_one (by linarith [ht.2, hz.2.2])⟩
    have hmid : BijOn (fun z ↦ (ρ' (z.1, max 0 (t + 2 * z.2 - 1)), z.2)) Z Z := by
      refine ⟨fun z hz ↦ ⟨(hρ'.bijOn_level (hut z hz)).mapsTo hz.1, hz.2⟩,
        fun z hz w hw h ↦ ?_, fun w hw ↦ ?_⟩
      · obtain ⟨h1, h2⟩ := Prod.mk.inj h
        refine Prod.ext ((hρ'.bijOn_level (hut z hz)).injOn hz.1 hw.1 ?_) h2
        simpa only [← h2] using h1
      · obtain ⟨y, hy, hyw⟩ := (hρ'.bijOn_level (hut w hw)).surjOn hw.1
        exact ⟨(y, w.2), ⟨hy, hw.2⟩, Prod.ext hyw rfl⟩
    exact hσ.bijOn.comp (hmid.comp hτ.bijOn)
  have hCnorm : ∀ x ∈ Sh, ∀ t ∈ Icc (0 : ℝ) 1, ‖C (x, t)‖ = ‖x‖ := fun x hx t ht ↦ by
    have hm := hτ.bijOn.mapsTo hx
    rw [hnorm _ (show (ρ' ((τ x).1, u (x, t)), (τ x).2) ∈ Z from
      ⟨(hρ'.bijOn_level (hu (x, t) ⟨hx, ht⟩)).mapsTo hm.1, hm.2⟩)]
    simp only [hheight x hx, add_sub_cancel]
  have hCrest : ∀ x ∈ Sh, ∀ t, u (x, t) = 0 → C (x, t) = x := fun x hx t h ↦ by
    simp only [C, h, hρ'0 _ (hτ.bijOn.mapsTo hx).1, hinv.2 hx]
  have hcov : closedBall (0 : Fin 2 → ℝ) (1 / 2) ∪ Sh = plBall 2 := by
    ext x
    simp only [hball, mem_union, mem_closedBall_zero_iff, Sh, Ends.cubeShell, mem_ofPred_eq]
    exact ⟨fun h ↦ h.elim (fun h ↦ h.trans (by norm_num)) (·.2),
      fun h ↦ (le_total ‖x‖ (1 / 2)).imp id fun h' ↦ ⟨h', h⟩⟩
  obtain ⟨G, hG, hGC, hGid⟩ := hC.exists_extend Ends.isCompact_cubeShell.isClosed
    (isClosed_closedBall (x := (0 : Fin 2 → ℝ)) (ε := 1 / 2))
    (union_comm _ _ ▸ hcov) fun x hx t ht ↦ by
      refine hCrest x hx.1 t (max_eq_left ?_)
      have : ‖x‖ = 1 / 2 := le_antisymm (mem_closedBall_zero_iff.1 hx.2) hx.1.1
      rw [hheight x hx.1, this]
      linarith [ht.2]
  have hG0 : ∀ x ∈ plBall 2, G (x, 0) = x := fun x hx ↦ by
    rcases hcov.ge hx with h | h
    · exact hGid x h 0 h0I
    · rw [hGC (mk_mem_prod h h0I), hCrest x h 0 (max_eq_left ?_)]
      rw [hheight x h]
      linarith [h.2]
  have hGnorm : ∀ x ∈ plBall 2, ∀ t ∈ Icc (0 : ℝ) 1, ‖G (x, t)‖ = ‖x‖ := fun x hx t ht ↦ by
    rcases hcov.ge hx with h | h
    · rw [hGid x h t ht]
    · rw [hGC (mk_mem_prod h ht), hCnorm x h t ht]
  have hGrim : ∀ x ∈ plSphere 1, ∀ t ∈ Icc (0 : ℝ) 1, G (x, t) = ρ (x, t) := fun x hx t ht ↦ by
    have hu1 : u (x, t) = t := by
      simp only [u, hτrim x hx]
      rw [max_eq_right (by linarith [ht.1])]
      ring
    rw [hGC (mk_mem_prod (hshell hx) ht)]
    simp only [C, hu1, hτrim x hx, ρ', hpp'.2 hx]
    exact hpp'.2 ((hρ.bijOn_level ht).mapsTo hx)
  -- the twist left at the end is shrunk
  set e : (Fin 2 → ℝ) → Fin 2 → ℝ := fun x ↦ if ‖x‖ ≤ 1 then G (x, 1) else x
  have heG : ∀ x ∈ plBall 2, e x = G (x, 1) := fun x hx ↦
    if_pos (mem_closedBall_zero_iff.1 (hball ▸ hx))
  have henorm : ∀ x, ‖e x‖ = ‖x‖ := fun x ↦ by
    simp only [e]
    split_ifs with h
    · exact hGnorm x (hball ▸ mem_closedBall_zero_iff.2 h) 1 h1I
    · rfl
  have heout : ∀ x, 1 ≤ ‖x‖ → e x = x := fun x hx ↦ by
    simp only [e]
    split_ifs with h
    · have hx1 : x ∈ plSphere 1 := hrim.2 (h.antisymm hx)
      rw [hGrim x hx1 1 h1I, (hend x hx1).2]
    · rfl
  have hebij : IsPiecewiseAffineBijOn e (closedBall 0 1) (closedBall 0 1) :=
    hball ▸ (hG.isPiecewiseAffineBijOn_level h1I).congr fun x hx ↦ heG x hx
  obtain ⟨H, hH0, hH1, hHout, hHt, hHfam⟩ := exists_shrinking hebij heout one_pos
  have hH : IsFamily (plBall 2) H := hball ▸ hHfam 1 le_rfl
  have hHnorm : ∀ x t, t ∈ Icc (0 : ℝ) 1 → ‖H (x, t)‖ = ‖x‖ := fun x t _ ↦ by
    rcases eq_or_ne t 0 with rfl | h
    · rw [hH0]
    · rw [hHt t h x, norm_smul, henorm, norm_smul, ← mul_assoc, norm_inv,
        mul_inv_cancel₀ (norm_ne_zero_iff.2 h), one_mul]
  obtain ⟨L, hL, hLH⟩ := hH.exists_inverse (IsConvexUnion.of_convex (convex_plBall 2)
    (isCompact_plBall 2))
  have hLm : ∀ x ∈ plBall 2, ∀ t ∈ Icc (0 : ℝ) 1, L (x, t) ∈ plBall 2 := fun x hx t ht ↦
    (hL.bijOn_level ht).mapsTo hx
  refine ⟨fun z ↦ G (L z, z.2), hG.comp hL, fun x hx ↦ ⟨?_, ?_⟩, fun x hx t ht ↦ ?_,
    fun y hy t ht ↦ ?_⟩
  · have h := (hLH x hx 0 h0I).1
    rw [hH0] at h
    simp only [h, hG0 x hx]
  · simp only
    rw [← heG _ (hLm x hx 1 h1I), ← hH1, (hLH x hx 1 h1I).2]
  · simp only
    rw [hGnorm _ (hLm x hx t ht) t ht, ← hHnorm (L (x, t)) t ht, (hLH x hx t ht).2]
  · have h := (hLH y (plSphere_subset_plBall 1 hy) t ht).1
    rw [hHout t ht y (hrim.1 hy).ge] at h
    simp only [h, hGrim y hy t ht]

/-- **The turning.**  A loop of maps of the square which keep the distance from the centre turns
every point round the centre as it turns the point of the rim on the same ray. -/
theorem logChange_eq_logChange_rim {K : (Fin 2 → ℝ) × ℝ → Fin 2 → ℝ}
    (hK : ContinuousOn K (plBall 2 ×ˢ Icc 0 1))
    (hend : ∀ x ∈ plBall 2, K (x, 0) = K (x, 1))
    (hnorm : ∀ x ∈ plBall 2, ∀ t ∈ Icc (0 : ℝ) 1, ‖K (x, t)‖ = ‖x‖) {x : Fin 2 → ℝ}
    (hx : x ∈ plBall 2) (hx0 : x ≠ 0) :
    Complex.logChange (fun t : unitInterval ↦ toComplex (K (x, (t : ℝ)))) =
      Complex.logChange (fun t : unitInterval ↦ toComplex (K (‖x‖⁻¹ • x, (t : ℝ)))) := by
  have hn : 0 < ‖x‖ := norm_pos_iff.2 hx0
  have hn1 : ‖x‖ ≤ 1 := by
    rwa [plBall_eq_closedBall, mem_closedBall_zero_iff] at hx
  set c : ℝ → ℝ := fun s ↦ (1 - s) + s * ‖x‖⁻¹
  have hinv : 1 ≤ ‖x‖⁻¹ := (one_le_inv₀ hn).2 hn1
  have hc : ∀ s ∈ Icc (0 : ℝ) 1, 0 < c s ∧ c s * ‖x‖ ≤ 1 := fun s hs ↦ by
    refine ⟨by nlinarith [hs.1, hs.2], ?_⟩
    have : c s * ‖x‖ = (1 - s) * ‖x‖ + s := by simp only [c]; field_simp
    nlinarith [hs.1, hs.2]
  set G : unitInterval × unitInterval → ℂ := fun p ↦
    toComplex (K (c (p.1 : ℝ) • x, (p.2 : ℝ)))
  have hmem : ∀ p : unitInterval × unitInterval,
      (c (p.1 : ℝ) • x, (p.2 : ℝ)) ∈ plBall 2 ×ˢ Icc (0 : ℝ) 1 := fun p ↦ by
    refine ⟨?_, p.2.2⟩
    rw [plBall_eq_closedBall, mem_closedBall_zero_iff, norm_smul,
      Real.norm_of_nonneg (hc _ p.1.2).1.le]
    exact (hc _ p.1.2).2
  have hGc : Continuous G :=
    toComplex.continuous.comp (hK.comp_continuous (by simp only [c]; fun_prop) hmem)
  have hG0 : ∀ p, G p ≠ 0 := fun p he ↦ by
    have h := hnorm _ (hmem p).1 _ p.2.2
    rw [toComplex.injective (he.trans (map_zero toComplex).symm), norm_zero, eq_comm,
      norm_eq_zero] at h
    exact smul_ne_zero (hc _ p.1.2).1.ne' hx0 h
  have hside := Complex.logChange_boundary hGc hG0
  have hbot : (fun s : unitInterval ↦ G (s, 0)) = fun s : unitInterval ↦ G (s, 1) :=
    funext fun s ↦ by simp only [G, Set.Icc.coe_zero, Set.Icc.coe_one, hend _ (hmem (s, 0)).1]
  rw [hbot, add_comm (Complex.logChange fun u ↦ G (0, u)), add_right_inj] at hside
  have hleft : (fun t : unitInterval ↦ toComplex (K (x, (t : ℝ)))) = fun u ↦ G (0, u) := by
    simp [G, c]
  have hright : (fun t : unitInterval ↦ toComplex (K (‖x‖⁻¹ • x, (t : ℝ)))) =
      fun u ↦ G (1, u) := by
    simp [G, c]
  rw [hleft, hright, hside]

end Canon.MarkedSphere
