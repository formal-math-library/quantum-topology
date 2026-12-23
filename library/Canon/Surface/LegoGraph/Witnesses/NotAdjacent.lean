/-
Two standard markings of the four-holed sphere which are not neighbours in the graph of moves.
-/
import Canon.BordismPresentation.GenusZero.Witnesses.NonAdjacent

/-!
# Two markings which are no neighbours

On the four-holed sphere a marking with one curve has no S-move: the seam of an S-move closes up
to a circle, and the seams there are arcs.  So the two markings which no twist, braiding or fusion
joins are not adjacent in the graph of all elementary moves.

* `Surface.NotAdjacentWitness.exists_not_adj`: these two markings.
-/

open scoped Manifold ContDiff
open Metric Set Surface Surface.Planar Surface.FusionWitness
open BordismPresentation BordismPresentation.SeamOrientation BordismPresentation.NonAdjacent

noncomputable section

namespace Surface.NotAdjacentWitness

/-- A closed curve which is injective but for its ends is no part of an arc. -/
theorem not_injOn_of_closed {F : ℝ → ℝ} (hF : ContinuousOn F (Icc 0 1)) (he : F 0 = F 1) :
    ¬ InjOn F (Ico 0 1) := by
  intro hinj
  have hne : F 0 ≠ F (1 / 2) := fun e => absurd (hinj (by norm_num) (by norm_num) e) (by norm_num)
  set m := (F 0 + F (1 / 2)) / 2 with hm
  have hmid : m ∈ uIcc (F 0) (F (1 / 2)) := by
    rcases le_total (F 0) (F (1 / 2)) with h | h
    · rw [uIcc_of_le h]; constructor <;> linarith
    · rw [uIcc_of_ge h]; constructor <;> linarith
  obtain ⟨s, hs, hsm⟩ := intermediate_value_uIcc (a := 0) (b := 1 / 2)
    (hF.mono (by rw [uIcc_of_le (by norm_num)]; exact Icc_subset_Icc le_rfl (by norm_num))) hmid
  obtain ⟨t, ht, htm⟩ := intermediate_value_uIcc (a := 1) (b := 1 / 2)
    (hF.mono (by rw [uIcc_of_ge (by norm_num)]; exact Icc_subset_Icc (by norm_num) le_rfl))
    (he ▸ hmid)
  rw [uIcc_of_le (by norm_num)] at hs
  rw [uIcc_of_ge (by norm_num)] at ht
  have h2 : m ≠ F (1 / 2) := fun e => hne (by linarith)
  have hs' : s < 1 / 2 := lt_of_le_of_ne hs.2 fun e => h2 (e ▸ hsm.symm)
  have ht' : t < 1 := lt_of_le_of_ne ht.2 fun e => hne (by
    have := e ▸ htm
    linarith)
  have := hinj ⟨hs.1, by linarith⟩ ⟨by linarith [ht.1], ht'⟩ (hsm.trans htm.symm)
  linarith [ht.1]

theorem leftPoint_mem : leftPoint ∈ holeCircle (-1) := by
  rw [holeCircle, mem_sphere, dist_eq_norm,
    show leftPoint - -1 = -(Complex.I / 2) by rw [leftPoint]; ring]
  simp

theorem rightPoint_mem : rightPoint ∈ holeCircle 1 := by
  rw [holeCircle, mem_sphere, dist_eq_norm,
    show rightPoint - 1 = -(Complex.I / 2) by rw [rightPoint]; ring]
  simp

/-- There is no S-move from the markings with arcs in both pieces of the four-holed sphere. -/
theorem not_isSMove {a : ℂ ≃ₜ ℂ} (ha : IsPrechart a) {M M' : Marking eSurface}
    (hM : M.toClass = (marking ha).toClass) : ¬ M.IsSMove M' := by
  rintro ⟨c, hc, φ, ⟨⟨hφc, hinj, ⟨x, -, hU⟩, -, -, hv⟩, hs⟩, hh, -⟩
  obtain ⟨k, -, i⟩ := PantsMoves.exists_isImage_of_toClass_eq hM.symm
  have hcont : ContinuousOn φ (segment ℝ leftPoint rightPoint) := hφc.mono
    (PantsModel.carrier_eq ▸
      (PantsModel.seams_subset isPantsSeams_standardSeams (by simp [standardSeams])).1)
  -- the two holes share the point of the curve
  have hlr : φ leftPoint = φ rightPoint := by
    have hon : φ leftPoint ∈ c ∧ φ rightPoint ∈ c := by
      constructor
      · exact (hh (-1) (by simp [pantsHoles])).subset (mem_image_of_mem _ leftPoint_mem)
      · exact (hh 1 (by simp [pantsHoles])).subset (mem_image_of_mem _ rightPoint_mem)
    obtain ⟨p, -, hu⟩ := M.existsUnique_point c hc
    have hpt : ∀ z ∈ vertices 2 pantsHoles, φ z ∈ c → φ z ∈ M.points := fun z hz hzc =>
      (hv hz).resolve_right fun hm =>
        disjoint_left.1 (M.disjoint_boundary c hc) hzc (eSurface.markedPoints_subset hm)
    exact (hu _ ⟨hpt _ (by simp [PantsModel.vertices_eq]) hon.1, hon.1⟩).trans
      (hu _ ⟨hpt _ (by simp [PantsModel.vertices_eq]) hon.2, hon.2⟩).symm
  let p : ℝ → ℂ := fun t => AffineMap.lineMap leftPoint rightPoint t
  have hp : ∀ t ∈ Ioo (0 : ℝ) 1, p t ∈ openHoledDisc 2 pantsHoles := fun t ht => by
    have hre : (p t).re = 2 * t - 1 ∧ (p t).im = -1 / 2 := by
      constructor <;> simp [p, AffineMap.lineMap_apply_module, leftPoint, rightPoint] <;> ring
    have key : ∀ (w : ℂ) (r : ℝ), 0 ≤ r → r ^ 2 < w.re * w.re + w.im * w.im → r < ‖w‖ :=
      fun w r hr hw => by
        rw [← Complex.normSq_apply, ← Complex.sq_norm] at hw
        nlinarith [norm_nonneg w]
    rw [mem_openHoledDisc_pants]
    refine ⟨?_, key _ _ (by norm_num) ?_, key _ _ (by norm_num) ?_⟩
    · have := Complex.norm_le_abs_re_add_abs_im (p t)
      rw [hre.1, hre.2] at this
      have : |2 * t - 1| ≤ 1 := abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
      norm_num at *
      linarith
    all_goals
      simp [hre.1, hre.2]
      nlinarith [ht.1, ht.2]
  -- the seam between the two holes is one of the arcs
  have hseg : segment ℝ leftPoint rightPoint = p '' Icc 0 1 := segment_eq_image_lineMap ℝ _ _
  have hA : φ '' segment ℝ leftPoint rightPoint ∈ M.seams := by
    have := mem_image_of_mem (fun s => φ '' s)
      (show segment ℝ leftPoint rightPoint ∈ standardSeams by simp [standardSeams])
    rw [← hs] at this
    exact this.1
  rw [i.2.2] at hA
  obtain ⟨B, hB, hBA⟩ := hA
  obtain ⟨j, hj⟩ := (mem_seams_iff ha).1 hB
  obtain ⟨χ, hχ, hsub⟩ : ∃ χ : ℂ ≃ₜ ℂ, lift '' (χ '' edge j) = B ∧
      χ '' edge j ⊆ sphere4.carrier := by
    have hsub : ∀ {ψ : ℂ ≃ₜ ℂ} {W W' : Set ℂ}, IsCut fusionCurve fusionPoint W W' →
        IsPiece ψ W fusionCurve fusionPoint → a.trans ψ '' edge j ⊆ sphere4.carrier :=
      fun hcut hψ => subset_carrier_seam ha hcut hψ j
    rcases hj with hj | hj
    · exact ⟨_, hj, hsub isCut_fusion isPiece_inner⟩
    · exact ⟨_, hj, hsub (isCut_symm isCut_fusion) isPiece_outer⟩
  -- its coordinate
  let A := corner (j + 1)
  let D := corner (j + 2) - A
  have hD : D ≠ 0 := sub_ne_zero.2 fun e =>
    (show ∀ j : Fin 3, j + 2 ≠ j + 1 by decide) j (PantsParity.corner_injective e)
  let u : Sphere4 → ℝ := fun y => ((χ.symm ((k.symm y : Sphere4) : ℂ) - A) / D).re
  have huc : Continuous u := Complex.continuous_re.comp (((χ.symm.continuous.comp
    (continuous_subtype_val.comp k.symm.continuous)).sub continuous_const).div_const _)
  have hu : InjOn u (φ '' segment ℝ leftPoint rightPoint) := by
    rw [← hBA, ← hχ]
    rintro _ ⟨_, ⟨_, ⟨z, hz, rfl⟩, rfl⟩, rfl⟩ _ ⟨_, ⟨_, ⟨w, hw, rfl⟩, rfl⟩, rfl⟩ e
    have hval : ∀ z ∈ edge j, u (k (lift (χ z))) = ((z - A) / D).re := fun z hz => by
      simp only [u, Homeomorph.symm_apply_apply,
        FusionWitness.val_lift (hsub (mem_image_of_mem χ hz))]
    rw [hval z hz, hval w hw] at e
    have hline : ∀ z ∈ edge j, z = A + (((z - A) / D).re : ℂ) * D := by
      intro z hz
      rw [edge, segment_eq_image_lineMap] at hz
      obtain ⟨t, -, rfl⟩ := hz
      have : (AffineMap.lineMap (corner (j + 1)) (corner (j + 2)) t - A) / D = (t : ℂ) := by
        rw [div_eq_iff hD, AffineMap.lineMap_apply_module', Complex.real_smul]
        simp [A, D]
      rw [this, Complex.ofReal_re, AffineMap.lineMap_apply_module', Complex.real_smul]
      simp [A, D]
      ring
    rw [hline z hz, hline w hw, e]
  refine not_injOn_of_closed (F := fun t => u (φ (p t))) ?_ ?_ ?_
  · exact huc.comp_continuousOn (hcont.comp AffineMap.lineMap_continuous.continuousOn
      fun t ht => hseg ▸ mem_image_of_mem p ht)
  · simp [p, hlr]
  intro s hs t ht e
  have hmem : ∀ t ∈ Ico (0 : ℝ) 1, φ (p t) ∈ φ '' segment ℝ leftPoint rightPoint := fun t ht =>
    mem_image_of_mem _ (hseg ▸ mem_image_of_mem p ⟨ht.1, ht.2.le⟩)
  have e' := hu (hmem s hs) (hmem t ht) e
  have hon : φ leftPoint ∈ c :=
    (hh (-1) (by simp [pantsHoles])).subset (mem_image_of_mem _ leftPoint_mem)
  have hoff : ∀ t ∈ Ioo (0 : ℝ) 1, φ (p t) ≠ φ leftPoint := fun t ht he =>
    have hout : φ (p t) ∈ ((𝓡∂ 2).boundary Sphere4 ∪ ⋃₀ M.curves)ᶜ :=
      connectedComponentIn_subset _ _ (hU ▸ mem_image_of_mem φ (hp t ht))
    hout (Or.inr (mem_sUnion_of_mem (he ▸ hon) hc))
  have hp0 : p 0 = leftPoint := AffineMap.lineMap_apply_zero _ _
  rcases hs.1.eq_or_lt with rfl | hs0 <;> rcases ht.1.eq_or_lt with rfl | ht0
  · rfl
  · exact absurd (by rw [hp0] at e'; exact e'.symm) (hoff t ⟨ht0, ht.2⟩)
  · exact absurd (by rw [hp0] at e'; exact e') (hoff s ⟨hs0, hs.2⟩)
  · exact AffineMap.lineMap_injective ℝ (fun h => by
      have := congrArg Complex.re h
      simp [leftPoint, rightPoint] at this
      norm_num at this) (hinj (hp s ⟨hs0, hs.2⟩) (hp t ⟨ht0, ht.2⟩) e')

/-- Two different vertices of the four-holed sphere with the same curve are not adjacent. -/
theorem exists_not_adj : ∃ (a b : StandardMarkingClass eSurface) (M N : Marking eSurface),
    M.toClass = a.toMarkingClass ∧ N.toClass = b.toMarkingClass ∧ M.curves = N.curves ∧
      a ≠ b ∧ ¬ (legoGraph eSurface).Adj a b := by
  let X := marking isPrechart_refl
  let Y := marking isPrechart_halfTwist
  have h1 : ∀ j, Homeomorph.refl ℂ (corner j) = halfTwistHomeo (corner (Equiv.swap 0 2 j)) :=
    fun j => by
      rw [coe_halfTwistHomeo, PantsParity.halfTwist_corner, Equiv.swap_apply_self]
      rfl
  have h2 : ∀ j, halfTwistHomeo (corner j) = Homeomorph.refl ℂ (corner (Equiv.swap 0 2 j)) :=
    fun j => by rw [coe_halfTwistHomeo, PantsParity.halfTwist_corner]; rfl
  have hne : X.toClass ≠ Y.toClass := fun e => by
    obtain ⟨k, hk, i⟩ := PantsMoves.exists_isImage_of_toClass_eq e
    exact false_of_inner_or_outer hk
      (singleton_eq_singleton_iff.1 (i.2.1.trans image_singleton)).symm
      isPrechart_refl isPrechart_halfTwist h1 (fun j => ⟨_, (h2 j).trans rfl⟩)
      (Or.inl fun m => i.2.2 ▸ mem_image_of_mem _ ((mem_seams_iff _).2 ⟨m, Or.inl rfl⟩))
  refine ⟨⟨_, X, rfl, isStandard_marking _⟩, ⟨_, Y, rfl, isStandard_marking _⟩, X, Y, rfl, rfl,
    rfl, fun e => hne (congrArg Subtype.val e), fun h => ?_⟩
  simp only [legoGraph] at h
  obtain ⟨-, ⟨M, M', hM, hM', hm⟩ | ⟨M, M', hM, hM', hm⟩⟩ := h
  · rcases hm with hm | hm | hm | hm
    · exact not_move _ _ h1 (fun j => ⟨_, (h2 j).trans rfl⟩) (fun j => ⟨j, rfl⟩) hM hM' (Or.inl hm)
    · exact not_move _ _ h1 (fun j => ⟨_, (h2 j).trans rfl⟩) (fun j => ⟨j, rfl⟩) hM hM'
        (Or.inr (Or.inl hm))
    · exact not_move _ _ h1 (fun j => ⟨_, (h2 j).trans rfl⟩) (fun j => ⟨j, rfl⟩) hM hM'
        (Or.inr (Or.inr hm))
    · exact not_isSMove _ hM hm
  · have := not_move _ _ h2 (fun j => ⟨j, rfl⟩)
      (fun j => ⟨Equiv.swap 0 2 j, by rw [h2, Equiv.swap_apply_self]; rfl⟩) hM hM'
    rcases hm with hm | hm | hm | hm
    · exact this (Or.inl hm)
    · exact this (Or.inr (Or.inl hm))
    · exact this (Or.inr (Or.inr hm))
    · exact not_isSMove _ hM hm

end Surface.NotAdjacentWitness
