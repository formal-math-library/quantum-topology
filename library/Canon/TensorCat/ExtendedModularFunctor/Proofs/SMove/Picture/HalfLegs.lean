/-
The legs of the first ball as the data of a lower half.
-/
import Canon.TensorCat.ExtendedModularFunctor.Proofs.SMove.Picture.HalfSquares
import Canon.TensorCat.ExtendedModularFunctor.Proofs.SMove.Picture.LegHeights

/-!
# The lower half of the picture

The three legs of the first ball run up from its coupon to the cut below the crossings in the
plane `x = 1 / 2`, in their order, two in the left half and one in the right quarter where they
are between the cuts, and framed to the front at the cuts.

## Main results

* `BordismPresentation.ModularFunctor.hasFrontFraming_slabLeg_lower`.
* `BordismPresentation.ModularFunctor.exists_halfData_legs`.
-/

open scoped ContDiff Topology
open Set Filter RibbonGraphB
open DGGPR (sqRadius)

noncomputable section

namespace BordismPresentation.ModularFunctor

/-- Below the crossings, beyond the cone, the framing of a leg of the first ball is to the front up
to the velocity. -/
theorem hasFrontFraming_slabLeg_lower (k : Fin 3) {s : ℝ} (hs : s ∈ Ioo (17 / 16 : ℝ) 2)
    (hL : sphereLog (hopfLeg k s) ∈ Icc (-(7 / 100)) (crossingHeight - 1 / 10)) :
    HasFrontFraming (slabLeg k) (slabLegFraming k) s := by
  have hc := crossingHeight_bounds
  obtain ⟨V, N, m, hV, hN, hN1, hN2, hν⟩ : ∃ (V N : ℝ × ℝ × ℝ) (m : ℝ),
      HasDerivAt (slabLeg k) V s ∧ 0 < N.1 ∧ N.2.1 = 0 ∧ N.2.2 = 0 ∧
      HasDerivAt (fun a => slabCoord (hopfChart holeMotion (a, holePlace k, s)))
        (N + m • V) (1 / 2) := by
    rcases fin_three_cases k with rfl | hk
    · simp only [Fin.val_zero] at hL
      obtain ⟨V, N, m, hV, -, hN, hN1, hN2, hν⟩ := exists_frame_hopfLeg_zero_middle
        ⟨hs.1, hs.2.le⟩ ⟨hL.1, by linarith [hL.2]⟩
      exact ⟨V, N, m, hV, hN, hN1, hN2, hν⟩
    · obtain ⟨V, N, m, hV, -, hN, hN2, hN1, hν⟩ :=
        exists_frame_hopfLeg_middle hk hs ⟨hL.1, by linarith [hL.2]⟩
      exact ⟨V, N, m, hV, hN, hN1 (Or.inl hL.2), hN2, hν⟩
  refine ⟨N.1, hN, m, ?_⟩
  have hp : legPath k s = (1 / 2, holePlace k, s) := legPath_of_ge k (by linarith [hs.1])
  have hF : HasDerivAt (fun a => (slabCoord ∘ hopfChart holeMotion) (a, holePlace k, s))
      (slabLegFraming k s) (1 / 2) :=
    HasFDerivAt.comp_hasDerivAt_of_eq (1 / 2 : ℝ)
      (differentiableAt_slabCoord_hopfChart k s
        ⟨by linarith [hs.1], by linarith [hs.2]⟩).hasFDerivAt
      ((hasDerivAt_id (1 / 2 : ℝ)).prodMk (hasDerivAt_const (1 / 2 : ℝ) (holePlace k, s))) hp
  rw [hF.unique hν, hV.deriv]
  congr 1
  simp [Prod.ext_iff, hN1, hN2]

/-- A leg of the first ball at a height from the lower cut on is beyond the cone. -/
theorem gt_of_lowCut_le (k : Fin 3) {t : ℝ} (ht : 0 < t) (h : 1 / 8 ≤ (slabLeg k t).2.2) :
    9 / 8 < t := by
  by_contra h'
  rw [(slabLeg_height_small k ⟨ht, not_lt.1 h'⟩).1] at h
  nlinarith [not_lt.1 h']

/-- **The legs of the first ball are the data of a lower half.** -/
theorem exists_halfData_legs : ∃ (b x : Fin 3 → ℝ),
    IsHalfData true (fun _ => 7 / 12) b (fun k => slabLeg k) (fun k => slabLegFraming k)
      firstPlaque x ∧ ∀ k, b k < 11 / 6 := by
  choose b c hb hbc hc hT hL using exists_leg_crossing
  have hb' : ∀ k, b k < 11 / 6 := fun k => (hbc k).trans (hc k)
  refine ⟨b, fun k => holePlace k, ?_, hb'⟩
  have hin : ∀ k, ∀ t ∈ Icc (7 / 12) (b k), t ∈ Ioo (0 : ℝ) 2 ∧
      (9 / 8 < t → sphereLog (hopfLeg k t) ≤ 1 / 5) := fun k t ht =>
    ⟨⟨by linarith [ht.1], by linarith [ht.2, hb' k]⟩,
      fun h => hL k t ⟨h, ht.2.trans (hbc k).le⟩⟩
  have hsm : ∀ k : Fin 3, ∃ U, IsOpen U ∧ Icc (7 / 12) (b k) ⊆ U ∧
      ContDiffOn ℝ ∞ (slabLeg k) U ∧ ContDiffOn ℝ ∞ (slabLegFraming k) U := fun k => by
    obtain ⟨U, hU, hsub, h1, h2⟩ := exists_isOpen_contDiffOn_slabLeg (k := (k : ℕ)) k.isLt
    exact ⟨U, hU, (Icc_subset_Icc le_rfl (by linarith [hb' k])).trans hsub, h1, h2⟩
  have hrise : ∀ k : Fin 3, ∀ t ∈ Icc (7 / 12) (b k), 0 < (deriv (slabLeg k) t).2.2 := by
    intro k t ht
    obtain ⟨U, hU, hsub, h1, -⟩ := hsm k
    obtain ⟨d, hd, h⟩ := exists_hasDerivAt_height_leg k (hin k t ht).1 (hin k t ht).2
    rw [(TangleB.hasDerivAt_coords ((h1.contDiffAt (hU.mem_nhds (hsub ht))).differentiableAt
      (by simp)).hasDerivAt).2.2.unique h]
    exact hd
  have hmono : ∀ k : Fin 3, StrictMonoOn (fun t => (slabLeg k t).2.2) (Icc (7 / 12) (b k)) := by
    intro k
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) (fun t ht => ?_) fun t ht => ?_
    · obtain ⟨d, -, h⟩ := exists_hasDerivAt_height_leg k (hin k t ht).1 (hin k t ht).2
      exact h.continuousAt.continuousWithinAt
    · obtain ⟨d, hd, h⟩ := exists_hasDerivAt_height_leg k (hin k t (interior_subset ht)).1
        (hin k t (interior_subset ht)).2
      rwa [h.deriv]
  have hpt : ∀ k : Fin 3, ∀ t ∈ Icc (7 / 12) (b k), ∃ a e : ℝ,
      hopfSpace holeMotion (legPath k t) = (a, 0, e) ∧ (slabLeg k t).1 = 1 / 2 ∧
      (slabLeg k t).2.1 = 1 / 2 + slabShrink (pageSlope (axisY (a, e)) (axisZ (a, e))) ∧
      (slabLeg k t).2.1 ∈ Ioo (0 : ℝ) 1 ∧
      (9 / 8 < t → (k = 0 → (slabLeg k t).2.1 < 1 / 4) ∧
        (k = 1 → (slabLeg k t).2.1 ∈ Ioo (1 / 4 : ℝ) (1 / 2)) ∧
        (k = 2 → 3 / 4 < (slabLeg k t).2.1)) := by
    intro k t ht
    obtain ⟨a, e, he, hS, hd, hH, hlat, hw⟩ := exists_leg_point k (hin k t ht).1 (hin k t ht).2
    rw [slabLeg_eq k he hS hH hlat]
    exact ⟨a, e, he, rfl, rfl, half_add_slabShrink_mem (abs_pageSlope_le hS hd), hw⟩
  have hsmall : ∀ k k' : Fin 3, ∀ t ∈ Icc (7 / 12) (b k), ∀ t' ∈ Icc (7 / 12) (b k'),
      t ≤ 9 / 8 → 9 / 8 < t' → (slabLeg k t).2.2 < (slabLeg k' t').2.2 := by
    intro k k' t ht t' ht' h h'
    have h8 : (9 / 8 : ℝ) ∈ Icc (7 / 12) (b k') := ⟨by norm_num, (hb k').le⟩
    refine lt_of_le_of_lt ?_ (hmono k' h8 ht' h')
    simp only
    rw [(slabLeg_height_small k ⟨by linarith [ht.1], h⟩).1,
      (slabLeg_height_small k' (t := 9 / 8) ⟨by norm_num, le_rfl⟩).1]
    nlinarith [ht.1]
  refine
    { interval := fun k => by linarith [hb k]
      smooth_ribbon := hsm
      smooth_square := fun q hq => contDiffAt_firstPlaque hq
      centred := fun k t ht => by
        obtain ⟨a, e, -, h, -⟩ := hpt k t ht
        exact h
      rises := hrise
      framed := fun k t ht => slabLegFraming_fst_pos k
        ⟨ht.1, by linarith [ht.2, hb' k]⟩ (hin k t ht).2
      place := fun k t ht => by
        obtain ⟨a, e, -, -, -, h, -⟩ := hpt k t ht
        exact h
      order := fun i j hij s hs t ht heq => ?_
      left := fun s hs hmem => ?_
      right := fun s hs hmem => ?_
      square_centred := fun q hq => (firstPlaque_square hq).1
      square_level := fun q hq => (firstPlaque_square hq).2.1
      square_rises := fun q hq => (firstPlaque_square hq).2.2.1
      square_across := fun q hq => (firstPlaque_square hq).2.2.2.1
      square_place := fun q hq => (firstPlaque_square hq).2.2.2.2.1
      square_outside := fun q hq => (firstPlaque_square hq).2.2.2.2.2
      strictMono := strictMono_holePlace
      mem := holePlace_mem
      attached := fun k => by simpa [arcParam] using (slabLeg_attached k).1
      face := fun k => by simpa [arcParam, highCut] using hT k
      front := fun k c' hc' hlev => ?_ }
  · obtain ⟨a, e, he, -, hyi, -, hwi⟩ := hpt i s hs
    obtain ⟨a', e', he', -, hyj, -, hwj⟩ := hpt j t ht
    rcases le_or_gt s (9 / 8) with h | h <;> rcases le_or_gt t (9 / 8) with h' | h'
    · have hst : s = t := by
        rw [(slabLeg_height_small i ⟨by linarith [hs.1], h⟩).1,
          (slabLeg_height_small j ⟨by linarith [ht.1], h'⟩).1] at heq
        nlinarith [hs.1, ht.1]
      subst hst
      obtain ⟨A, E, hc, hmn⟩ := exists_leg_cone (t := s) ⟨by linarith [hs.1], h⟩
      have ei := he.symm.trans (hc i).1
      have ej := he'.symm.trans (hc j).1
      simp only [Prod.mk.injEq, true_and] at ei ej
      rw [hyi, hyj, ei.1, ei.2, ej.1, ej.2]
      simpa using strictMono_slabShrink (hmn hij)
    · exact absurd heq (hsmall i j s hs t ht h h').ne
    · exact absurd heq.symm (hsmall j i t ht s hs h' h).ne
    · obtain ⟨h0, h1, -⟩ := hwi h
      obtain ⟨-, g1, g2⟩ := hwj h'
      fin_cases i <;> fin_cases j <;> first
        | exact absurd hij (by decide)
        | linarith [h0 rfl, (g1 rfl).1]
        | linarith [h0 rfl, g2 rfl]
        | linarith [(h1 rfl).2, g2 rfl]
  · obtain ⟨a, e, -, -, -, -, hw⟩ := hpt 1 s hs
    exact ((hw (gt_of_lowCut_le 1 (by linarith [hs.1]) hmem.1)).2.1 rfl).2
  · obtain ⟨a, e, -, -, -, -, hw⟩ := hpt 2 s hs
    exact (hw (gt_of_lowCut_le 2 (by linarith [hs.1]) hmem.1)).2.2 rfl
  · have hT' : (slabLeg k c').2.2 ∈ Icc (1 / 8 : ℝ) (1 / 4) := by
      rcases hlev with e | e <;> simp only [lowCut, highCut, if_true] at e <;> rw [e] <;> norm_num
    have h98 := gt_of_lowCut_le k (by linarith [hc'.1]) hT'.1
    have hl := (hin k c' hc').2 h98
    rw [slabLeg, slabCoord_height] at hT'
    obtain ⟨a, e, he, hS, -⟩ := exists_leg_point k (hin k c' hc').1 (hin k c' hc').2
    have hne : pictureCoords (hopfLeg k c') ≠ 0 := by
      rw [hopfLeg_eq_solidPoint he, pictureCoords_axis]
      exact (axisPlane_ne_zero hS).1
    have hlo : -(7 / 100) < sphereLog (hopfLeg k c') := by
      by_contra h
      have := pictureHeight_le_of_logRadius_le hne (by simpa [sphereLog] using h)
      linarith [hT'.1]
    have hH : pictureHeight (pictureCoords (hopfLeg k c')) = sphereLog (hopfLeg k c') :=
      pictureHeight_middle ⟨hlo.le, show sphereLog (hopfLeg k c') ≤ 1 by linarith⟩
    have hhi : sphereLog (hopfLeg k c') < crossingHeight - 1 / 10 := by
      linarith [hT'.2, crossingHeight_bounds.1]
    have hc2 : c' ∈ Ioo (17 / 16 : ℝ) 2 := ⟨by linarith, (hin k c' hc').1.2⟩
    obtain ⟨l, -, hcont⟩ := exists_hasDerivAt_log_leg k hc2
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds hc2.1 hc2.2),
      (hcont.continuousAt.eventually_mem (Ioo_mem_nhds hlo hhi)).filter_mono nhdsWithin_le_nhds]
      with s hs hLs
    exact hasFrontFraming_slabLeg_lower k hs (Ioo_subset_Icc_self hLs)

end BordismPresentation.ModularFunctor

end
