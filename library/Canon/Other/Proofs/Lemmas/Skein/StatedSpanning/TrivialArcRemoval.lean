import Canon.Other.Proofs.Lemmas.Manifold.Interior.PushHomotopy
import Canon.Other.Proofs.Lemmas.Skein.StatedSpanning.ArcHomotopy
import Canon.Other.Proofs.Lemmas.Skein.StatedSpanning.ArcSweep
import Canon.Other.Proofs.Lemmas.Skein.StatedSpanning.EdgeChartInside
import Canon.Other.Proofs.Lemmas.Skein.StatedSpanning.TrivialColumnArc
import Canon.Other.Proofs.Lemmas.Skein.StatedSpanning.TrivialRemoval

/-!
# Removing a trivial arc

In the stated skein algebra a trivial arc of an embedded diagram is removed at the cost of a
factor, when no other end of its edge has a height between those of its ends, as is so in positive
order. The heights on the arc are made linear, the arc is swept along a smoothed copy of its
homotopy into a half plane chart around its path in the boundary that no other component meets,
and there it has a value. The factor is zero when both ends have the same sign.

## Main results

* `Canon.Skein.exists_smooth_homotopy_relEnds`, `Canon.Skein.exists_sweep_into_chart`
* `Canon.Skein.StatedSkeinAlgebra.exists_smul_of_isTrivialArc`
* `Canon.Skein.StatedSkeinAlgebra.exists_smul_of_isTrivialArc_of_isPositivelyOrdered`
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace Canon.Skein

section Sweep

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] [T2Space F] {o : ManifoldOrientation (𝓡∂ 2) F}
  {f : EuclideanHalfSpace 2 → F}

/-- The point of the half plane with given coordinates. -/
private def coordPoint (v : EuclideanSpace ℝ (Fin 2)) : EuclideanHalfSpace 2 :=
  planeCoords (v 0) (v 1)

private lemma continuous_coordPoint : Continuous coordPoint :=
  Continuous.subtype_mk (by fun_prop) _

private lemma coordPoint_val (p : EuclideanHalfSpace 2) : coordPoint p.1 = p :=
  Subtype.ext <| PiLp.ext fun i => by
    fin_cases i
    · exact planeCoords_zero p.2
    · exact planeCoords_one p.2

omit [T2Space F] in
/-- The coordinates in a chart of a continuous path in its range are continuous. -/
private lemma continuousOn_coord (hf : IsPositiveHalfPlaneChart o f) {α : Type*}
    [TopologicalSpace α] {s : Set α} {y : α → F} (hy : ContinuousOn y s)
    (hm : ∀ a ∈ s, y a ∈ range f) [Nonempty (EuclideanHalfSpace 2)] :
    ContinuousOn (fun a => (invFun f (y a)).1) s := by
  refine continuous_subtype_val.comp_continuousOn fun a ha => ?_
  obtain ⟨q, hq⟩ := hm a ha
  have h := (hf.contMDiffAt_invFun q).continuousAt
  rw [hq] at h
  exact h.comp_continuousWithinAt (hy a ha)

omit [T2Space F] in
/-- A homotopy relative to the ends into the range of a chart inside an open set goes on by
segments to any path in that range with the same ends. -/
private lemma exists_homotopy_to_target (hf : IsPositiveHalfPlaneChart o f) {W : Set F}
    (hfW : range f ⊆ W) {x z : ℝ → F} {H : ℝ × ℝ → F} (hH : ContinuousOn H (Icc 0 1 ×ˢ Icc 0 1))
    (hHW : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc 0 1, H p ∈ W)
    (hH0 : ∀ t ∈ Icc (0 : ℝ) 1, H (0, t) = x t) (hH1 : ∀ t ∈ Icc (0 : ℝ) 1, H (1, t) ∈ range f)
    (hHe : ∀ s ∈ Icc (0 : ℝ) 1, H (s, 0) = x 0 ∧ H (s, 1) = x 1)
    (hz : ContinuousOn z (Icc 0 1)) (hzf : ∀ t ∈ Icc (0 : ℝ) 1, z t ∈ range f)
    (hze : z 0 = x 0 ∧ z 1 = x 1) :
    ∃ K : ℝ × ℝ → F, ContinuousOn K (Icc 0 1 ×ˢ Icc 0 1) ∧
      (∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc 0 1, K p ∈ W) ∧ (∀ t ∈ Icc (0 : ℝ) 1, K (0, t) = x t) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, K (1, t) = z t) ∧
      ∀ u ∈ Icc (0 : ℝ) 1, K (u, 0) = x 0 ∧ K (u, 1) = x 1 := by
  classical
  have : Nonempty (EuclideanHalfSpace 2) := ⟨edgePoint 0⟩
  let v : ℝ → ℝ := fun u => max (2 * u - 1) 0
  let K : ℝ × ℝ → F := fun p => if p.1 ≤ 1 / 2 then H (min (2 * p.1) 1, p.2)
    else f (coordPoint ((1 - v p.1) • (invFun f (H (1, p.2))).1 + v p.1 • (invFun f (z p.2)).1))
  have hback : ∀ y ∈ range f, f (coordPoint (invFun f y).1) = y := fun y hy => by
    rw [coordPoint_val]
    exact invFun_eq hy
  have hH1c : ContinuousOn (fun p : ℝ × ℝ => H (1, p.2)) (Icc 0 1 ×ˢ Icc 0 1) :=
    hH.comp (by fun_prop) fun p hp => ⟨right_mem_Icc.2 zero_le_one, hp.2⟩
  have hzc : ContinuousOn (fun p : ℝ × ℝ => z p.2) (Icc 0 1 ×ˢ Icc 0 1) :=
    hz.comp (by fun_prop) fun p hp => hp.2
  have hvc : Continuous fun p : ℝ × ℝ => v p.1 := by simp only [v]; fun_prop
  refine ⟨K, ?_, fun p hp => ?_, fun t ht => ?_, fun t ht => ?_, fun u hu => ?_⟩
  · refine ContinuousOn.if (fun p hp => ?_) ?_ ?_
    · have h : p.1 = 1 / 2 := frontier_le_subset_eq (f := fun p : ℝ × ℝ => p.1)
        (g := fun _ => (1 / 2 : ℝ)) continuous_fst continuous_const hp.2
      have hv : v p.1 = 0 := by norm_num [v, h]
      rw [hv, sub_zero, one_smul, zero_smul, add_zero, hback _ (hH1 _ hp.1.2), h]
      norm_num
    · exact hH.comp (by fun_prop) fun p hp =>
        ⟨⟨le_min (by linarith [hp.1.1.1]) zero_le_one, min_le_right _ _⟩, hp.1.2⟩
    · exact (hf.1.continuous.comp continuous_coordPoint).comp_continuousOn
        (((continuous_const.sub hvc).continuousOn.smul
          ((continuousOn_coord hf hH1c fun p hp => hH1 _ hp.2).mono inter_subset_left)).add
          (hvc.continuousOn.smul
            ((continuousOn_coord hf hzc fun p hp => hzf _ hp.2).mono inter_subset_left)))
  · simp only [K]
    split_ifs with h
    · exact hHW _ ⟨⟨le_min (by linarith [hp.1.1]) zero_le_one, min_le_right _ _⟩, hp.2⟩
    · exact hfW (mem_range_self _)
  · simpa [K] using hH0 t ht
  · norm_num [K, v]
    exact hback _ (hzf t ht)
  · have key : ∀ t ∈ Icc (0 : ℝ) 1, z t = x t → (∀ w ∈ Icc (0 : ℝ) 1, H (w, t) = x t) →
        K (u, t) = x t := fun t ht hzt hw => by
      simp only [K]
      split_ifs
      · exact hw _ ⟨le_min (by linarith [hu.1]) zero_le_one, min_le_right _ _⟩
      · rw [hzt, hw 1 (right_mem_Icc.2 zero_le_one), ← add_smul, sub_add_cancel, one_smul,
          hback _ (hzt ▸ hzf t ht)]
    exact ⟨key 0 (left_mem_Icc.2 zero_le_one) hze.1 fun w hw => (hHe w hw).1,
      key 1 (right_mem_Icc.2 zero_le_one) hze.2 fun w hw => (hHe w hw).2⟩

omit [T2Space F] in
/-- A smooth arc with ends in the range of a chart has a smooth companion inside that range, with
inner points in the interior and the same germs at the ends. -/
private lemma exists_chartTarget (hf : IsPositiveHalfPlaneChart o f) {x : ℝ → F}
    (hx : ContMDiffOn 𝓘(ℝ) (𝓡∂ 2) ∞ x (Icc 0 1))
    (hxi : ∀ t ∈ Ioo (0 : ℝ) 1, (𝓡∂ 2).IsInteriorPoint (x t))
    (hx0 : x 0 ∈ range f) (hx1 : x 1 ∈ range f) :
    ∃ (e : ℝ) (z : ℝ → F), 0 < e ∧ e < 1 / 8 ∧ ContMDiffOn 𝓘(ℝ) (𝓡∂ 2) ∞ z (Icc 0 1) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, z t ∈ range f) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, t ≤ 2 * e ∨ 1 - 2 * e ≤ t → z t = x t) ∧
      ∀ t ∈ Ioo (0 : ℝ) 1, (𝓡∂ 2).IsInteriorPoint (z t) := by
  classical
  have : Nonempty (EuclideanHalfSpace 2) := ⟨edgePoint 0⟩
  have hnear : ∀ t₀ ∈ Icc (0 : ℝ) 1, x t₀ ∈ range f →
      ∃ r > 0, ∀ t ∈ Icc (0 : ℝ) 1, |t - t₀| < r → x t ∈ range f := fun t₀ h₀ hm => by
    obtain ⟨r, hr, h⟩ := Metric.mem_nhdsWithin_iff.1
      ((hx.continuousOn t₀ h₀).preimage_mem_nhdsWithin (hf.1.isOpen_range.mem_nhds hm))
    exact ⟨r, hr, fun t ht hd => h ⟨by rwa [Metric.mem_ball, Real.dist_eq], ht⟩⟩
  obtain ⟨e, he, he4, hzone⟩ : ∃ e, 0 < e ∧ e < 1 / 8 ∧
      ∀ t ∈ Icc (0 : ℝ) 1, t ≤ 4 * e ∨ 1 - 4 * e ≤ t → x t ∈ range f := by
    obtain ⟨r, hr, hr'⟩ := hnear 0 (left_mem_Icc.2 zero_le_one) hx0
    obtain ⟨s, hs, hs'⟩ := hnear 1 (right_mem_Icc.2 zero_le_one) hx1
    have h1 := min_le_left (min r s) 1
    have h2 := min_le_right (min r s) 1
    have h3 := min_le_left r s
    have h4 := min_le_right r s
    have h5 : 0 < min (min r s) 1 := lt_min (lt_min hr hs) one_pos
    refine ⟨min (min r s) 1 / 16, by linarith, by linarith, fun t ht h => ?_⟩
    rcases h with h | h
    · exact hr' t ht (abs_lt.2 ⟨by linarith [ht.1], by linarith [ht.1]⟩)
    · exact hs' t ht (abs_lt.2 ⟨by linarith [ht.2], by linarith [ht.2]⟩)
  let crd : ℝ → EuclideanSpace ℝ (Fin 2) := fun t => (invFun f (x t)).1
  let w : ℝ → ℝ := fun t => 1 -
    Real.smoothTransition ((t - 2 * e) / e) * Real.smoothTransition ((1 - 2 * e - t) / e)
  let m : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
  let C : ℝ → EuclideanSpace ℝ (Fin 2) := fun t =>
    if x t ∈ range f then w t • crd t + (1 - w t) • m else m
  have hm0 : m 0 = 1 := by simp [m]
  have hwmem : ∀ t, w t ∈ Icc (0 : ℝ) 1 := fun t =>
    ⟨sub_nonneg.2 (mul_le_one₀ (Real.smoothTransition.le_one _)
      (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)),
     sub_le_self _ (mul_nonneg (Real.smoothTransition.nonneg _)
      (Real.smoothTransition.nonneg _))⟩
  have hw1 : ∀ t, t ≤ 2 * e ∨ 1 - 2 * e ≤ t → w t = 1 := fun t h => by
    rcases h with h | h
    · simp [w, Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 h) he.le)]
    · simp [w, Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
        (show 1 - 2 * e - t ≤ 0 by linarith) he.le)]
  have hw0 : ∀ t ∈ Icc (3 * e) (1 - 3 * e), w t = 0 := fun t ht => by
    simp [w, Real.smoothTransition.one_of_one_le ((one_le_div he).2
        (show e ≤ t - 2 * e by linarith [ht.1])),
      Real.smoothTransition.one_of_one_le ((one_le_div he).2
        (show e ≤ 1 - 2 * e - t by linarith [ht.2]))]
  have hws : ContDiff ℝ ∞ w := contDiff_const.sub
    ((Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const e)).mul
      (Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const e)))
  have hcrd : ∀ t ∈ Icc (0 : ℝ) 1, x t ∈ range f →
      ContDiffWithinAt ℝ ∞ crd (Icc 0 1) t := fun t ht ⟨p, hp⟩ =>
    contMDiffWithinAt_iff_contDiffWithinAt.1 <| ((𝓡∂ 2).contMDiff.contMDiffAt
      (x := invFun f (x t))).comp_contMDiffWithinAt t
      ((hp ▸ hf.contMDiffAt_invFun p).comp_contMDiffWithinAt t (hx t ht))
  have hC0 : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < C t 0 := fun t ht => by
    simp only [C]
    split_ifs with h
    · have hc : 0 < crd t 0 := by
        obtain ⟨p, hp⟩ := h
        simp only [crd, ← hp, leftInverse_invFun hf.1.injective p]
        exact p.2.lt_of_ne fun h0 => ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).1
          (hp ▸ hxi t ht) (hf.isBoundaryPoint h0.symm)
      have := hwmem t
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hm0]
      rcases eq_or_lt_of_le this.1 with h' | h'
      · rw [← h']; simp
      · nlinarith [mul_pos h' hc, this.2]
    · simp [m]
  have hC0' : ∀ t, 0 ≤ C t 0 := fun t => by
    simp only [C]
    split_ifs with h
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hm0]
      have := hwmem t
      nlinarith [mul_nonneg this.1 (invFun f (x t)).2, this.2]
    · simp [m]
  have hCs : ContDiffOn ℝ ∞ C (Icc 0 1) := fun t ht => by
    by_cases h : x t ∈ range f
    · refine ((hws.contDiffWithinAt.smul (hcrd t ht h)).add
        ((contDiff_const.sub hws).contDiffWithinAt.smul
          contDiffWithinAt_const)).congr_of_eventuallyEq ?_ (if_pos h)
      filter_upwards [(hx.continuousOn t ht).preimage_mem_nhdsWithin
        (hf.1.isOpen_range.mem_nhds h)] with u hu
      exact if_pos hu
    · refine (contDiffWithinAt_const (c := m)).congr_of_eventuallyEq ?_ (if_neg h)
      have ht' : 4 * e < t ∧ t < 1 - 4 * e := by
        by_contra hn
        rw [not_and_or, not_lt, not_lt] at hn
        exact h (hzone t ht hn)
      filter_upwards [nhdsWithin_le_nhds (Icc_mem_nhds (show 3 * e < t by linarith)
        (show t < 1 - 3 * e by linarith))] with u hu
      simp only [C]
      split_ifs
      · simp [hw0 u hu]
      · rfl
  refine ⟨e, fun t => f (coordPoint (C t)), he, he4, ?_, fun t _ => mem_range_self _,
    fun t ht h => ?_, fun t ht => ?_⟩
  · exact hf.2.1.comp_contMDiffOn (contMDiffOn_planeCoords (contDiffOn_euclidean.1 hCs 0)
      (contDiffOn_euclidean.1 hCs 1) fun t _ => hC0' t)
  · have hm : x t ∈ range f := hzone t ht (by
      rcases h with h | h <;> [left; right] <;> linarith)
    simp only [C, if_pos hm, hw1 t h, one_smul, sub_self, zero_smul, add_zero, crd,
      coordPoint_val]
    exact invFun_eq hm
  · refine ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).2 fun hb => (hC0 t ht).ne' ?_
    exact (planeCoords_zero (hC0' t)).symm.trans (hf.zero_of_isBoundaryPoint hb)

/-- A homotopy relative to the ends in an open set between smooth arcs with inner points in the
interior and equal germs at the ends may be taken smooth, resting near the ends and with inner
points in the interior. -/
theorem exists_smooth_homotopy_relEnds {W : Set F} (hW : IsOpen W) {x z : ℝ → F}
    (hx : ContMDiffOn 𝓘(ℝ) (𝓡∂ 2) ∞ x (Icc 0 1))
    (hxi : ∀ t ∈ Ioo (0 : ℝ) 1, (𝓡∂ 2).IsInteriorPoint (x t))
    (hz : ContMDiffOn 𝓘(ℝ) (𝓡∂ 2) ∞ z (Icc 0 1))
    (hzi : ∀ t ∈ Ioo (0 : ℝ) 1, (𝓡∂ 2).IsInteriorPoint (z t)) {e : ℝ} (he : 0 < e)
    (he4 : e < 1 / 4)
    (hzx : ∀ t ∈ Icc (0 : ℝ) 1, t ≤ 2 * e ∨ 1 - 2 * e ≤ t → z t = x t) {K : ℝ × ℝ → F}
    (hK : ContinuousOn K (Icc 0 1 ×ˢ Icc 0 1)) (hKW : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc 0 1, K p ∈ W)
    (hK0 : ∀ t ∈ Icc (0 : ℝ) 1, K (0, t) = x t) (hK1 : ∀ t ∈ Icc (0 : ℝ) 1, K (1, t) = z t)
    (hKe : ∀ u ∈ Icc (0 : ℝ) 1, K (u, 0) = x 0 ∧ K (u, 1) = x 1) :
    ∃ (g : ℝ × ℝ → F) (d : ℝ), 0 < d ∧
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ g (univ ×ˢ Icc 0 1) ∧ (∀ t, g (0, t) = x t) ∧
      (∀ s t, t < d ∨ 1 - d < t → g (s, t) = x t) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Ioo (0 : ℝ) 1, (𝓡∂ 2).IsInteriorPoint (g (s, t))) ∧
      (∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc 0 1, g p ∈ W) ∧ ∀ t ∈ Icc (0 : ℝ) 1, g (1, t) = z t := by
  have hxW : ∀ t ∈ Icc (0 : ℝ) 1, x t ∈ W := fun t ht =>
    hK0 t ht ▸ hKW _ ⟨left_mem_Icc.2 zero_le_one, ht⟩
  obtain ⟨G, hGc, hGW, hGs, hGe⟩ := exists_homotopy_middle he he4 hx.continuousOn hzx
    hxW hK hKW hK0 hK1 hKe
  have hmid : ∀ t ∈ Icc e (1 - e), t ∈ Ioo (0 : ℝ) 1 := fun t ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hEe : e ∈ Icc e (1 - e) ∧ 1 - e ∈ Icc e (1 - e) := by
    constructor <;> constructor <;> linarith
  -- the homotopy of the middle is pushed off the boundary and smoothed
  obtain ⟨G', hG'c, hG'W, hG's, hG'e⟩ := exists_homotopy_interior (I := 𝓡∂ 2) hW
    (show e ≤ 1 - e by linarith) hGc hGW
    (fun t ht => ⟨(hGs t ht).1 ▸ hxi t (hmid t ht), (hGs t ht).2 ▸ hzi t (hmid t ht)⟩)
    (fun u hu => ⟨(hGe u hu).1 ▸ hxi e (hmid e hEe.1),
      (hGe u hu).2 ▸ hxi (1 - e) (hmid (1 - e) hEe.2)⟩)
  obtain ⟨g, hg, hg0, hg1, hgrest, hgW⟩ := exists_smooth_arcHomotopy hx hz (d := e / 2) (e := e)
    (half_pos he) (half_lt_self he) (by linarith)
    (fun t ht hn => hzx t ht (by
      rw [mem_Ioo, not_and_or, not_lt, not_lt] at hn
      rcases hn with h | h <;> [left; right] <;> linarith))
    (hW.inter ((𝓡∂ 2).isOpen_interior (M := F) (n := ∞) (by simp)))
    (fun t ht _ => ⟨hxW t ⟨by linarith [ht.1], by linarith [ht.2]⟩,
      hxi t ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩)
    hG'c hG'W (fun t ht => (hG's t ht).1.trans (hGs t ht).1)
    (fun t ht => (hG's t ht).2.trans (hGs t ht).2)
    (fun u hu => ⟨(hG'e u hu).1.trans (hGe u hu).1, (hG'e u hu).2.trans (hGe u hu).2⟩)
  refine ⟨g, e / 2, half_pos he, hg, hg0, fun s t h => hgrest s t fun hm => ?_,
    fun s hs t ht => ?_, fun p hp => ?_, hg1⟩
  · rcases h with h | h <;> linarith [hm.1, hm.2]
  · by_cases h : t ∈ Icc (e / 2) (1 - e / 2)
    · exact (hgW (s, t) ⟨hs, h⟩).2
    · exact (hgrest s t h).symm ▸ hxi t ht
  · by_cases h : p.2 ∈ Icc (e / 2) (1 - e / 2)
    · exact (hgW p ⟨hp.1, h⟩).1
    · exact (hgrest p.1 p.2 h).symm ▸ hxW p.2 hp.2

/-- A smooth arc with inner points in the interior that is homotopic, relative to its ends in an
open set, to a path in the range of a chart inside that set is swept there, resting near its ends,
into the range of the chart. -/
theorem exists_sweep_into_chart (hf : IsPositiveHalfPlaneChart o f) {W : Set F} (hW : IsOpen W)
    (hfW : range f ⊆ W) {x : ℝ → F} (hx : ContMDiffOn 𝓘(ℝ) (𝓡∂ 2) ∞ x (Icc 0 1))
    (hxi : ∀ t ∈ Ioo (0 : ℝ) 1, (𝓡∂ 2).IsInteriorPoint (x t))
    {H : ℝ × ℝ → F} (hH : ContinuousOn H (Icc 0 1 ×ˢ Icc 0 1))
    (hHW : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc 0 1, H p ∈ W) (hH0 : ∀ t ∈ Icc (0 : ℝ) 1, H (0, t) = x t)
    (hH1 : ∀ t ∈ Icc (0 : ℝ) 1, H (1, t) ∈ range f)
    (hHe : ∀ s ∈ Icc (0 : ℝ) 1, H (s, 0) = x 0 ∧ H (s, 1) = x 1) :
    ∃ (g : ℝ × ℝ → F) (d : ℝ), 0 < d ∧
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ g (univ ×ˢ Icc 0 1) ∧ (∀ t, g (0, t) = x t) ∧
      (∀ s t, t < d ∨ 1 - d < t → g (s, t) = x t) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Ioo (0 : ℝ) 1, (𝓡∂ 2).IsInteriorPoint (g (s, t))) ∧
      (∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc 0 1, g p ∈ W) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, g (1, t) ∈ range f := by
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 ∧ (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  obtain ⟨e, z, he, he8, hzs, hzf, hzx, hzi⟩ := exists_chartTarget hf hx hxi
    ((hHe 1 h01.2).1 ▸ hH1 0 h01.1) ((hHe 1 h01.2).2 ▸ hH1 1 h01.2)
  obtain ⟨K, hKc, hKW, hK0, hK1, hKe⟩ := exists_homotopy_to_target hf hfW hH hHW hH0 hH1 hHe
    hzs.continuousOn hzf ⟨hzx 0 h01.1 (.inl (by linarith)), hzx 1 h01.2 (.inr (by linarith))⟩
  obtain ⟨g, d, hd, hg, hg0, hgrest, hgint, hgW, hg1⟩ := exists_smooth_homotopy_relEnds hW hx hxi
    hzs hzi he (by linarith) hzx hKc hKW hK0 hK1 hKe
  exact ⟨g, d, hd, hg, hg0, hgrest, hgint, hgW, fun t ht => (hg1 t ht).symm ▸ hzf t ht⟩

/-- The points that neither a loop nor an arc other than the given one lies over form an open
set. -/
lemma Tangle.exists_isOpen_avoiding (T : Tangle F) (i : Fin T.numArcs) :
    ∃ W : Set F, IsOpen W ∧ ∀ y, y ∈ W ↔ (∀ j t, y ≠ (T.loop j t).proj.1) ∧
      ∀ j, j ≠ i → ∀ t ∈ Icc (0 : ℝ) 1, y ≠ (T.arc j t).proj.1 := by
  refine ⟨((⋃ j, range fun t => (T.loop j t).proj.1) ∪
    ⋃ j ∈ {j | j ≠ i}, (fun t => (T.arc j t).proj.1) '' Icc 0 1)ᶜ, ?_, fun y => ?_⟩
  · refine (IsClosed.union (isClosed_iUnion_of_finite fun j => ?_)
      ((toFinite _).isClosed_biUnion fun j _ => ?_)).isOpen_compl
    · exact (Periodic.compact_of_continuous (fun t => congrArg (fun p => p.proj.1)
        (T.isTangleBand.loops.periodic j t)) one_ne_zero
        (contMDiff_shadow.comp (T.isTangleBand.loops.smooth j)).continuous).isClosed
    · exact (isCompact_Icc.image_of_continuousOn
        (contMDiff_shadow.comp_contMDiffOn (T.isTangleBand.smooth j)).continuousOn).isClosed
  · simp [eq_comm]

end Sweep

namespace StatedSkeinAlgebra

variable {S : MarkedSurface} {R : Type*} [CommRing R] {u : Rˣ}

/-- Around a trivial arc's path in the boundary is a chart that holds the ends of the arc and
meets no other component. -/
lemma exists_edgeChart_of_isTrivialArc {T : Tangle S.punctured} {i : Fin T.numArcs}
    (hm : HasMarkedCircle (T.endPoint (i, false)).proj.1) {H : ℝ × ℝ → S.punctured}
    (hH : ContinuousOn H (Icc 0 1 ×ˢ Icc 0 1))
    (hH1 : ∀ t ∈ Icc (0 : ℝ) 1, (𝓡∂ 2).IsBoundaryPoint (H (1, t)))
    (hHe : H (1, 0) = (T.arc i 0).proj.1)
    (hav : ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, (∀ j v, H q ≠ (T.loop j v).proj.1) ∧
      ∀ j, j ≠ i → ∀ v ∈ Icc (0 : ℝ) 1, H q ≠ (T.arc j v).proj.1) :
    ∃ f, IsPositiveHalfPlaneChart S.puncturedOrientation f ∧
      (∀ t ∈ Icc (0 : ℝ) 1, H (1, t) ∈ range f) ∧ (∀ j t, (T.loop j t).proj.1 ∉ range f) ∧
      ∀ j, j ≠ i → ∀ t ∈ Icc (0 : ℝ) 1, (T.arc j t).proj.1 ∉ range f := by
  obtain ⟨W, hW, hWmem⟩ := T.exists_isOpen_avoiding i
  have hc : ContinuousOn (fun t => H (1, t)) (Icc 0 1) :=
    hH.comp (continuous_const.prodMk continuous_id).continuousOn
      fun t ht => ⟨right_mem_Icc.2 zero_le_one, ht⟩
  have hx : (T.endPoint (i, false)).proj.1 ∈ (fun t => H (1, t)) '' Icc 0 1 :=
    ⟨0, left_mem_Icc.2 zero_le_one, hHe⟩
  have hpc : IsPreconnected ((fun t => H (1, t)) '' Icc 0 1) := isPreconnected_Icc.image _ hc
  obtain ⟨f, hf, hKf, hfW⟩ := exists_edgeChart_inside (T.isTangleBand.end_boundary i false) hm
    (isCompact_Icc.image_of_continuousOn hc) hpc hx
    (fun y hy => hpc.subset_connectedComponentIn (F := (𝓡∂ 2).boundary S.punctured) hx
      (image_subset_iff.2 fun t ht => hH1 t ht) hy) hW
    (image_subset_iff.2 fun t ht => (hWmem _).2 (hav _ ⟨right_mem_Icc.2 zero_le_one, ht⟩))
  exact ⟨f, hf, fun t ht => hKf (mem_image_of_mem _ ht),
    fun j t h => ((hWmem _).1 (hfW h)).1 j t rfl,
    fun j hj t ht h => ((hWmem _).1 (hfW h)).2 j hj t ht rfl⟩

/-- A trivial arc of an embedded diagram with an end on a marked circle is removed at the cost of
a factor, when no other end on its edge has a height between those of its ends; the factor is zero
when its ends have the same sign. -/
theorem exists_smul_of_isTrivialArc {α : StatedTangle S.punctured}
    (hd : α.toTangle.IsEmbeddedDiagram) {i : Fin α.numArcs} (hi : α.toTangle.IsTrivialArc i)
    (hm : HasMarkedCircle (α.endPoint (i, false)).proj.1)
    (hgap : ∀ s : α.End, s.1 ≠ i →
      SameBoundaryEdge (α.endPoint (i, false)).proj.1 (α.endPoint s).proj.1 →
      (α.endPoint s).height ∉
        uIcc (α.endPoint (i, false)).height (α.endPoint (i, true)).height) :
    ∃ (g : Fin (Fintype.card {j // j ≠ i}) → Fin α.numArcs) (hg : Injective g) (c : R),
      (∀ k, g k ≠ i) ∧
      mk S.puncturedOrientation u α = c • mk S.puncturedOrientation u
        ⟨α.toTangle.restrict id g injective_id hg, fun p => α.state (g p.1, p.2)⟩ ∧
      (α.state (i, false) = α.state (i, true) → c = 0) := by
  classical
  have : SecondCountableTopology (EuclideanHalfSpace 2) := (𝓡∂ 2).secondCountableTopology
  have : SecondCountableTopology S.carrier :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 2) S.carrier
  have : SecondCountableTopology S.punctured :=
    (Topology.IsInducing.subtypeVal).secondCountableTopology
  obtain ⟨H, hH, hH0, hH1, hHe, hav⟩ := hi
  obtain ⟨f, hf, hHf, hloop, harc⟩ := exists_edgeChart_of_isTrivialArc hm hH hH1
    (hHe 1 (right_mem_Icc.2 zero_le_one)).1 hav
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 ∧ (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have hends : ∀ b, (α.endPoint (i, b)).proj.1 ∈ range f := fun b => by
    cases b
    · exact (hHe 1 h01.2).1 ▸ hHf 0 h01.1
    · exact (hHe 1 h01.2).2 ▸ hHf 1 h01.2
  have hne : (α.endPoint (i, false)).proj.1 ≠ (α.endPoint (i, true)).proj.1 := fun e =>
    zero_ne_one (hd.2.2.2.2 i i 0 h01.1 1 h01.2 e).2
  set h0 := (α.endPoint (i, false)).height with hh0
  set h1 := (α.endPoint (i, true)).height with hh1
  have hedge : SameBoundaryEdge (α.endPoint (i, false)).proj.1 (α.endPoint (i, true)).proj.1 := by
    obtain ⟨v, hv⟩ := hends false
    obtain ⟨w, hw⟩ := hends true
    rw [← hv, ← hw]
    exact hf.sameBoundaryEdge
      (hf.zero_of_isBoundaryPoint (hv ▸ α.isTangleBand.end_boundary i false))
      (hf.zero_of_isBoundaryPoint (hw ▸ α.isTangleBand.end_boundary i true))
  have hh01 : h0 ≠ h1 := α.isTangleBand.heights_ne (i, false) (i, true) (by simp) hedge
  -- the heights on the arc change at constant speed
  let Hts : α.toTangle.Heights :=
    { loopHeight := fun j t => (α.loop j t).height
      loopLength := fun j t => (α.loop j t).vector.2
      arcHeight := fun j => if j = i then fun t => h0 + t * (h1 - h0) else
        fun t => (α.arc j t).height
      arcLength := fun j t => (α.arc j t).vector.2
      contDiff_loopHeight := fun j => contMDiff_iff_contDiff.1
        (contMDiff_height.comp (α.isTangleBand.loops.smooth j))
      contDiff_loopLength := fun j => contMDiff_iff_contDiff.1
        (contMDiff_vectorSnd.comp (α.isTangleBand.loops.smooth j))
      contDiffOn_arcHeight := fun j => by
        split_ifs
        · exact (contDiff_const.add (contDiff_id.mul contDiff_const)).contDiffOn
        · exact contMDiffOn_iff_contDiffOn.1
            (contMDiff_height.comp_contMDiffOn (α.isTangleBand.smooth j))
      contDiffOn_arcLength := fun j => contMDiffOn_iff_contDiffOn.1
        (contMDiff_vectorSnd.comp_contMDiffOn (α.isTangleBand.smooth j))
      periodic_loopHeight := fun j t => by simp only [α.isTangleBand.loops.periodic j t]
      periodic_loopLength := fun j t => by simp only [α.isTangleBand.loops.periodic j t]
      loopHeight_mem := α.isTangleBand.loop_height
      arcHeight_mem := fun j t ht => by
        split_ifs
        · have h := Tangle.convexComb_mem ht (α.isTangleBand.arc_height i _ (endTime_mem false))
            (α.isTangleBand.arc_height i _ (endTime_mem true))
          show h0 + t * (h1 - h0) ∈ Ioo (0 : ℝ) 1
          rwa [show h0 + t * (h1 - h0) = (1 - t) * h0 + t * h1 by ring]
        · exact α.isTangleBand.arc_height j t ht
      loopLength_pos := fun j t => by
        obtain ⟨l, hl, e⟩ := hd.1 j t
        rw [e]; exact hl
      arcLength_pos := fun j t ht => by
        obtain ⟨l, hl, e⟩ := hd.2.1 j t ht
        simpa [e] using hl
      mul_pos := fun x y hne hxy => by
        have hkey : ¬(α.toTangle.pointAt x).proj.1 = (α.toTangle.pointAt y).proj.1 := fun e =>
          hne (by
            rcases x with ⟨j, s⟩ | ⟨j, s, hs⟩ <;> rcases y with ⟨k, t⟩ | ⟨k, t, ht⟩
            · obtain ⟨rfl, n, rfl⟩ := hd.2.2.1 j k s t e
              have hper := congrArg Bundle.TotalSpace.proj
                ((α.isTangleBand.loops.periodic j).int_mul n s)
              rw [mul_one] at hper
              exact hper.symm
            · exact absurd e (hd.2.2.2.1 j k s t ht)
            · exact absurd e.symm (hd.2.2.2.1 k j t s hs)
            · obtain ⟨rfl, rfl⟩ := hd.2.2.2.2 j k s hs t ht e
              rfl)
        replace hxy := hxy.resolve_left hkey
        have hbd := Tangle.isBoundaryPoint_of_sameBoundaryEdge hxy
        have hsame : ∀ z : α.toTangle.Param, (𝓡∂ 2).IsBoundaryPoint (α.toTangle.pointAt z).proj.1 →
            Sum.elim (fun a => (α.loop a.1 a.2).height)
              (fun a => (if a.1 = i then fun t => h0 + t * (h1 - h0) else
                fun t => (α.arc a.1 t).height) (a.2 : ℝ)) z =
              (α.toTangle.pointAt z).height := fun z hz => by
          rcases z with ⟨j, s⟩ | ⟨j, s, hs⟩
          · rfl
          · rcases eq_endpoints_or_mem_Ioo_of_mem_Icc hs with rfl | rfl | hs'
            · by_cases hj : j = i <;> simp [Tangle.pointAt, hj, hh0, Tangle.endPoint, endTime]
            · by_cases hj : j = i <;> simp [Tangle.pointAt, hj, hh1, Tangle.endPoint, endTime]
            · exact absurd (α.isTangleBand.arc_interior j s hs')
                ((𝓡∂ 2).disjoint_interior_boundary.notMem_of_mem_right hz)
        rw [hsame x hbd.1, hsame y hbd.2]
        exact mul_self_pos.2 (sub_ne_zero.2 (Tangle.height_ne_of_sameBoundaryEdge hne hxy)) }
  have hv : α.toTangle.IsVertical := ⟨hd.1, hd.2.1⟩
  set α₁ : StatedTangle S.punctured := ⟨Hts.tangle hv, α.state⟩
  have hd₁ : α₁.toTangle.IsEmbeddedDiagram :=
    ⟨(Hts.isVertical_tangle hv).loop, (Hts.isVertical_tangle hv).arc, hd.2.2.1, hd.2.2.2.1,
      hd.2.2.2.2⟩
  have hαh : ∀ j, j ≠ i → ∀ t ∈ Icc (0 : ℝ) 1, α₁.arc j t = α.arc j t := fun j hj t ht => by
    obtain ⟨l, -, e⟩ := hd.2.1 j t ht
    simp [α₁, Tangle.Heights.tangle, Tangle.Heights.arcStage, Hts, hj]
    exact (eq_vertPoint (by simp [e])).symm
  have hαl : ∀ j t, α₁.loop j t = α.loop j t := fun j t => by
    obtain ⟨l, -, e⟩ := hd.1 j t
    simp [α₁, Tangle.Heights.tangle, Tangle.Heights.loopStage, Hts]
    exact (eq_vertPoint (by simp [e])).symm
  have hlin : ∀ t ∈ Icc (0 : ℝ) 1, (α₁.arc i t).height = h0 + t * (h1 - h0) := fun t _ => by
    simp [α₁, Tangle.Heights.tangle, Tangle.Heights.arcStage, Hts]
  -- the sweep
  obtain ⟨W, hW, hWmem⟩ := α.toTangle.exists_isOpen_avoiding i
  obtain ⟨g, d, hdpos, hg, hg0, hgrest, hgint, hgW, hgf⟩ :=
    exists_sweep_into_chart hf hW (range_subset_iff.2 fun p => (hWmem _).2
      ⟨fun j t e => hloop j t ⟨p, e⟩, fun j hj t ht e => harc j hj t ht ⟨p, e⟩⟩)
    (contMDiff_shadow.comp_contMDiffOn (α.isTangleBand.smooth i))
    (α.isTangleBand.arc_interior i) hH (fun q hq => (hWmem _).2 (hav q hq)) hH0 hHf hHe
  obtain ⟨γ, hT, hiso, hγ⟩ := α₁.exists_isIsotopic_swept S.puncturedOrientation ⟨hd₁.1, hd₁.2.1⟩ i
    (sub_ne_zero.2 hh01.symm) hlin hg (fun t _ => hg0 t) hdpos
    (fun s _ t _ h => (hgrest s t h).trans (hg0 t).symm) hgint
    (fun s hs t ht => (hWmem _).1 (hgW (s, t) ⟨hs, ht⟩))
  set β : StatedTangle S.punctured := .ofStrands _ hT α₁.state
  have hβi : ∀ t ∈ Icc (0 : ℝ) 1, (β.arc i t).proj = (g (1, t), h0 + t * (h1 - h0)) :=
    fun t ht => by
      rw [← hlin t ht]
      simpa [β, StatedTangle.ofStrands] using hγ t ht
  have hβo : ∀ j, j ≠ i → ∀ t ∈ Icc (0 : ℝ) 1, β.arc j t = α.arc j t := fun j hj t ht => by
    rw [← hαh j hj t ht]
    show update α₁.toTangle.strands (.inr i) γ (.inr j) t = _
    exact congrFun (update_of_ne (fun h => hj (Sum.inr.inj h)) _ _) t
  have hβl : ∀ j t, β.loop j t = α.loop j t := fun j t => by
    rw [← hαl j t]
    show update α₁.toTangle.strands (.inr i) γ (.inl j) t = _
    exact congrFun (update_of_ne Sum.inl_ne_inr _ _) t
  have hβe : ∀ s, (β.endPoint s).proj = (α.endPoint s).proj := fun ⟨j, b⟩ => by
    show (β.arc j (endTime b)).proj = (α.arc j (endTime b)).proj
    by_cases hj : j = i
    · rw [hj, hβi _ (endTime_mem b),
        hgrest 1 _ (by cases b <;> [left; right] <;> simp [endTime, hdpos])]
      refine Prod.ext rfl ?_
      cases b <;> simp [endTime, hh0, hh1, Tangle.endPoint, FramedPoint.height]
    · rw [hβo j hj _ (endTime_mem b)]
  obtain ⟨k, hk, c, hki, heq, hc⟩ := exists_smul_of_arc_in_column_chart (u := u) hf (α := β) i
    (fun t ht => by rw [hβi t ht]; exact hgf t ht)
    (fun j t => by rw [hβl]; exact hloop j t)
    (fun j hj t ht => by rw [hβo j hj t ht]; exact harc j hj t ht)
    (by rw [hβe, hβe]; exact hne)
    (fun t ht => by
      show (β.arc i t).proj.2 ∈ uIcc (β.endPoint (i, false)).proj.2 (β.endPoint (i, true)).proj.2
      rw [hβi t ht, hβe, hβe, show h0 + t * (h1 - h0) = (1 - t) • h0 + t • h1 by
        simp [smul_eq_mul]; ring]
      exact convex_uIcc h0 h1 left_mem_uIcc right_mem_uIcc (sub_nonneg.2 ht.2) ht.1 (by ring))
    (fun s hs he => by
      rw [show (β.endPoint s).height = (α.endPoint s).height from congrArg Prod.snd (hβe s),
        show (β.endPoint (i, false)).height = h0 from congrArg Prod.snd (hβe _),
        show (β.endPoint (i, true)).height = h1 from congrArg Prod.snd (hβe _)]
      rw [hβe, hβe] at he
      exact hgap s hs he)
  refine ⟨k, hk, c, hki, ?_, hc⟩
  rw [mk_congr (Tangle.Heights.isIsotopic α Hts hv), mk_congr hiso, heq]
  refine congrArg _ (mk_congr (StatedTangle.isIsotopic_of_statedEnds_eq ?_ ?_))
  · show (⋃ j, range (β.loop j)) ∪ (⋃ j, β.arc (k j) '' Icc 0 1) =
      (⋃ j, range (α.loop j)) ∪ ⋃ j, α.arc (k j) '' Icc 0 1
    exact congrArg₂ _ (iUnion_congr fun j => congrArg range (funext (hβl j)))
      (iUnion_congr fun j => image_congr (hβo _ (hki j)))
  · simp only [StatedTangle.statedEnds]
    refine congrArg range (funext fun p => Prod.ext ?_ rfl)
    exact hβe (k p.1, p.2)

/-- In positive order, on a surface with a marked point on every boundary circle, a trivial arc of
an embedded diagram is removed at the cost of a factor, and positive order is kept. -/
theorem exists_smul_of_isTrivialArc_of_isPositivelyOrdered
    (hS : ∀ x ∈ S.boundary, ∃ p ∈ S.marked, p ∈ connectedComponentIn S.boundary x)
    {α : StatedTangle S.punctured} (hd : α.toTangle.IsEmbeddedDiagram)
    (hp : α.toTangle.IsPositivelyOrdered) {i : Fin α.numArcs} (hi : α.toTangle.IsTrivialArc i) :
    ∃ (β : StatedTangle S.punctured) (c : R), β.toTangle.IsEmbeddedDiagram ∧
      β.toTangle.IsPositivelyOrdered ∧ β.numArcs < α.numArcs ∧
      β.statedEnds ⊆ α.statedEnds ∧
      mk S.puncturedOrientation u α = c • mk S.puncturedOrientation u β := by
  have hm : HasMarkedCircle (α.endPoint (i, false)).proj.1 := hS _
    (ModelWithCorners.isBoundaryPoint_iff_isBoundaryPoint_val.1
      (α.isTangleBand.end_boundary i false))
  obtain ⟨H, hH, -, hH1, hHe, hav⟩ := id hi
  obtain ⟨f, hf, hHf, -, harc⟩ := exists_edgeChart_of_isTrivialArc hm hH hH1
    (hHe 1 (right_mem_Icc.2 zero_le_one)).1 hav
  have hE := hHe 1 (right_mem_Icc.2 zero_le_one)
  obtain ⟨g, hg, c, -, h, -⟩ := exists_smul_of_isTrivialArc (u := u) hd hi hm
    fun s hs he => height_notMem_uIcc_of_isPositivelyOrdered hf hp
      (hE.1 ▸ hHf 0 (left_mem_Icc.2 zero_le_one)) (hE.2 ▸ hHf 1 (right_mem_Icc.2 zero_le_one))
      (harc s.1 hs _ (endTime_mem s.2)) hm he
  refine ⟨⟨α.toTangle.restrict id g injective_id hg, fun x => α.state (g x.1, x.2)⟩, c,
    hd.restrict (hf := injective_id) (hg := hg),
    fun x y hxy => hp (g x.1, x.2) (g y.1, y.2) hxy, ?_, ?_, h⟩
  · simpa using Fintype.card_subtype_lt (p := fun j : Fin α.numArcs => j ≠ i) (x := i) (by simp)
  · rintro _ ⟨x, rfl⟩
    exact ⟨(g x.1, x.2), rfl⟩

end StatedSkeinAlgebra

end Canon.Skein

end
