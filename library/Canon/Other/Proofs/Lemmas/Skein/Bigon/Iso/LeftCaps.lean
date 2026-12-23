import Canon.Other.Proofs.Lemmas.Manifold.PlaneCurves.HalfPlaneInterleave
import Canon.Other.Proofs.Lemmas.Skein.Bigon.Cut.Restate
import Canon.Other.Proofs.Lemmas.Skein.Bigon.Iso.StripChart
import Canon.Other.Proofs.Lemmas.Skein.StatedSpanning.TrivialRemoval
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Removing an innermost arc at the left edge of the bigon

A diagram without double points whose ends all lie on the left edge of the bigon has an arc with
no end of another arc between its ends. A corridor at the left edge contains this arc and, after
a change of the heights of the other arcs away from their ends, only heights of theirs outside the
interval between the heights of its ends. So the arc is a factor.

## Main results

* `Canon.Skein.Bigon.exists_innermost`
* `Canon.Skein.Bigon.exists_smul_of_left`
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace Canon.Skein.Bigon

open Real (smoothTransition)

/-- Every point of the boundary of the bigon is on the circle of a marked point. -/
lemma exists_marked_mem_connectedComponentIn (x : bigon.carrier) (hx : x ∈ bigon.boundary) :
    ∃ p ∈ bigon.marked, p ∈ connectedComponentIn bigon.boundary x := by
  have himage : SmoothDisc.val '' bigon.boundary = Metric.sphere 0 1 := by
    ext v
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact mem_sphere_zero_iff_norm.2 (SmoothDisc.mem_boundary_iff.1 hz)
    · intro hv
      have hv' := mem_sphere_zero_iff_norm.1 hv
      exact ⟨SmoothDisc.clamp v, SmoothDisc.mem_boundary_iff.2
        (by rw [SmoothDisc.val_clamp hv'.le, hv']), SmoothDisc.val_clamp hv'.le⟩
  have hconn : IsPreconnected bigon.boundary := by
    refine SmoothDisc.isEmbedding_val.isInducing.isPreconnected_image.1 ?_
    rw [himage]
    exact isPreconnected_sphere (by simp [← Module.finrank_eq_rank]) 0 1
  classical
  refine ⟨SmoothDisc.clamp (Canon.planePoint 0 1), Finset.mem_insert_self _ _,
    hconn.subset_connectedComponentIn hx subset_rfl (SmoothDisc.mem_boundary_iff.2 ?_)⟩
  rw [val_clamp_planePoint (by norm_num), ← sq_eq_sq₀ (norm_nonneg _) zero_le_one,
    Canon.norm_sq_plane]
  simp

/-- The interior of an arc is off both edges. -/
lemma stripInv_arc_mem_Ioo (T : Tangle bigon.punctured) (i : Fin T.numArcs) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) : (stripInv (T.arc i t).proj.1).1 ∈ Ioo (0 : ℝ) 1 :=
  isInteriorPoint_iff (q := (T.arc i t).proj).1 (T.isTangleBand.arc_interior i t ht)

/-- The strip coordinates along an arc are continuous. -/
lemma continuousOn_stripInv_arc (T : Tangle bigon.punctured) (i : Fin T.numArcs) :
    ContinuousOn (fun t => stripInv (T.arc i t).proj.1) (Icc 0 1) :=
  continuous_stripInv.comp_continuousOn
    ((contMDiff_shadow.comp_contMDiffOn (T.isTangleBand.smooth i)).continuousOn)

/-- An end on the left edge of an embedded diagram is determined by its place. -/
lemma eq_of_stripInv_snd {T : Tangle bigon.punctured} (hd : T.IsEmbeddedDiagram) {p q : T.End}
    (hp : (stripInv (T.endPoint p).proj.1).1 = 0) (hq : (stripInv (T.endPoint q).proj.1).1 = 0)
    (h : (stripInv (T.endPoint p).proj.1).2 = (stripInv (T.endPoint q).proj.1).2) : p = q := by
  have e : (T.endPoint p).proj.1 = (T.endPoint q).proj.1 := by
    rw [← stripPoint_stripInv (T.endPoint p).proj.1, ← stripPoint_stripInv (T.endPoint q).proj.1,
      hp, hq, h]
  obtain ⟨h1, h2⟩ := hd.2.2.2.2 p.1 q.1 _ (endTime_mem p.2) _ (endTime_mem q.2) e
  refine Prod.ext h1 ?_
  revert h2
  cases p.2 <;> cases q.2 <;> simp [endTime]

/-- Of the arcs of an embedded diagram with all ends on the left edge one has no end of another
arc between its ends. -/
lemma exists_innermost {T : Tangle bigon.punctured} (hd : T.IsEmbeddedDiagram)
    (hl : ∀ p : T.End, (stripInv (T.endPoint p).proj.1).1 = 0) (hn : 0 < T.numArcs) :
    ∃ i, ∀ p : T.End, p.1 ≠ i → (stripInv (T.endPoint p).proj.1).2 ∉
      uIcc (stripInv (T.endPoint (i, false)).proj.1).2
        (stripInv (T.endPoint (i, true)).proj.1).2 := by
  set y : T.End → ℝ := fun p => (stripInv (T.endPoint p).proj.1).2 with hy
  have hinj : ∀ {p q}, y p = y q → p = q := fun {p q} => eq_of_stripInv_snd hd (hl p) (hl q)
  have : Nonempty (Fin T.numArcs) := ⟨⟨0, hn⟩⟩
  obtain ⟨i, -, hi⟩ := Finset.exists_min_image Finset.univ
    (fun j => |y (j, true) - y (j, false)|) Finset.univ_nonempty
  refine ⟨i, fun p hp hmem => ?_⟩
  obtain ⟨e, he⟩ : ∃ e, y (i, e) < y (i, !e) := by
    rcases lt_or_gt_of_ne (fun h => by simpa using hinj h : y (i, false) ≠ y (i, true)) with h | h
    exacts [⟨false, h⟩, ⟨true, h⟩]
  have hlo : y (i, e) < y p ∧ y p < y (i, !e) := by
    have h : y p ∈ Icc (y (i, e)) (y (i, !e)) := by
      change y p ∈ uIcc (y (i, false)) (y (i, true)) at hmem
      rcases e with - | -
      · rwa [uIcc_of_le (show y (i, false) ≤ y (i, true) from he.le)] at hmem
      · rwa [uIcc_of_ge (show y (i, true) ≤ y (i, false) from he.le)] at hmem
    exact ⟨h.1.lt_of_ne fun h' => hp (congrArg Prod.fst (hinj h')).symm,
      h.2.lt_of_ne fun h' => hp (congrArg Prod.fst (hinj h'))⟩
  obtain ⟨j, b⟩ := p
  -- the curve of an arc, starting at a chosen end
  set γ : T.End → ℝ → ℂ := fun q t => Complex.equivRealProdCLM.symm
    (stripInv (T.arc q.1 (cond q.2 (1 - t) t)).proj.1) with hγ
  have hτ : ∀ (c : Bool) {t : ℝ}, t ∈ Icc (0 : ℝ) 1 → cond c (1 - t) t ∈ Icc (0 : ℝ) 1 :=
    fun c t ht => by cases c <;> simp only [cond_true, cond_false, mem_Icc] <;>
      constructor <;> linarith [ht.1, ht.2]
  have hγc : ∀ q, ContinuousOn (γ q) (Icc 0 1) := fun q =>
    (Complex.equivRealProdCLM.symm.continuous.comp_continuousOn'
      ((continuousOn_stripInv_arc T q.1).comp
        (show ContinuousOn (fun t : ℝ => cond q.2 (1 - t) t) (Icc 0 1) by
          cases q.2 <;> simp <;> fun_prop) fun t => hτ q.2))
  have hγre : ∀ q, ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ (γ q t).re := fun q t _ => by
    simp only [hγ, Complex.equivRealProdCLM_symm_apply_re]
    exact (stripInv_mem _).1
  have hγend : ∀ q, (γ q 0).re = 0 ∧ (γ q 1).re = 0 ∧ (γ q 0).im = y q ∧
      (γ q 1).im = y (q.1, !q.2) := fun ⟨k, c⟩ => by
    have h0 := hl (k, c)
    have h1 := hl (k, !c)
    cases c <;> simp [hγ, hy, Tangle.endPoint, endTime] at h0 h1 ⊢ <;> simp [h0, h1]
  have key : ∀ q q' : T.End, y q < y q' → y q' < y (q.1, !q.2) →
      y (q.1, !q.2) < y (q'.1, !q'.2) → q.1 = q'.1 := fun q q' h1 h2 h3 => by
    obtain ⟨a0, a1, a2, a3⟩ := hγend q
    obtain ⟨c0, c1, c2, c3⟩ := hγend q'
    obtain ⟨s, hs, t, ht, est⟩ := PlaneCurves.exists_eq_of_interleaved (hγc q) (hγc q') (hγre q)
      (hγre q') a0 a1 c0 c1 (by rw [a2, c2]; exact h1) (by rw [c2, a3]; exact h2)
      (by rw [a3, c3]; exact h3)
    have e' := Complex.equivRealProdCLM.symm.injective est
    have e'' : (T.arc q.1 (cond q.2 (1 - s) s)).proj.1 =
        (T.arc q'.1 (cond q'.2 (1 - t) t)).proj.1 := by
      rw [← stripPoint_stripInv (T.arc q.1 _).proj.1, e', stripPoint_stripInv]
    exact (hd.2.2.2.2 q.1 q'.1 _ (hτ q.2 hs) _ (hτ q'.2 ht) e'').1
  by_cases hlow : y (j, !b) < y (i, e)
  · exact hp (key (j, !b) (i, e) hlow (by simpa using hlo.1) (by simpa using hlo.2))
  by_cases hhigh : y (i, !e) < y (j, !b)
  · exact hp (key (i, e) (j, b) hlo.1 hlo.2 hhigh).symm
  push Not at hlow hhigh
  have h2 : y (i, e) ≠ y (j, !b) ∧ y (j, !b) ≠ y (i, !e) :=
    ⟨fun h => hp (congrArg Prod.fst (hinj h)).symm, fun h => hp (congrArg Prod.fst (hinj h))⟩
  have hlow' := hlow.lt_of_ne h2.1
  have hhigh' := hhigh.lt_of_ne h2.2
  have hlt : |y (j, true) - y (j, false)| < |y (i, true) - y (i, false)| := by
    cases b <;> cases e <;> simp only [Bool.not_true, Bool.not_false] at * <;>
      (rw [abs_lt, abs_sub_comm]; first
        | (rw [abs_of_pos (by linarith)]; constructor <;> linarith)
        | (rw [abs_of_neg (by linarith)]; constructor <;> linarith))
  exact absurd hlt (not_lt.2 (hi j (Finset.mem_univ _)))

variable {R : Type*} [CommRing R] {u : Rˣ}

/-- An embedded diagram without loops in positive order with all ends on the left edge is a
multiple of one with fewer arcs, unless it is empty. -/
theorem exists_smul_of_left {α : StatedTangle bigon.punctured}
    (hd : α.toTangle.IsEmbeddedDiagram) (hp : α.toTangle.IsPositivelyOrdered)
    (h0 : α.numLoops = 0) (hl : ∀ p : α.End, (stripInv (α.endPoint p).proj.1).1 = 0)
    (hn : 0 < α.numArcs) :
    ∃ (β : StatedTangle bigon.punctured) (c : R), β.toTangle.IsEmbeddedDiagram ∧
      β.toTangle.IsPositivelyOrdered ∧ β.numLoops = 0 ∧
      (∀ p : β.End, (stripInv (β.endPoint p).proj.1).1 = 0) ∧ β.numArcs < α.numArcs ∧
      StatedSkeinAlgebra.mk bigon.puncturedOrientation u α =
        c • StatedSkeinAlgebra.mk bigon.puncturedOrientation u β := by
  classical
  obtain ⟨i, hi⟩ := exists_innermost hd hl hn
  set y : α.End → ℝ := fun p => (stripInv (α.endPoint p).proj.1).2 with hy
  set X : Fin α.numArcs → ℝ → ℝ := fun j t => (stripInv (α.arc j t).proj.1).1 with hX
  set Y : Fin α.numArcs → ℝ → ℝ := fun j t => (stripInv (α.arc j t).proj.1).2 with hY
  have hXc : ∀ j, ContinuousOn (X j) (Icc 0 1) := fun j =>
    continuous_fst.comp_continuousOn (continuousOn_stripInv_arc α.toTangle j)
  have hYc : ∀ j, ContinuousOn (Y j) (Icc 0 1) := fun j =>
    continuous_snd.comp_continuousOn (continuousOn_stripInv_arc α.toTangle j)
  have hX1 : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, X j t < 1 := fun j t ht => by
    rcases eq_endpoints_or_mem_Ioo_of_mem_Icc ht with rfl | rfl | ht'
    · exact (hl (j, false)).trans_lt one_pos
    · exact (hl (j, true)).trans_lt one_pos
    · exact (stripInv_arc_mem_Ioo α.toTangle j ht').2
  -- the middle and half the width of the interval of the arc
  set m := (y (i, false) + y (i, true)) / 2 with hm
  set w := |y (i, true) - y (i, false)| / 2 with hw
  have hy_ne : y (i, false) ≠ y (i, true) := fun h => by
    simpa using eq_of_stripInv_snd hd (hl _) (hl _) h
  have hw0 : 0 < w := half_pos (abs_pos.2 (sub_ne_zero.2 hy_ne.symm))
  have hout : ∀ p : α.End, p.1 ≠ i → w < |y p - m| := fun p hpi => by
    have h := hi p hpi
    rw [mem_uIcc, not_or, not_and_or, not_and_or, not_le, not_le, not_le, not_le] at h
    simp only [hm, hw, lt_abs]
    rcases le_total (y (i, false)) (y (i, true)) with hle | hle
    · rw [abs_of_nonneg (sub_nonneg.2 hle)]
      rcases h.1 with h | h
      exacts [.inr (by linarith), .inl (by linarith)]
    · rw [abs_of_nonpos (sub_nonpos.2 hle)]
      rcases h.2 with h | h
      exacts [.inr (by linarith), .inl (by linarith)]
  obtain ⟨d, hwd, hfar⟩ : ∃ d, w < d ∧ ∀ p : α.End, p.1 ≠ i → d < |y p - m| := by
    have h1 : ∀ᶠ d in 𝓝[>] w, ∀ p : α.End, p.1 ≠ i → d < |y p - m| :=
      eventually_all.2 fun p => eventually_imp_distrib_left.2 fun hpi => by
        filter_upwards [Ioo_mem_nhdsGT (hout p hpi)] with d hd using hd.2
    exact (h1.and self_mem_nhdsWithin).exists.imp fun d h => ⟨h.2, h.1⟩
  have hd0 : 0 < d := hw0.trans hwd
  have hend : ∀ b, |y (i, b) - m| ≤ w := fun b => by
    simp only [hm, hw]
    rcases le_total (y (i, false)) (y (i, true)) with hle | hle
    · rw [abs_of_nonneg (sub_nonneg.2 hle), abs_le]
      cases b <;> constructor <;> linarith
    · rw [abs_of_nonpos (sub_nonpos.2 hle), abs_le]
      cases b <;> constructor <;> linarith
  -- outside the strip of width `d` the arc keeps away from the edge
  set C := {t ∈ Icc (0 : ℝ) 1 | d ≤ |Y i t - m|} with hC
  have hCc : IsCompact C :=
    isCompact_Icc.of_isClosed_subset
      (((hYc i).sub continuousOn_const).abs.preimage_isClosed_of_isClosed isClosed_Icc
        (isClosed_Ici (a := d))) (sep_subset _ _)
  obtain ⟨δ, hδ, hδC⟩ : ∃ δ > 0, ∀ t ∈ C, 2 * δ ≤ X i t := by
    rcases C.eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, fun t ht => absurd (h ▸ ht) (notMem_empty t)⟩
    obtain ⟨t₀, ht₀, hmin⟩ := hCc.exists_isMinOn h ((hXc i).mono (sep_subset _ _))
    have hpos : 0 < X i t₀ := by
      rcases eq_endpoints_or_mem_Ioo_of_mem_Icc ht₀.1 with rfl | rfl | h'
      · exact absurd ht₀.2 (not_le.2 ((hend false).trans_lt hwd))
      · exact absurd ht₀.2 (not_le.2 ((hend true).trans_lt hwd))
      · exact (stripInv_arc_mem_Ioo α.toTangle i h').1
    exact ⟨X i t₀ / 2, half_pos hpos, fun t ht => by linarith [isMinOn_iff.1 hmin t ht]⟩
  obtain ⟨L, hL⟩ := (isCompact_Icc.image_of_continuousOn (f := fun t => |Y i t - m|)
    ((hYc i).sub continuousOn_const).abs).bddAbove
  obtain ⟨f, hf, hnarrow, hwide⟩ :=
    exists_corridor m hd0 hδ (show (0 : ℝ) < max L 0 + 1 by positivity)
  have hr : ∀ t ∈ Icc (0 : ℝ) 1, (α.arc i t).proj.1 ∈ range f := fun t ht => by
    refine hwide _ (hX1 i t ht) ?_
    by_cases h : d ≤ |Y i t - m|
    · exact .inr ⟨hδC t ⟨ht, h⟩, (hL ⟨t, ht, rfl⟩).trans_lt
        (lt_add_of_le_of_pos (le_max_left _ _) one_pos)⟩
    · exact .inl (not_le.1 h)
  -- near their starts the other arcs avoid the corridor
  have hev : ∀ᶠ t in 𝓝[Icc (0 : ℝ) 1] 0, ∀ j, j ≠ i → X j t < δ ∧ d < |Y j t - m| :=
    eventually_all.2 fun j => eventually_imp_distrib_left.2 fun hj => by
      have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
      exact ((hXc j 0 h0).eventually (Iio_mem_nhds ((hl (j, false)).trans_lt hδ))).and
        ((((hYc j).sub continuousOn_const).abs 0 h0).eventually
          (Ioi_mem_nhds (hfar (j, false) hj)))
  obtain ⟨ρ, hρ, hρ'⟩ := Metric.mem_nhdsWithin_iff.1 hev
  set ε := min (ρ / 2) 1 with hε
  have hε0 : 0 < ε := lt_min (half_pos hρ) one_pos
  have hstart : ∀ j, j ≠ i → ∀ t ∈ Icc (0 : ℝ) 1, t ≤ ε →
      (α.arc j t).proj.1 ∉ range f := fun j hj t ht htε h => by
    obtain ⟨hx, hy'⟩ := hρ' ⟨by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
      linarith [min_le_left (ρ / 2) 1], ht⟩ j hj
    exact absurd (hnarrow _ h hx.le) (not_lt.2 hy'.le)
  -- the other arcs take the height of their final end soon after the start
  set h₀ : α.End → ℝ := fun p => (α.endPoint p).height with hh₀
  let H : α.toTangle.Heights :=
    { loopHeight := fun j t => (α.loop j t).height
      loopLength := fun j t => (α.loop j t).vector.2
      arcHeight := fun j t => if j = i then (α.arc j t).height else
        (1 - smoothTransition (t / ε)) * h₀ (j, false) +
          smoothTransition (t / ε) * h₀ (j, true)
      arcLength := fun j t => (α.arc j t).vector.2
      contDiff_loopHeight := fun j => (h0 ▸ j : Fin 0).elim0
      contDiff_loopLength := fun j => (h0 ▸ j : Fin 0).elim0
      contDiffOn_arcHeight := fun j => by
        by_cases hj : j = i
        · simp only [if_pos hj]
          exact contMDiffOn_iff_contDiffOn.1
            (contMDiff_height.comp_contMDiffOn (α.isTangleBand.smooth j))
        · simp only [if_neg hj]
          have hs : ContDiff ℝ ∞ fun t : ℝ => smoothTransition (t / ε) :=
            smoothTransition.contDiff.comp (contDiff_id.div_const _)
          exact (((contDiff_const.sub hs).mul contDiff_const).add
            (hs.mul contDiff_const)).contDiffOn
      contDiffOn_arcLength := fun j => contMDiffOn_iff_contDiffOn.1
        (contMDiff_vectorSnd.comp_contMDiffOn (α.isTangleBand.smooth j))
      periodic_loopHeight := fun j => (h0 ▸ j : Fin 0).elim0
      periodic_loopLength := fun j => (h0 ▸ j : Fin 0).elim0
      loopHeight_mem := fun j => (h0 ▸ j : Fin 0).elim0
      arcHeight_mem := fun j t ht => by
        split_ifs
        · exact α.isTangleBand.arc_height j t ht
        · exact Tangle.convexComb_mem ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩
            (α.isTangleBand.arc_height j _ (endTime_mem false))
            (α.isTangleBand.arc_height j _ (endTime_mem true))
      loopLength_pos := fun j => (h0 ▸ j : Fin 0).elim0
      arcLength_pos := fun j t ht => by
        obtain ⟨l, hl', e⟩ := hd.2.1 j t ht
        simpa [e] using hl'
      mul_pos := fun p q hne hpq => by
        rcases p with ⟨j, s⟩ | ⟨j, s, hs⟩
        · exact (h0 ▸ j : Fin 0).elim0
        rcases q with ⟨k, t⟩ | ⟨k, t, ht⟩
        · exact (h0 ▸ k : Fin 0).elim0
        have hkey : ¬(α.arc j s).proj.1 = (α.arc k t).proj.1 := fun e => by
          obtain ⟨rfl, rfl⟩ := hd.2.2.2.2 j k s hs t ht e
          exact hne rfl
        replace hpq := hpq.resolve_left hkey
        have hh := Tangle.height_ne_of_sameBoundaryEdge hne hpq
        have hbd := Tangle.isBoundaryPoint_of_sameBoundaryEdge hpq
        have hside : ∀ l, ∀ r ∈ Icc (0 : ℝ) 1, (𝓡∂ 2).IsBoundaryPoint (α.arc l r).proj.1 →
            (if l = i then (α.arc l r).height else
              (1 - smoothTransition (r / ε)) * h₀ (l, false) +
                smoothTransition (r / ε) * h₀ (l, true)) = (α.arc l r).height :=
          fun l r hr hb => by
          rcases eq_endpoints_or_mem_Ioo_of_mem_Icc hr with rfl | rfl | hr'
          · simp [hh₀, Tangle.endPoint, endTime, FramedPoint.height]
          · split_ifs with hl'
            · rfl
            · rw [smoothTransition.one_of_one_le
                ((le_div_iff₀ hε0).2 (by rw [one_mul]; exact min_le_right _ _))]
              simp [hh₀, Tangle.endPoint, endTime, FramedPoint.height]
          · exact absurd (α.isTangleBand.arc_interior l r hr')
              ((𝓡∂ 2).disjoint_interior_boundary.notMem_of_mem_right hb)
        simp only [Tangle.pointAt, Sum.elim_inr] at hh hbd ⊢
        rw [hside j s hs hbd.1, hside k t ht hbd.2]
        exact mul_self_pos.2 (sub_ne_zero.2 hh) }
  have hv : α.toTangle.IsVertical := ⟨hd.1, hd.2.1⟩
  set α' : StatedTangle bigon.punctured := ⟨H.tangle hv, α.state⟩ with hα'
  have hd' : α'.toTangle.IsEmbeddedDiagram :=
    ⟨(Tangle.Heights.isVertical_tangle H hv).loop, (Tangle.Heights.isVertical_tangle H hv).arc,
      hd.2.2⟩
  have hpt : ∀ j t, (α'.arc j t).proj = ((α.arc j t).proj.1, H.arcHeight j t) := fun j t => by
    refine Prod.ext rfl ?_
    show (1 - 1 : ℝ) * _ + 1 * H.arcHeight j t = _
    ring
  have hends : ∀ p : α.End, (α'.endPoint p).proj = (α.endPoint p).proj := fun ⟨j, b⟩ => by
    refine (hpt j _).trans (Prod.ext rfl ?_)
    show (if j = i then (α.arc j (endTime b)).height else _) = _
    split_ifs with hj
    · rfl
    · cases b
      · simp [hh₀, Tangle.endPoint, endTime, FramedPoint.height]
      · rw [show (endTime true : ℝ) = 1 from rfl, smoothTransition.one_of_one_le
          ((le_div_iff₀ hε0).2 (by rw [one_mul]; exact min_le_right _ _))]
        simp [hh₀, Tangle.endPoint, endTime, FramedPoint.height]
  have hp' : α'.toTangle.IsPositivelyOrdered := fun p q hpq => by
    rw [hends p, hends q] at hpq
    show (α'.endPoint p).proj.2 < (α'.endPoint q).proj.2
    rw [hends p, hends q]
    exact hp p q hpq
  have hleft' : ∀ p : α'.End, (stripInv (α'.endPoint p).proj.1).1 = 0 := fun p => by
    rw [hends p]
    exact hl p
  have hoff : ∀ p : α'.End, p.1 ≠ i → (α'.endPoint p).proj.1 ∉ range f := fun p hpi h => by
    rw [hends p] at h
    exact absurd (hnarrow _ h ((hl p).trans_le hδ.le)) (not_lt.2 (hfar p hpi).le)
  have hgap : ∀ s : α'.End, s.1 ≠ i →
      SameBoundaryEdge (α'.endPoint (i, false)).proj.1 (α'.endPoint s).proj.1 →
      (α'.endPoint s).height ∉
        uIcc (α'.endPoint (i, false)).height (α'.endPoint (i, true)).height := fun s hs he =>
    StatedSkeinAlgebra.height_notMem_uIcc_of_isPositivelyOrdered hf hp'
      (hr _ (endTime_mem false)) (hr _ (endTime_mem true)) (hoff s hs)
      (exists_marked_mem_connectedComponentIn _
        (ModelWithCorners.isBoundaryPoint_iff_isBoundaryPoint_val.1
          (α'.isTangleBand.end_boundary i false))) he
  obtain ⟨g, hg, c, -, hmk⟩ := StatedSkeinAlgebra.exists_smul_of_arc_free (u := u) hf hd' i hr
    (A₀ := range fun j : {j : Fin α.numArcs // j ≠ i} => (α'.endPoint (j.1, true)).height)
    (finite_range _)
    (by
      rintro _ ⟨j, rfl⟩
      exact hgap (j.1, true) j.2
        (sameBoundaryEdge_of_eq (p := (α'.endPoint (i, false)).proj)
          (q := (α'.endPoint (j.1, true)).proj) (.inl (hleft' _))
          ((hleft' _).trans (hleft' _).symm)))
    (fun j => (h0 ▸ j : Fin 0).elim0)
    (fun j hj t ht h => by
      refine ⟨⟨j, hj⟩, ?_⟩
      have hεt : ε ≤ t := (not_le.1 fun h' => hstart j hj t ht h' h).le
      show (α'.endPoint (j, true)).proj.2 = (α'.arc j t).proj.2
      refine (congrArg Prod.snd (hends (j, true))).trans
        (Eq.trans ?_ (congrArg Prod.snd (hpt j t)).symm)
      dsimp only [H]
      split_ifs with h1
      · exact absurd h1 hj
      rw [smoothTransition.one_of_one_le ((one_le_div hε0).2 hεt)]
      simp [hh₀, Tangle.endPoint, endTime, FramedPoint.height])
    hgap
  refine ⟨⟨α'.toTangle.restrict id g injective_id hg, fun p => α'.state (g p.1, p.2)⟩, c,
    hd'.restrict (hf := injective_id) (hg := hg),
    fun p q hpq => hp' (g p.1, p.2) (g q.1, q.2) hpq, h0, fun p => hleft' (g p.1, p.2),
    ?_, ?_⟩
  · exact (Fintype.card_subtype_lt (p := fun j : Fin α.numArcs => j ≠ i) (x := i)
      (fun h => h rfl)).trans_eq (Fintype.card_fin _)
  · rw [StatedSkeinAlgebra.mk_congr (Tangle.Heights.isIsotopic α H hv)]
    exact hmk

end Canon.Skein.Bigon

end
