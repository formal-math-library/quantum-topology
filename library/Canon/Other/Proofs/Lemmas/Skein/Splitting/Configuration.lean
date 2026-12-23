import Canon.Other.Proofs.Lemmas.Skein.Splitting.Outlet

/-!
# Configurations in a slot, curve by curve

The loops and arcs of a configuration are treated alike as curves with their times. Over a slot
a configuration is compact, and near one of its points only nearby times of one curve occur.
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace Canon.Skein.Splitting

open Bigon (StripCurve coordSet IsStripTangle)

variable {n m : ℕ}

/-- The curves of a configuration, loops first. -/
def curves (loop : Fin n → StripCurve) (arc : Fin m → StripCurve) : Fin n ⊕ Fin m → StripCurve :=
  Sum.elim loop arc

/-- All times of a curve: the line for a loop and the unit interval for an arc. -/
def curveTimes : Fin n ⊕ Fin m → Set ℝ := Sum.elim (fun _ => univ) fun _ => Icc 0 1

/-- One time for every point of a curve. -/
def curvePeriod : Fin n ⊕ Fin m → Set ℝ := Sum.elim (fun _ => Ico 0 1) fun _ => Icc 0 1

/-- A time for every point is a time. -/
lemma curvePeriod_subset (k : Fin n ⊕ Fin m) : curvePeriod k ⊆ curveTimes k := by
  cases k
  exacts [subset_univ _, subset_rfl]

/-- The representative of a time. -/
def reduceTime : Fin n ⊕ Fin m → ℝ → ℝ := Sum.elim (fun _ => Int.fract) fun _ w => w

/-- The representative is one of the times for every point. -/
lemma reduceTime_mem {k : Fin n ⊕ Fin m} {w : ℝ} (hw : w ∈ curveTimes k) :
    reduceTime k w ∈ curvePeriod k := by
  cases k
  exacts [⟨Int.fract_nonneg w, Int.fract_lt_one w⟩, hw]

variable {loop : Fin n → StripCurve} {arc : Fin m → StripCurve}

/-- The coordinates of a configuration, curve by curve. -/
lemma mem_coordSet_iff_curves {q : ℝ × ℝ × ℝ} (h : IsStripTangle loop arc) :
    q ∈ coordSet loop arc ↔ ∃ k, ∃ w ∈ curvePeriod k, (curves loop arc k).coord w = q := by
  simp only [coordSet, mem_union, mem_iUnion, mem_range, mem_image, Sum.exists, curves,
    curvePeriod, Sum.elim_inl, Sum.elim_inr]
  refine or_congr_left (exists_congr fun i => ⟨fun ⟨s, hs⟩ => ?_, fun ⟨s, _, hs⟩ => ⟨s, hs⟩⟩)
  refine ⟨Int.fract s, ⟨Int.fract_nonneg s, Int.fract_lt_one s⟩, ?_⟩
  have := Function.Periodic.sub_int_mul_eq (f := (loop i).coord) (c := 1) (x := s)
    (h.loops i).periodic ⌊s⌋
  rw [mul_one] at this
  exact this.trans hs

namespace Configuration

variable (h : IsStripTangle loop arc)
include h

/-- The curve is the same at the representative of a time. -/
lemma coord_reduceTime (k : Fin n ⊕ Fin m) (w : ℝ) :
    (curves loop arc k).coord (reduceTime k w) = (curves loop arc k).coord w := by
  rcases k with i | i
  · have := Function.Periodic.sub_int_mul_eq (f := (loop i).coord) (c := 1) (x := w)
      (h.loops i).periodic ⌊w⌋
    rw [mul_one] at this
    exact this
  · rfl

/-- Every point of a curve is a point of the configuration. -/
lemma coord_mem {k : Fin n ⊕ Fin m} {w : ℝ} (hw : w ∈ curveTimes k) :
    (curves loop arc k).coord w ∈ coordSet loop arc :=
  (mem_coordSet_iff_curves h).2 ⟨k, _, reduceTime_mem hw, coord_reduceTime h k w⟩

/-- The first coordinate lies in the unit interval. -/
lemma x_mem {k : Fin n ⊕ Fin m} {w : ℝ} (hw : w ∈ curveTimes k) :
    (curves loop arc k).x w ∈ Icc (0 : ℝ) 1 := by
  rcases k with i | i
  exacts [Ioo_subset_Icc_self ((h.loops i).mem w).1, (h.arcs i).x_mem hw]

/-- The height coordinate lies strictly inside the unit interval. -/
lemma z_mem {k : Fin n ⊕ Fin m} {w : ℝ} (hw : w ∈ curveTimes k) :
    (curves loop arc k).z w ∈ Ioo (0 : ℝ) 1 := by
  rcases k with i | i
  exacts [((h.loops i).mem w).2, (h.arcs i).height w hw]

/-- Only ends have first coordinate zero or one. -/
lemma exists_end {k : Fin n ⊕ Fin m} {w : ℝ} (hw : w ∈ curveTimes k)
    (hx : (curves loop arc k).x w = 0 ∨ (curves loop arc k).x w = 1) :
    ∃ i b, k = .inr i ∧ w = endTime b := by
  rcases k with i | i
  · obtain ⟨h0, h1⟩ := ((h.loops i).mem w).1
    rcases hx with e | e
    exacts [absurd e h0.ne', absurd e h1.ne]
  · refine ⟨i, ?_⟩
    rcases eq_or_lt_of_le hw.1 with e | e
    · exact ⟨false, rfl, e.symm⟩
    rcases eq_or_lt_of_le hw.2 with e' | e'
    · exact ⟨true, rfl, e'⟩
    obtain ⟨a, b⟩ := (h.arcs i).interior w ⟨e, e'⟩
    rcases hx with ex | ex
    exacts [absurd ex a.ne', absurd ex b.ne]

/-- All coordinates are smooth. -/
lemma contDiff_coord (k : Fin n ⊕ Fin m) : ContDiff ℝ ∞ (curves loop arc k).coord := by
  obtain ⟨hx, hy, hz⟩ : (curves loop arc k).IsSmooth := by
    rcases k with i | i
    exacts [(h.loops i).smooth, (h.arcs i).smooth]
  exact hx.prodMk (hy.prodMk hz)

/-- The velocity of a curve in coordinates. -/
lemma hasDerivAt_coord (k : Fin n ⊕ Fin m) (w : ℝ) :
    HasDerivAt (curves loop arc k).coord (deriv (curves loop arc k).x w,
      deriv (curves loop arc k).y w, deriv (curves loop arc k).z w) w := by
  obtain ⟨hx, hy, hz⟩ : (curves loop arc k).IsSmooth := by
    rcases k with i | i
    exacts [(h.loops i).smooth, (h.arcs i).smooth]
  exact (hx.differentiable (by simp) w).hasDerivAt.prodMk
    ((hy.differentiable (by simp) w).hasDerivAt.prodMk (hz.differentiable (by simp) w).hasDerivAt)

/-- The shadow of a curve is regular. -/
lemma regular {k : Fin n ⊕ Fin m} {w : ℝ} (hw : w ∈ curveTimes k) :
    deriv (curves loop arc k).x w ≠ 0 ∨ deriv (curves loop arc k).y w ≠ 0 := by
  rcases k with i | i
  exacts [(h.loops i).regular w, (h.arcs i).regular w hw]

/-- Equal points are at one time of one curve, up to the period. -/
lemma eq_of_coord_eq {k k' : Fin n ⊕ Fin m} {w w' : ℝ} (hw : w ∈ curveTimes k)
    (hw' : w' ∈ curveTimes k') (e : (curves loop arc k).coord w = (curves loop arc k').coord w') :
    k = k' ∧ reduceTime k w = reduceTime k' w' := by
  rcases k with i | i <;> rcases k' with j | j
  · obtain rfl : i = j := by_contra fun hij => h.loops_ne i j hij w w' e
    obtain ⟨z, rfl⟩ := (h.loops i).injective w w' e
    exact ⟨rfl, (Int.fract_add_intCast w z).symm⟩
  · exact absurd e (h.loop_arc_ne i j w w' hw')
  · exact absurd e.symm (h.loop_arc_ne j i w' w hw)
  · obtain rfl : i = j := by_contra fun hij =>
      (h.arcs_disjoint i j hij).coord_ne w hw w' hw' e
    exact ⟨rfl, (h.arcs i).injective w hw w' hw' e⟩

end Configuration

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {o : ManifoldOrientation (𝓡∂ 2) F} (W : Slot o)

/-- The point of a slot depends continuously on its coordinates. -/
lemma Slot.continuous_point : Continuous W.point := by
  have hp : Continuous fun q : ℝ × ℝ × ℝ => planeCoords q.1 q.2.1 := by
    refine Topology.IsInducing.subtypeVal.continuous_iff.2 ?_
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    fin_cases i <;> simp <;> fun_prop
  exact (W.positive.1.continuous.comp hp).prodMk
    (continuous_const.add (continuous_const.mul
      (continuous_snd.snd.sub continuous_const)))

variable [T2Space F]

/-- The points of a configuration form a closed set of the thickening. -/
lemma Slot.isClosed_image_coordSet (h : IsStripTangle loop arc) :
    IsClosed (W.point '' coordSet loop arc) := by
  refine (IsCompact.image ?_ W.continuous_point).isClosed
  have e : coordSet loop arc = ⋃ k, (curves loop arc k).coord '' Icc 0 1 := by
    ext q
    rw [mem_coordSet_iff_curves h, mem_iUnion]
    refine exists_congr fun k => ⟨fun ⟨w, hw, e⟩ => ⟨w, ?_, e⟩, fun ⟨w, hw, e⟩ => ?_⟩
    · cases k
      exacts [Ico_subset_Icc_self hw, hw]
    · refine ⟨reduceTime k w, reduceTime_mem ?_, (Configuration.coord_reduceTime h k w).trans e⟩
      cases k
      exacts [mem_univ _, hw]
  rw [e]
  exact isCompact_iUnion fun k =>
    isCompact_Icc.image (Configuration.contDiff_coord h k).continuous

/-- Near a point of a configuration only nearby times of its curve occur. -/
lemma Slot.eventually_near (h : IsStripTangle loop arc) {k : Fin n ⊕ Fin m} {w : ℝ}
    (hw : w ∈ curveTimes k) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ z in 𝓝 (W.point ((curves loop arc k).coord w)), z ∈ W.point '' coordSet loop arc →
      ∃ w' ∈ curveTimes k, |w' - w| < ε ∧ z = W.point ((curves loop arc k).coord w') := by
  set δ := min ε (1 / 2) with hδ
  have hδ0 : 0 < δ := lt_min hε (by norm_num)
  let far : Fin n ⊕ Fin m → Set ℝ := fun j =>
    if j = k then Sum.elim (fun _ => Icc (w + δ) (w + 1 - δ))
      (fun _ => Icc 0 1 \ Metric.ball w δ) j else Icc 0 1
  have hfar : ∀ j, IsCompact (far j) ∧ far j ⊆ curveTimes j := fun j => by
    simp only [far]
    split_ifs with e <;> cases j
    · exact ⟨isCompact_Icc, subset_univ _⟩
    · exact ⟨isCompact_Icc.diff Metric.isOpen_ball, sdiff_subset⟩
    · exact ⟨isCompact_Icc, subset_univ _⟩
    · exact ⟨isCompact_Icc, subset_rfl⟩
  have hcl : IsClosed (⋃ j, (fun s => W.point ((curves loop arc j).coord s)) '' far j) :=
    (isCompact_iUnion fun j => (hfar j).1.image
      (W.continuous_point.comp (Configuration.contDiff_coord h j).continuous)).isClosed
  have hy : W.point ((curves loop arc k).coord w) ∉
      ⋃ j, (fun s => W.point ((curves loop arc j).coord s)) '' far j := by
    simp only [mem_iUnion, mem_image, not_exists, not_and]
    intro j s hs e
    have e' := W.point_injOn (Configuration.x_mem h ((hfar j).2 hs)).1
      (Configuration.x_mem h hw).1 e
    obtain ⟨rfl, hr⟩ := Configuration.eq_of_coord_eq h ((hfar j).2 hs) hw e'
    simp only [far, if_true] at hs
    rcases j with i | i
    · obtain ⟨z, hz⟩ := Int.fract_eq_fract.1 hr
      obtain ⟨h1, h2⟩ : w + δ ≤ s ∧ s ≤ w + 1 - δ := hs
      have hz0 : (0 : ℝ) < z := by linarith
      have hz1 : (z : ℝ) < 1 := by linarith
      norm_cast at hz0 hz1
      omega
    · exact hs.2 (by rw [show s = w from hr]; exact Metric.mem_ball_self hδ0)
  filter_upwards [hcl.isOpen_compl.mem_nhds hy] with z hz
  rintro ⟨q, hq, rfl⟩
  obtain ⟨j, s, hs, rfl⟩ := (mem_coordSet_iff_curves h).1 hq
  simp only [mem_compl_iff, mem_iUnion, mem_image, not_exists, not_and] at hz
  by_cases hjk : j = k
  swap
  · refine absurd rfl (hz j s ?_)
    simp only [far, if_neg hjk]
    cases j
    exacts [Ico_subset_Icc_self hs, hs]
  subst hjk
  have hz' := hz j
  simp only [far, if_true] at hz'
  rcases j with i | i
  · set v := w + Int.fract (s - w) with hv
    have hvs : (loop i).coord v = (loop i).coord s := by
      have := Function.Periodic.sub_int_mul_eq (f := (loop i).coord) (c := 1) (x := s)
        (h.loops i).periodic ⌊s - w⌋
      rw [mul_one] at this
      rw [hv, Int.fract, ← add_sub_assoc, add_sub_cancel]
      exact this
    have hlt : v < w + δ ∨ w + 1 - δ < v := by
      by_contra hn
      push Not at hn
      exact hz' v ⟨hn.1, hn.2⟩ (congrArg W.point hvs)
    have h0 := Int.fract_nonneg (s - w)
    have h1 := Int.fract_lt_one (s - w)
    rcases hlt with hlt | hlt
    · exact ⟨v, mem_univ _, lt_of_lt_of_le (abs_lt.2 ⟨by linarith, by linarith⟩)
        (min_le_left _ _), (congrArg W.point hvs).symm⟩
    · refine ⟨v - 1, mem_univ _, lt_of_lt_of_le (abs_lt.2 ⟨by linarith, by linarith⟩)
        (min_le_left _ _), ?_⟩
      have hp := (h.loops i).periodic (v - 1)
      rw [sub_add_cancel] at hp
      exact (congrArg W.point (hp.symm.trans hvs)).symm
  · refine ⟨s, hs, lt_of_lt_of_le ?_ (min_le_left ε (1 / 2)), rfl⟩
    by_contra hn
    exact hz' s ⟨hs, fun hb => hn (by rwa [Metric.mem_ball, Real.dist_eq] at hb)⟩ rfl

end Canon.Skein.Splitting

end
