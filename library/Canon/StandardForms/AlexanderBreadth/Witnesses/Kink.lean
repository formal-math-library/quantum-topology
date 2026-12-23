/-
Seifert's discs and band of the figure-eight diagram of the unknot.
-/
import Canon.Diagram.SeifertResolution
import Canon.Knot.StateSurface.Witnesses.Kink
import Canon.Lemmas.Diagram.CircleCard
import Canon.Lemmas.StandardForms.AlexanderBreadth.KinkWindow

/-!
# Seifert's algorithm on the figure-eight curve

The vertical sides of the window about the crossing cut the diagram into two lobes.  A dome stands
over each lobe, and a band with one half twist hangs below the window between the two strands.

## Main results

* `StandardForms.AlexanderBreadth.SeifertKink.surface`: the two domes and the band.
* The properties of window, domes and band that Seifert's algorithm asks for, one by one.
-/

open scoped Manifold ContDiff
open Set Diagram Diagram.StateKink
open Diagram.PlaneDiagram (lift square)

noncomputable section

namespace StandardForms.AlexanderBreadth.SeifertKink

/-- The band, joining the over strand at `p.1 = 1` to the under strand at `p.1 = -1`. -/
def band (p : ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  lift (window (p.2, p.1 * p.2)) (-(expNegInvGlue (Real.cos (p.2 / 4) - C) * ((3 - p.1) / 2)))

/-- On the window the cosine is at least that of its corners. -/
theorem cos_quarter_ge {y : ℝ} (h : y ∈ Icc (-1 : ℝ) 1) : C ≤ Real.cos (y / 4) := by
  rw [← Real.cos_abs (y / 4)]
  exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_gt_three])
    (abs_le.2 ⟨by linarith [h.1], by linarith [h.2]⟩)

/-- One free edge of the band is the over strand. -/
theorem band_over {y : ℝ} (h : y ∈ Icc (-1 : ℝ) 1) : band (1, y) = curve (y / 4) := by
  rw [curve_apply, (depth_of_le (cos_quarter_ge h)).1]
  ext i
  fin_cases i <;> simp [band, lift, window, C]
  ring

/-- The other free edge of the band is the under strand. -/
theorem band_under {y : ℝ} (h : y ∈ Icc (-1 : ℝ) 1) :
    band (-1, y) = curve (Real.pi - y / 4) := by
  rw [curve_apply, Real.sin_pi_sub, Real.cos_pi_sub, (depth_of_le (cos_quarter_ge h)).2]
  ext i
  fin_cases i <;> simp [band, lift, window, C, neg_div] <;> ring

/-- The window is injective on the square. -/
theorem window_injOn : InjOn window square := by
  have hpi := Real.pi_gt_three
  rintro p ⟨⟨a1, a2⟩, b1, b2⟩ q ⟨⟨c1, c2⟩, d1, d2⟩ h
  have e1 := Real.injOn_sin (show p.1 / 4 ∈ Icc _ _ from ⟨by linarith, by linarith⟩)
    (show q.1 / 4 ∈ Icc _ _ from ⟨by linarith, by linarith⟩)
    (congrFun (congrArg WithLp.ofLp h) 0)
  have e2 := sin_mul_cos_injOn (a := p.2 / 4) (b := q.2 / 4)
    (abs_le.2 ⟨by linarith, by linarith⟩) (abs_le.2 ⟨by linarith, by linarith⟩)
    (congrFun (congrArg WithLp.ofLp h) 1)
  exact Prod.ext (by linarith) (by linarith)

/-- A point of the diagram in the window lies on a diagonal, and the point of the knot over it on
a free edge of the band. -/
theorem mem_of_eq_window {t : ℝ} {p : ℝ × ℝ} (hp : p ∈ square)
    (h : Example.kinkPlane 0 t = window p) :
    (|p.1| = |p.2| ∧ |Real.sin t| ≤ c) ∧ curve t ∈ band '' ({-1, 1} ×ˢ Icc (-1) 1) := by
  obtain ⟨⟨a1, a2⟩, b1, b2⟩ := hp
  have h0 : Real.sin t = Real.sin (p.1 / 4) := congrFun (congrArg WithLp.ofLp h) 0
  have h1 : Real.sin t * Real.cos t = Real.sin (p.2 / 4) * Real.cos (p.2 / 4) :=
    congrFun (congrArg WithLp.ofLp h) 1
  have hs : |Real.sin t| ≤ c := h0 ▸ abs_sin_le (abs_le.2 ⟨by linarith, by linarith⟩)
  have hb : |p.2 / 4| ≤ 1 / 2 := abs_le.2 ⟨by linarith, by linarith⟩
  have hcge := cos_quarter_ge ⟨a1, a2⟩
  rw [h0] at h1
  rcases cos_eq_or h0 with hc | hc <;> rw [hc] at h1
  · have e := sin_mul_cos_injOn (abs_le.2 ⟨by linarith, by linarith⟩) hb h1
    refine ⟨⟨by rw [show p.2 = p.1 by linarith], hs⟩, (1, p.1), ⟨by simp, a1, a2⟩, ?_⟩
    rw [band_over ⟨a1, a2⟩, curve_apply, curve_apply, hc, h0]
  · have e := sin_mul_cos_injOn (a := -(p.1 / 4)) (abs_le.2 ⟨by linarith, by linarith⟩) hb
      (by rw [Real.sin_neg, Real.cos_neg]; linarith)
    refine ⟨⟨by rw [show p.2 = -p.1 by linarith, abs_neg], hs⟩, (-1, p.1), ⟨by simp, a1, a2⟩, ?_⟩
    rw [band_under ⟨a1, a2⟩, curve_apply, curve_apply, hc, h0, Real.sin_pi_sub, Real.cos_pi_sub]

/-- The window is continuous. -/
theorem continuous_window : Continuous window :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by fin_cases i <;> simp <;> fun_prop)

/-- The window is centred at the crossing. -/
theorem window_zero : window (0, 0) = 0 := by
  ext i
  fin_cases i <;> simp [window]

/-- The diagram meets the window in its two diagonals. -/
theorem range_inter_window :
    (⋃ i, range (Example.kinkPlane i)) ∩ window '' square =
      window '' {p ∈ square | |p.1| = |p.2|} := by
  ext q
  constructor
  · rintro ⟨hq, p, hp, rfl⟩
    obtain ⟨i, t, ht⟩ := mem_iUnion.1 hq
    rw [Subsingleton.elim i 0] at ht
    exact ⟨p, ⟨hp, (mem_of_eq_window hp ht).1.1⟩, rfl⟩
  · rintro ⟨p, ⟨hp, he⟩, rfl⟩
    refine ⟨mem_iUnion.2 ⟨0, ?_⟩, p, hp, rfl⟩
    rcases abs_eq_abs.1 he with h | h
    · exact ⟨p.2 / 4, by ext i; fin_cases i <;>
        simp [Example.kinkPlane_apply, kinkCurve, window, h]⟩
    · exact ⟨p.2 / 4 + Real.pi, by ext i; fin_cases i <;>
        simp [Example.kinkPlane_apply, kinkCurve, window, h, neg_div]⟩

/-- The two branches run up through the diagonals. -/
theorem kinkPlane_diagonals (y : ℝ) :
    Example.kinkPlane 0 (y / 4) = window (y, y) ∧
      Example.kinkPlane 0 (y / 4 + Real.pi) = window (-y, y) := by
  constructor <;>
  · ext i
    fin_cases i <;> simp [Example.kinkPlane_apply, kinkCurve, window, neg_div]

/-- A dome over a lobe. -/
def dome (j : Fin 2) (z : Metric.closedBall (0 : ℂ) 1) : EuclideanSpace ℝ (Fin 3) :=
  lift (vertProj (disc j z)) (1 - ‖(z : ℂ)‖ ^ 2)

/-- A dome is embedded. -/
theorem isEmbedding_dome (j : Fin 2) : Topology.IsEmbedding (dome j) := by
  have : CompactSpace (Metric.closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
  have hd : Continuous fun z => !₂[disc j z 0, disc j z 1, 1 - ‖(z : ℂ)‖ ^ 2] := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    have hc : ∀ i, Continuous fun z => disc j z i := fun i =>
      (continuous_apply i).comp ((PiLp.continuous_ofLp 2 _).comp (continuous_disc j))
    fin_cases i
    · exact hc 0
    · exact hc 1
    · exact continuous_const.sub ((continuous_subtype_val.norm).pow 2)
  refine (Continuous.isClosedEmbedding (hd.congr fun z => ?_) fun z w h => ?_).isEmbedding
  · ext i
    fin_cases i <;> simp [dome, lift, vertProj]
  · exact planar_injective j (congrFun (congrArg WithLp.ofLp h) 0)
      (congrFun (congrArg WithLp.ofLp h) 1)

/-- On the rim a dome agrees with the flat lobe. -/
theorem dome_boundary {j : Fin 2} {z : Metric.closedBall (0 : ℂ) 1} (h : ‖(z : ℂ)‖ = 1) :
    dome j z = disc j z := by
  ext i
  fin_cases i <;> simp [dome, lift, vertProj, disc, h]

/-- The corners of the smoothing in the box are the sides of the window. -/
theorem chart_cornerSegments_eq :
    chart '' PlaneDiagram.cornerSegments = (fun y => window (1, y)) '' Icc (-1) 1 ∪ (fun y => window (-1, y)) '' Icc (-1) 1 := by
  have key : ∀ s u : ℝ, chart ((1 - u) * s, -(u * s)) = window (s, (1 - 2 * u) * s) := fun s u => by
    ext i
    fin_cases i <;> simp [chart, window] <;> ring_nf
  ext q
  constructor
  · rintro ⟨_, ⟨s, u, rfl | rfl, ⟨h0, h1⟩, rfl⟩, rfl⟩
    · exact Or.inl ⟨(1 - 2 * u) * 1, ⟨by linarith, by linarith⟩, (key 1 u).symm⟩
    · exact Or.inr ⟨(1 - 2 * u) * (-1), ⟨by linarith, by linarith⟩, (key (-1) u).symm⟩
  · rintro (⟨y, ⟨h0, h1⟩, rfl⟩ | ⟨y, ⟨h0, h1⟩, rfl⟩)
    · refine ⟨_, ⟨1, (1 - y) / 2, Or.inl rfl, ⟨by linarith, by linarith⟩, rfl⟩, ?_⟩
      rw [key]; ring_nf
    · refine ⟨_, ⟨-1, (1 + y) / 2, Or.inr rfl, ⟨by linarith, by linarith⟩, rfl⟩, ?_⟩
      rw [key]; ring_nf

/-- The window and the box of the state surface cut the same piece out of the diagram. -/
theorem diff_window_eq :
    range (Example.kinkPlane 0) \ window '' square =
      range (Example.kinkPlane 0) \ chart '' square := by
  ext q
  refine and_congr_right ?_
  rintro ⟨t, rfl⟩
  have hw : Example.kinkPlane 0 t ∈ window '' square ↔ |Real.sin t| ≤ c := by
    refine ⟨fun ⟨p, hp, e⟩ => (mem_of_eq_window hp e.symm).1.2, fun h => ?_⟩
    have hpi := Real.pi_gt_three
    have hc1 : Real.arcsin c = 1 / 4 := Real.arcsin_sin (by linarith) (by linarith)
    obtain ⟨h1, h2⟩ := abs_le.1 h
    have ha2 : Real.arcsin (Real.sin t) ≤ 1 / 4 := hc1 ▸ Real.monotone_arcsin h2
    have ha1 : -(1 / 4) ≤ Real.arcsin (Real.sin t) := by
      rw [← hc1, ← Real.arcsin_neg]; exact Real.monotone_arcsin h1
    have hsin := Real.sin_arcsin (Real.neg_one_le_sin t) (Real.sin_le_one t)
    rcases cos_eq_or hsin.symm with hc | hc
    · refine ⟨(4 * Real.arcsin (Real.sin t), 4 * Real.arcsin (Real.sin t)),
        ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩, ?_⟩
      ext i
      fin_cases i <;> simp [window, Example.kinkPlane_apply, kinkCurve, hsin, hc]
    · refine ⟨(4 * Real.arcsin (Real.sin t), -(4 * Real.arcsin (Real.sin t))),
        ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩, ?_⟩
      ext i
      fin_cases i <;> simp [window, Example.kinkPlane_apply, kinkCurve, hsin, hc, neg_div]
  rw [hw, ← StateKink.vertProj_curve]
  refine not_congr ⟨mem_chart_of_abs_sin_le, fun ⟨p, hp, e⟩ => ?_⟩
  rcases curve_over_chart hp e.symm with ⟨_, _, _, a⟩ | ⟨_, _, _, a⟩ <;> exact a

/-- The code has two Seifert circles. -/
theorem card_seifertCircles :
    Fintype.card ((Example.kinkCode true).Circle
      ((Example.kinkCode true).seifertResolution (Example.kinkCodeOrientation true))) = 2 := by
  rw [PD.card_circle]
  decide

/-- The two domes. -/
def domes : Set (EuclideanSpace ℝ (Fin 3)) := ⋃ j, range (dome j)

/-- The two domes and the band. -/
def surface : Set (EuclideanSpace ℝ (Fin 3)) := domes ∪ band '' square

/-- Off the window the knot lies in the plane. -/
theorem height_eq_zero_of_notMem {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ link.carrier)
    (hout : vertProj p ∉ window '' square) : p 2 = 0 := by
  rw [carrier_link] at hp
  obtain ⟨t, rfl⟩ := hp
  have hout' : Example.kinkPlane 0 t ∉ window '' square := vertProj_curve t ▸ hout
  have h2 : Example.kinkPlane 0 t ∈ range (Example.kinkPlane 0) \ window '' square :=
    ⟨⟨t, rfl⟩, hout'⟩
  rw [diff_window_eq] at h2
  have hs : c < |Real.sin t| := by
    by_contra hle
    exact h2.2 (StateKink.vertProj_curve t ▸ mem_chart_of_abs_sin_le (not_lt.1 hle))
  rw [curve_apply]
  refine depth_eq_zero (abs_le_of_sq_le_sq ?_ C_pos.le)
  nlinarith [Real.sin_sq_add_cos_sq t, show c ^ 2 + Real.cos (1 / 4) ^ 2 = 1 from c_sq_add_C_sq, sq_abs (Real.sin t), c_pos]

/-- The domes are disjoint. -/
theorem pairwise_disjoint_dome :
    Pairwise fun j k => Disjoint (range (dome j)) (range (dome k)) := by
  intro j j' hjj'
  refine Set.disjoint_left.2 ?_
  rintro _ ⟨z, rfl⟩ ⟨w, h⟩
  have h0 : StateKink.sign j' * dist' w = StateKink.sign j * dist' z :=
    congrFun (congrArg WithLp.ofLp h) 0
  have := c_pos.trans_le (c_le_dist' z)
  have := c_pos.trans_le (c_le_dist' w)
  fin_cases j <;> fin_cases j' <;> simp_all [StateKink.sign] <;> linarith

/-- A dome meets the plane in its rim only and lies above it. -/
theorem dome_height (j : Fin 2) (z : Metric.closedBall (0 : ℂ) 1) :
    0 ≤ dome j z 2 ∧ (dome j z 2 = 0 ↔ ‖(z : ℂ)‖ = 1) := by
  have h1 := mem_closedBall_zero_iff.1 z.2
  change 0 ≤ 1 - ‖(z : ℂ)‖ ^ 2 ∧ (1 - ‖(z : ℂ)‖ ^ 2 = 0 ↔ _)
  refine ⟨by nlinarith [norm_nonneg (z : ℂ)], fun h => ?_, fun h => by rw [h]; norm_num⟩
  nlinarith [norm_nonneg (z : ℂ)]

/-- The rims of the domes are the diagram outside the window and the sides of the window. -/
theorem dome_boundary_eq :
    (⋃ j, dome j '' {z | ‖(z : ℂ)‖ = 1}) =
      (fun q => lift q 0) '' (((⋃ i, range (Example.kinkPlane i)) \ window '' square) ∪
        ((fun y => window (1, y)) '' Icc (-1) 1 ∪ (fun y => window (-1, y)) '' Icc (-1) 1)) := by
  rw [show (⋃ j, dome j '' {z | ‖(z : ℂ)‖ = 1}) = ⋃ j, disc j '' {z | ‖(z : ℂ)‖ = 1} from
    iUnion_congr fun j => image_congr fun z hz => dome_boundary hz, disc_boundary_eq,
    ← chart_cornerSegments_eq, ← diff_window_eq,
    ← (iUnion_const (ι := Fin 1) (range (Example.kinkPlane 0)))]
  simp only [Subsingleton.elim _ (0 : Fin 1)]

/-- The band is continuous. -/
theorem continuous_band : Continuous band := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  have hg : Continuous expNegInvGlue := expNegInvGlue.contDiff.continuous (n := ∞)
  fin_cases i <;> simp [window] <;> fun_prop

/-- The band is embedded. -/
theorem band_injOn : InjOn band square := by
  rintro p ⟨hp1, hp2⟩ q ⟨hq1, hq2⟩ h
  have hw : window (p.2, p.1 * p.2) = window (q.2, q.1 * q.2) := by
    ext i
    fin_cases i
    · exact congrFun (congrArg WithLp.ofLp h) 0
    · exact congrFun (congrArg WithLp.ofLp h) 1
  have hm : ∀ r ∈ square, (r.2, r.1 * r.2) ∈ square := fun r hr =>
    ⟨hr.2, abs_le.1 (by
      rw [abs_mul]
      exact mul_le_one₀ (abs_le.2 hr.1) (abs_nonneg _) (abs_le.2 hr.2))⟩
  obtain ⟨h2, h12⟩ := Prod.ext_iff.1 (window_injOn (hm p ⟨hp1, hp2⟩) (hm q ⟨hq1, hq2⟩) hw)
  simp only at h2 h12
  refine Prod.ext ?_ h2
  by_cases h0 : p.2 = 0
  · have h3 := congrFun (congrArg WithLp.ofLp h) 2
    simp [band, lift, ← h2, h0] at h3
    rcases h3 with h3 | h3
    · linarith
    · have hC : C < 1 := by nlinarith [c_pos, C_pos, c_sq_add_C_sq]
      linarith
  · rw [← h2] at h12
    exact mul_right_cancel₀ h0 h12

/-- The band hangs below the window and meets the plane in two opposite sides only. -/
theorem band_mem {p : ℝ × ℝ} (hp : p ∈ square) :
    vertProj (band p) ∈ window '' square ∧ band p 2 ≤ 0 ∧ (band p 2 = 0 → |p.2| = 1) := by
  obtain ⟨hp1, hp2⟩ := hp
  have hpos := expNegInvGlue.nonneg (Real.cos (p.2 / 4) - C)
  have hf : 0 < (3 - p.1) / 2 := by linarith [hp1.2]
  refine ⟨⟨(p.2, p.1 * p.2), ⟨hp2, abs_le.1 (by
    rw [abs_mul]
    exact mul_le_one₀ (abs_le.2 hp1) (abs_nonneg _) (abs_le.2 hp2))⟩, ?_⟩, ?_, fun h => ?_⟩
  · ext i
    fin_cases i <;> simp [band, vertProj, lift]
  · simp [band, lift]
    positivity
  · by_contra hne1
    have hlt : |p.2| < 1 := lt_of_le_of_ne (abs_le.2 hp2) hne1
    have hgt := expNegInvGlue.pos_of_pos
      (sub_pos.2 (cos_quarter_gt (abs_lt.1 hlt)))
    simp [band, lift, hgt.ne', hf.ne'] at h

/-- One end of the band is the right side of the window. -/
theorem band_side_one :
    band '' (Icc (-1) 1 ×ˢ {1}) = (fun y => lift (window (1, y)) 0) '' Icc (-1) 1 := by
  ext q
  constructor
  · rintro ⟨⟨a, _⟩, ⟨ha, rfl⟩, rfl⟩
    refine ⟨a, ha, ?_⟩
    ext i
    fin_cases i <;> simp [band, lift, window, C, expNegInvGlue.zero]
  · rintro ⟨a, ha, rfl⟩
    refine ⟨(a, 1), ⟨ha, rfl⟩, ?_⟩
    ext i
    fin_cases i <;> simp [band, lift, window, C, expNegInvGlue.zero]

/-- The other end of the band is the left side of the window. -/
theorem band_side_neg_one :
    band '' (Icc (-1) 1 ×ˢ {-1}) = (fun y => lift (window (-1, y)) 0) '' Icc (-1) 1 := by
  ext q
  constructor
  · rintro ⟨⟨a, _⟩, ⟨⟨h0, h1⟩, rfl⟩, rfl⟩
    refine ⟨-a, ⟨by linarith, by linarith⟩, ?_⟩
    ext i
    fin_cases i <;> simp [band, lift, window, C, expNegInvGlue.zero, neg_div]
  · rintro ⟨a, ⟨h0, h1⟩, rfl⟩
    refine ⟨(-a, -1), ⟨⟨by linarith, by linarith⟩, rfl⟩, ?_⟩
    ext i
    fin_cases i <;> simp [band, lift, window, C, expNegInvGlue.zero, neg_div]

/-- The free edges of the band are the two strands over the window. -/
theorem band_free_edges :
    band '' ({-1, 1} ×ˢ Icc (-1) 1) = link.carrier ∩ vertProj ⁻¹' (window '' square) := by
  rw [carrier_link]
  ext q
  constructor
  · rintro ⟨⟨a, y⟩, ⟨ha, hy⟩, rfl⟩
    obtain ⟨t, ht⟩ : band (a, y) ∈ range curve := by
      rcases ha with rfl | rfl
      exacts [⟨_, (band_under hy).symm⟩, ⟨_, (band_over hy).symm⟩]
    refine ⟨⟨t, ht⟩, (y, a * y), ⟨hy, ?_⟩, ?_⟩
    · rcases ha with rfl | rfl <;> exact ⟨by linarith [hy.1, hy.2], by linarith [hy.1, hy.2]⟩
    · ext i
      fin_cases i <;> simp [band, vertProj, lift]
  · rintro ⟨⟨t, rfl⟩, p, hp, h⟩
    exact (mem_of_eq_window hp (h.trans (vertProj_curve t)).symm).2

/-- The crossing is the origin. -/
theorem eq_zero_of_mem_crossings (x : Example.kinkPlane.crossings) :
    (x : EuclideanSpace ℝ (Fin 2)) = 0 := by
  simpa [Example.kinkPlane_crossings] using x.2

end StandardForms.AlexanderBreadth.SeifertKink
