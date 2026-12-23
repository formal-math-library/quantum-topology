import Canon.Other.Proofs.Lemmas.Skein.Bigon.Crossing
import Mathlib.Topology.Order.IntermediateValue

/-!
# Small arcs and turnbacks at the left edge

A round cap at the left edge is a cap extension; the cap that starts as two strands, and two
chords, each form boundary triples with the configurations in which the strands turn back.
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Canon.Skein.Bigon

variable {bl bt : ℝ}

/-! ### Positions with the same width -/

lemma abs_turnWidth_of_half_le {s : ℝ} (h : 1 / 2 ≤ |s|) : |turnWidth (2 * s)| = 1 / 4 := by
  rcases abs_cases s with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e] at h
  · rw [turnWidth_of_ge (by linarith)]; norm_num
  · rw [turnWidth_of_le (by linarith)]; norm_num

/-- An even continuous function takes a value at a place of the same width as a given one. -/
lemma exists_same_width {g : ℝ → ℝ} (hc : Continuous g) (he : ∀ x, g (-x) = g x) {b v s : ℝ}
    (hb : 1 / 2 ≤ b) (hv : v ∈ Icc (g (1 / 2)) (g b)) (hs : 1 / 2 ≤ |s|) :
    ∃ σ, |σ| ≤ b ∧ g σ = v ∧ turnWidth (2 * σ) = turnWidth (2 * s) := by
  obtain ⟨σ, ⟨h1, h2⟩, rfl⟩ := intermediate_value_Icc hb hc.continuousOn hv
  rcases abs_cases s with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e] at hs
  · refine ⟨σ, by rwa [abs_of_pos (by linarith)], rfl, ?_⟩
    rw [turnWidth_of_ge (by linarith), turnWidth_of_ge (by linarith)]
  · refine ⟨-σ, by rwa [abs_neg, abs_of_pos (by linarith)], he σ, ?_⟩
    rw [turnWidth_of_le (by linarith), turnWidth_of_le (by linarith)]

lemma turnArc_lt_one {s : ℝ} (h : |s| < 1) : turnArc s < 1 := by
  have : 0 < √(1 - s ^ 2) := Real.sqrt_pos.2 (by nlinarith [sq_abs s, abs_nonneg s])
  rw [turnArc]; linarith

lemma turnArc_sin (θ : ℝ) : turnArc (Real.sin θ) = 1 - |Real.cos θ| / 2 := by
  rw [turnArc, ← Real.cos_sq', Real.sqrt_sq_eq_abs]

lemma turnX_half_le {s : ℝ} (h : 1 / 2 ≤ |s|) : turnX (1 / 2) ≤ turnX s := by
  have := strictMonoOn_turnX.monotoneOn (show (1 / 2 : ℝ) ∈ Ici 0 by norm_num)
    (mem_Ici.2 (abs_nonneg s)) h
  rcases abs_cases s with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e] at this
  exacts [this, by rwa [turnX_neg] at this]

/-- A point of the turnback short of `x = 1` is a point of the model. -/
lemma exists_angle_of_turnX {s : ℝ} (h : turnX s ≤ 1) :
    ∃ θ, 0 ≤ Real.cos θ ∧ turnX s = 1 - Real.cos θ / 2 ∧
      turnWidth (2 * Real.sin θ) = turnWidth (2 * s) := by
  obtain ⟨σ, hσ, hv, hw⟩ : ∃ σ, |σ| ≤ 1 ∧ turnArc σ = turnX s ∧
      turnWidth (2 * σ) = turnWidth (2 * s) := by
    rcases le_or_gt |s| (1 / 2) with h' | h'
    · exact ⟨s, h'.trans (by norm_num), (turnX_of_le h').symm, rfl⟩
    · refine exists_same_width (g := turnArc) ?_ (fun x => by simp [turnArc]) (by norm_num) ?_ h'.le
      · exact continuous_const.sub ((continuous_const.sub (continuous_pow 2)).sqrt.div_const 2)
      · refine ⟨?_, h.trans (by norm_num [turnArc])⟩
        rw [← turnX_of_le (by norm_num : |(1 / 2 : ℝ)| ≤ 1 / 2)]
        exact turnX_half_le h'.le
  refine ⟨Real.arcsin σ, Real.cos_arcsin_nonneg σ, ?_, ?_⟩
  · rw [Real.cos_arcsin, ← hv, turnArc]
  · rw [Real.sin_arcsin (abs_le.1 hσ).1 (abs_le.1 hσ).2, hw]

/-- A point of the model short of `x = 1` is a point of the turnback. -/
lemma exists_turnX_of_angle (θ : ℝ) :
    ∃ s, |s| ≤ 1 ∧ turnX s = 1 - |Real.cos θ| / 2 ∧
      turnWidth (2 * s) = turnWidth (2 * Real.sin θ) := by
  rw [← turnArc_sin]
  rcases le_or_gt |Real.sin θ| (1 / 2) with h | h
  · exact ⟨_, h.trans (by norm_num), turnX_of_le h, rfl⟩
  · refine exists_same_width contDiff_turnX.continuous turnX_neg (by norm_num) ⟨?_, ?_⟩ h.le
    · rw [turnX_of_le (by norm_num), turnArc, turnArc]
      have : √(1 - Real.sin θ ^ 2) ≤ √(1 - (1 / 2) ^ 2) :=
        Real.sqrt_le_sqrt (by nlinarith [sq_abs (Real.sin θ)])
      linarith
    · rw [turnX_one]; linarith [turnArc_le_one (Real.sin θ)]

/-! ### The column at the edge -/

/-- The coordinates over the window at the left edge. -/
def edgePoint (b : ℝ) : EuclideanSpace ℝ (Fin 3) → ℝ × ℝ × ℝ := windowPoint 0 256 0 0 b

section Column

variable {b : ℝ} {p : EuclideanSpace ℝ (Fin 3)}

lemma edgePoint_eq (hp : p ∈ halfBox) :
    edgePoint b p = (p 0 / 256, b * p 1, 1 / 2 + 1 / 4 * p 2) := by
  rw [edgePoint, windowPoint_apply, zero_mul, zero_mul, zero_add, add_zero, zero_add,
    wideRamp_of_abs_le ((hp.2 0).le.trans (by norm_num))]

lemma inWindow_edgePoint (hp : p ∈ halfBox) : InWindow (edgePoint b p) := by
  rw [edgePoint_eq hp]
  obtain ⟨h1, h2⟩ := abs_lt.1 (hp.2 2)
  exact ⟨⟨by linarith [hp.1], by linarith [(abs_lt.1 (hp.2 0)).2]⟩, by linarith, by linarith⟩

lemma mem_image_edgePoint {x y z : ℝ} (hx : 0 ≤ x) (hx' : x < 1 / 256) (hy : |y| ≤ 1 / 2)
    (hz : |z - 1 / 2| < 1 / 4) : ((x, y, z) : ℝ × ℝ × ℝ) ∈ edgePoint 1 '' halfBox := by
  have hp : (!₂[256 * x, y, 4 * (z - 1 / 2)] : EuclideanSpace ℝ (Fin 3)) ∈ halfBox := by
    refine ⟨by simpa using by linarith, fun i => ?_⟩
    fin_cases i
    · simpa [abs_of_nonneg hx] using by linarith
    · simpa using hy.trans_lt (by norm_num)
    · simpa [abs_mul] using by linarith
  refine ⟨_, hp, ?_⟩
  rw [edgePoint_eq hp]
  simp

lemma mem_image_edgePoint_of_width {x y z : ℝ} (hx : 0 ≤ x) (hx' : x < 1 / 256)
    (hy : |y| ≤ 1 / 4) (hz : z = 1 / 2 - y / 4) :
    ((x, y, z) : ℝ × ℝ × ℝ) ∈ edgePoint 1 '' halfBox := by
  refine mem_image_edgePoint hx hx' (hy.trans (by norm_num)) ?_
  rw [hz, show 1 / 2 - y / 4 - 1 / 2 = -(y / 4) by ring, abs_neg, abs_div]
  norm_num; linarith

end Column

lemma edgePoint_capEnds :
    edgePoint (1 / 2) capHighEnd = (0, -(1 / 4), 9 / 16) ∧
      edgePoint (1 / 2) capLowEnd = (0, 1 / 4, 7 / 16) := by
  constructor
  · rw [edgePoint_eq ⟨le_rfl, fun i => by fin_cases i <;> norm_num [capHighEnd]⟩,
      show capHighEnd 2 = 1 / 4 from rfl]
    norm_num [capHighEnd]
  · rw [edgePoint_eq ⟨le_rfl, fun i => by fin_cases i <;> norm_num [capLowEnd]⟩,
      show capLowEnd 2 = -1 / 4 from rfl]
    norm_num [capLowEnd]

lemma strandEnds_mem : strandHighEnd ∈ halfBox ∧ strandLowEnd ∈ halfBox := by
  constructor <;> refine ⟨le_rfl, fun i => ?_⟩ <;>
    fin_cases i <;> norm_num [strandHighEnd, strandLowEnd]

lemma edgePoint_strandEnds :
    edgePoint 1 strandHighEnd = (0, -(1 / 4), 9 / 16) ∧
      edgePoint 1 strandLowEnd = (0, 1 / 4, 7 / 16) := by
  constructor
  · rw [edgePoint_eq strandEnds_mem.1, show strandHighEnd 2 = 1 / 4 from rfl]
    norm_num [strandHighEnd]
  · rw [edgePoint_eq strandEnds_mem.2, show strandLowEnd 2 = -1 / 4 from rfl]
    norm_num [strandLowEnd]

lemma lt_of_mem_turnedArc {q : ℝ × ℝ × ℝ}
    (hq : q ∈ coordSet (fun i : Fin 0 => i.elim0) (turnedArc bl bt)) : 1 / 4 ≤ q.1 := by
  obtain ⟨i, t, -, rfl⟩ := mem_coordSet_arcs.1 hq
  exact turned_ge _

/-- The ends of the two strands on the right edge. -/
def rightEnds (bl bt : ℝ) (μ μ' : ℤˣ) : Set ((ℝ × ℝ × ℝ) × ℤˣ) :=
  {((1, -(1 / 4), bl), μ), ((1, 1 / 4, bt), μ')}

lemma IsTurn.coord_ends {ξ η ζ : ℝ → ℝ} (h : IsTurn bl bt ξ η ζ) :
    (uCurve ξ η ζ).coord 0 = (1, -(1 / 4), bl) ∧ (uCurve ξ η ζ).coord 1 = (1, 1 / 4, bt) := by
  have h' := h.position 1 (by norm_num)
  constructor <;>
    norm_num [StripCurve.coord, uCurve, h.shape.ends.1, h.shape.ends.2, h'.1, h'.2, h.finish.1,
      h.finish.2]

/-! ### The cap extension -/

/-- The round cap next to a turnback. -/
def roundCapArcs (bl bt : ℝ) : Fin 2 → StripCurve :=
  ![uCurve roundCapX roundCapY fun s => 1 / 2 - roundCapY s / 4, turnedArc bl bt 0]

lemma isPairPart_roundCap (hl : bl ∈ Ioo (0 : ℝ) 1) (ht : bt ∈ Ioo (0 : ℝ) 1) (hne : bl ≠ bt) :
    IsPairPart bl bt (fun i : Fin 0 => i.elim0) (roundCapArcs bl bt) :=
  isPairPart_cap_turn isCap_round (isTurn_smoothing hl ht) hne fun s _ => turned_ge s

lemma coordSet_roundCap :
    coordSet (fun i : Fin 0 => i.elim0) (roundCapArcs bl bt) =
      coordSet (fun i : Fin 0 => i.elim0) (turnedArc bl bt) ∪
        edgePoint (1 / 2) '' (capModel ∩ halfBox) := by
  have hp := Real.pi_pos
  ext q
  rw [mem_coordSet_arcs, mem_union, mem_coordSet_arcs, Fin.exists_fin_two, Fin.exists_fin_one,
    or_comm]
  refine or_congr_right ⟨?_, ?_⟩
  · rintro ⟨t, ht, rfl⟩
    obtain ⟨s0, s1⟩ := two_mul_sub_one_mem ht
    set θ := Real.pi / 2 * (2 * t - 1) with hθ
    have hc : 0 ≤ Real.cos θ :=
      Real.cos_nonneg_of_mem_Icc ⟨by rw [hθ]; nlinarith, by rw [hθ]; nlinarith⟩
    have hb : (!₂[Real.cos θ / 2, Real.sin θ / 2, -(Real.sin θ) / 4] :
        EuclideanSpace ℝ (Fin 3)) ∈ halfBox := by
      refine ⟨by simpa using div_nonneg hc two_pos.le, fun i => ?_⟩
      have := Real.abs_cos_le_one θ
      have := Real.abs_sin_le_one θ
      fin_cases i <;> simp [abs_div] <;> linarith
    refine ⟨_, ⟨⟨?_, ?_⟩, hb⟩, ?_⟩
    · simp; nlinarith [Real.sin_sq_add_cos_sq θ]
    · simp; ring
    · rw [edgePoint_eq hb]
      simp [roundCapArcs, StripCurve.coord, uCurve, roundCapX, roundCapY, ← hθ]
      refine ⟨?_, ?_, ?_⟩ <;> ring
  · rintro ⟨p, ⟨⟨h0, h1⟩, hp'⟩, rfl⟩
    have hr : -1 ≤ 2 * p 1 ∧ 2 * p 1 ≤ 1 := by constructor <;> nlinarith [sq_nonneg (p 0)]
    have hc : Real.cos (Real.arcsin (2 * p 1)) = 2 * p 0 := by
      rw [Real.cos_arcsin, show 1 - (2 * p 1) ^ 2 = (2 * p 0) ^ 2 by linarith,
        Real.sqrt_sq (by linarith [hp'.1])]
    have ha := Real.arcsin_mem_Icc (2 * p 1)
    refine ⟨(Real.arcsin (2 * p 1) / (Real.pi / 2) + 1) / 2, ⟨?_, ?_⟩, ?_⟩
    · have : -1 ≤ Real.arcsin (2 * p 1) / (Real.pi / 2) := by
        rw [le_div_iff₀ (by positivity)]; linarith [ha.1]
      linarith
    · have : Real.arcsin (2 * p 1) / (Real.pi / 2) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith [ha.2]
      linarith
    · have e : Real.pi / 2 * (2 * ((Real.arcsin (2 * p 1) / (Real.pi / 2) + 1) / 2) - 1) =
          Real.arcsin (2 * p 1) := by field_simp; ring
      rw [edgePoint_eq hp']
      simp only [roundCapArcs, Matrix.cons_val_zero, StripCurve.coord, uCurve, roundCapX,
        roundCapY, e, hc, Real.sin_arcsin hr.1 hr.2, Prod.mk.injEq, h1]
      refine ⟨?_, ?_, ?_⟩ <;> ring

namespace Bystanders

variable {k : ℕ} (K : Bystanders k bl bt) (hl : bl ∈ Ioo (0 : ℝ) 1) (ht : bt ∈ Ioo (0 : ℝ) 1)
  (hne : bl ≠ bt) (μ μ' : ℤˣ)

/-- A round cap at the left edge is a small arc added there. -/
theorem isCapExtension (ε ε' : ℤˣ) :
    IsCapExtension bigon.puncturedOrientation ε ε'
      (K.stated ((isTurn_smoothing hl ht).isPairPart hne) (fun _ => μ) fun _ => μ')
      (K.stated (isPairPart_roundCap hl ht hne) ![ε, μ] ![ε', μ']) := by
  refine ⟨edgeChart 256 (1 / 2), 1 / 2, 1 / 4,
    isPositiveHalfPlaneChart_edgeChart (by norm_num) (by norm_num), ?_, ?_, ?_⟩
  all_goals rw [K.support_stated]
  · refine K.isColumn (G := edgePoint (1 / 2)) (fun p hp => column_edgeChart hp)
      (fun p hp => inWindow_edgePoint hp)
      (fun q hq => ((isTurn_smoothing hl ht).isPairPart hne).isStripTangle.x_mem_of_mem_coordSet hq)
      fun p hp hq => ?_
    have := lt_of_mem_turnedArc hq
    rw [edgePoint_eq hp] at this
    linarith [(abs_lt.1 (hp.2 0)).2]
  · rw [edgeChart_origin]
    exact K.isHeightGap fun q hq => ⟨by linarith [lt_of_mem_turnedArc hq],
      (((isTurn_smoothing hl ht).isPairPart hne).isStripTangle.x_mem_of_mem_coordSet hq).2⟩
  · rw [K.statedEnds_stated]
    refine K.agreesInColumn (G := edgePoint (1 / 2)) _ (fun p hp => column_edgeChart hp) ?_
      coordSet_roundCap ?_
    · rintro q (rfl | rfl) <;> refine ⟨le_rfl, fun i => ?_⟩ <;>
        fin_cases i <;> norm_num [capHighEnd, capLowEnd]
    · obtain ⟨e0, e1⟩ := (isTurn_smoothing (bl := bl) (bt := bt) hl ht).coord_ends
      rw [endSet_one, endSet_two, image_pair, edgePoint_capEnds.1, edgePoint_capEnds.2]
      simp only [roundCapArcs, turnedArc, Matrix.cons_val_one, Matrix.cons_val_fin_one, e0, e1]
      ext q
      norm_num [StripCurve.coord, uCurve, roundCapX, roundCapY, Real.sin_neg]

end Bystanders

/-! ### The two strands of a cap and the oval -/

/-- The cap that starts as two strands, next to a turnback. -/
def strandCapArcs (bl bt : ℝ) : Fin 2 → StripCurve :=
  ![uCurve strandCapX strandCapY fun s => 1 / 2 - strandCapY s / 4, turnedArc bl bt 0]

/-- The oval whose part near the edge is the model turnback. -/
def strandOval : Fin 1 → StripCurve :=
  fun _ => ovalCurve (1 / 256) (1 / 512) (fun s => turnWidth (2 * s)) strandOvalHeight

lemma isPairPart_strandCap (hl : bl ∈ Ioo (0 : ℝ) 1) (ht : bt ∈ Ioo (0 : ℝ) 1) (hne : bl ≠ bt) :
    IsPairPart bl bt (fun i : Fin 0 => i.elim0) (strandCapArcs bl bt) :=
  isPairPart_cap_turn isCap_strands (isTurn_smoothing hl ht) hne fun s _ => turned_ge s

lemma isPairPart_strandOval (hl : bl ∈ Ioo (0 : ℝ) 1) (ht : bt ∈ Ioo (0 : ℝ) 1) (hne : bl ≠ bt) :
    IsPairPart bl bt strandOval (turnedArc bl bt) :=
  isOval_strands.isPairPart (isTurn_smoothing hl ht) hne fun s _ => turned_ge s

lemma mem_coordSet_strandOval {q : ℝ × ℝ × ℝ} :
    q ∈ coordSet strandOval (turnedArc bl bt) ↔
      (∃ θ, q.1 = (1 - Real.cos θ / 2) / 256 ∧ q.2.1 = turnWidth (2 * Real.sin θ) ∧
        q.2.2 = 1 / 2 - q.2.1 / 4) ∨
      q ∈ coordSet (fun i : Fin 0 => i.elim0) (turnedArc bl bt) := by
  rw [mem_coordSet_loop, mem_coordSet_arcs, Fin.exists_fin_one]
  refine or_congr_left ⟨?_, ?_⟩
  · rintro ⟨t, rfl⟩
    exact ⟨2 * Real.pi * t, by simp [strandOval, StripCurve.coord, ovalCurve]; ring, rfl, rfl⟩
  · rintro ⟨θ, h0, h1, h2⟩
    have e : 2 * Real.pi * (θ / (2 * Real.pi)) = θ := mul_div_cancel₀ _ Real.two_pi_pos.ne'
    refine ⟨θ / (2 * Real.pi), ?_⟩
    simp only [strandOval, StripCurve.coord, ovalCurve, strandOvalHeight, e]
    rw [← h1, ← h2, show 1 / 256 - 1 / 512 * Real.cos θ = q.1 by rw [h0]; ring]

lemma coordSet_strandCap :
    coordSet (fun i : Fin 0 => i.elim0) (strandCapArcs bl bt) =
      coordSet strandOval (turnedArc bl bt) \ edgePoint 1 '' halfBox ∪
        edgePoint 1 '' (strandsModel ∩ halfBox) := by
  have hT : ∀ q, q ∈ coordSet (fun i : Fin 0 => i.elim0) (strandCapArcs bl bt) ↔
      (∃ s, |s| ≤ 1 ∧ q.1 = (2 - turnX s) / 256 ∧ q.2.1 = turnWidth (2 * s) ∧
        q.2.2 = 1 / 2 - q.2.1 / 4) ∨
      q ∈ coordSet (fun i : Fin 0 => i.elim0) (turnedArc bl bt) := fun q => by
    rw [mem_coordSet_arcs, Fin.exists_fin_two, mem_coordSet_arcs, Fin.exists_fin_one]
    refine or_congr_left ⟨?_, ?_⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨2 * t - 1, abs_le.2 (two_mul_sub_one_mem ht), rfl, rfl, rfl⟩
    · rintro ⟨s, hs, h0, h1, h2⟩
      obtain ⟨s0, s1⟩ := abs_le.1 hs
      refine ⟨(s + 1) / 2, ⟨by linarith, by linarith⟩, ?_⟩
      simp only [strandCapArcs, Matrix.cons_val_zero, StripCurve.coord, uCurve, strandCapX,
        strandCapY, show 2 * ((s + 1) / 2) - 1 = s by ring]
      rw [← h0, ← h1, ← h2]
  refine eq_diff_union_image (fun p hp => ?_) (fun q hq => ?_) fun q hq => ?_
  · have hp0 := (abs_lt.1 (hp.2 0)).2
    rw [hT, or_iff_left fun h => by
      have := lt_of_mem_turnedArc h; rw [edgePoint_eq hp] at this; linarith, edgePoint_eq hp]
    simp only [one_mul, strandsModel, mem_ofPred_eq]
    constructor
    · rintro ⟨s, -, h0, h1, h2⟩
      have hs : 1 / 2 ≤ |s| := by
        by_contra hn
        rw [turnX_of_le (not_le.1 hn).le] at h0
        linarith [turnArc_le_one s]
      have := abs_turnWidth_of_half_le hs
      rw [← h1] at this
      exact ⟨by rw [← sq_abs, this]; norm_num, by linarith⟩
    · rintro ⟨h, h'⟩
      have hp1 : p 1 = 1 / 4 ∨ p 1 = -(1 / 4) :=
        eq_or_eq_neg_of_sq_eq_sq _ _ (by rw [h]; norm_num)
      obtain ⟨s, hs, hv, hw⟩ := exists_same_width (g := turnX) contDiff_turnX.continuous turnX_neg
        (b := 1) (v := 2 - p 0) (s := 4 * p 1) (by norm_num)
        ⟨by rw [turnX_of_le (by norm_num)]; linarith [turnArc_le_one (1 / 2)],
          by rw [turnX_one]; linarith [hp.1]⟩
        (by rcases hp1 with e | e <;> rw [e] <;> norm_num)
      refine ⟨s, hs, by rw [hv]; ring, ?_, by rw [h']; ring⟩
      rw [hw]
      rcases hp1 with e | e <;> rw [e]
      · rw [turnWidth_of_ge (by norm_num)]
      · rw [turnWidth_of_le (by norm_num)]
  · rcases (hT q).1 hq with ⟨s, hs, h0, h1, h2⟩ | h
    swap; · exact .inl (mem_coordSet_strandOval.2 (.inr h))
    rcases le_or_gt (turnX s) 1 with hx | hx
    · obtain ⟨θ, -, hθ, hw⟩ := exists_angle_of_turnX hx
      refine .inl (mem_coordSet_strandOval.2 (.inl ⟨Real.pi - θ, ?_, ?_, h2⟩))
      · rw [Real.cos_pi_sub, h0, hθ]; ring
      · rw [Real.sin_pi_sub, hw, h1]
    · refine .inr ?_
      obtain ⟨x, y, z⟩ := q
      simp only at h0 h1 h2
      have hb : turnX s ≤ 2 := (turnX_le s).trans (by nlinarith [sq_abs s, abs_nonneg s])
      exact mem_image_edgePoint_of_width (by rw [h0]; linarith) (by rw [h0]; linarith)
        (h1 ▸ abs_turnWidth_le _) h2
  · rcases mem_coordSet_strandOval.1 hq with ⟨θ, h0, h1, h2⟩ | h
    swap; · exact .inl ((hT q).2 (.inr h))
    rcases le_or_gt (Real.cos θ) 0 with hc | hc
    · obtain ⟨s, hs, hv, hw⟩ := exists_turnX_of_angle θ
      refine .inl ((hT q).2 (.inl ⟨s, hs, ?_, by rw [hw, h1], h2⟩))
      rw [h0, hv, abs_of_nonpos hc]; ring
    · refine .inr ?_
      obtain ⟨x, y, z⟩ := q
      simp only at h0 h1 h2
      exact mem_image_edgePoint_of_width (by rw [h0]; linarith [Real.cos_le_one θ])
        (by rw [h0]; linarith) (h1 ▸ abs_turnWidth_le _) h2

lemma coordSet_strandOval :
    coordSet strandOval (turnedArc bl bt) =
      coordSet strandOval (turnedArc bl bt) \ edgePoint 1 '' halfBox ∪
        edgePoint 1 '' (turnbackModel ∩ halfBox) := by
  refine eq_diff_union_image (fun p hp => ?_) (fun q hq => .inl hq) fun q hq => .inl hq
  have hp0 := (abs_lt.1 (hp.2 0)).2
  rw [mem_coordSet_strandOval, or_iff_left fun h => by
    have := lt_of_mem_turnedArc h; rw [edgePoint_eq hp] at this; linarith, edgePoint_eq hp]
  simp only [one_mul, turnbackModel, mem_ofPred_eq]
  refine exists_congr fun θ => and_congr ?_ (and_congr_right fun _ => ?_)
  · constructor <;> intro h <;> linarith
  · constructor <;> intro h <;> linarith

/-! ### Two chords and the turnback from the right edge -/

/-- Two chords at `y = ±1/4` whose heights fall with the position on the left. -/
def edgeChords (bl bt : ℝ) : Fin 2 → StripCurve := fun i =>
  graphCurve (![fun _ => -(1 / 4), fun _ => 1 / 4] i)
    (![pairChordHeight (9 / 16) bl, pairChordHeight (7 / 16) bt] i)

/-- The turnback from the right edge whose part near the left edge is the model turnback. -/
def farArc (bl bt : ℝ) : Fin 1 → StripCurve :=
  fun _ => uCurve farX farY fun s => slantHeight bl bt (farX s) (farY s)

lemma isPairPart_edgeChords (hl : bl ∈ Ioo (0 : ℝ) 1) (ht : bt ∈ Ioo (0 : ℝ) 1) (hne : bl ≠ bt) :
    IsPairPart bl bt (fun i : Fin 0 => i.elim0) (edgeChords bl bt) :=
  (isGraphPair_chords hl ht (by norm_num) (by norm_num) (by norm_num)).isPairPart hne

lemma isPairPart_farArc (hl : bl ∈ Ioo (0 : ℝ) 1) (ht : bt ∈ Ioo (0 : ℝ) 1) (hne : bl ≠ bt) :
    IsPairPart bl bt (fun i : Fin 0 => i.elim0) (farArc bl bt) :=
  (isTurn_far hl ht).isPairPart hne

lemma mem_coordSet_edgeChords {q : ℝ × ℝ × ℝ} :
    q ∈ coordSet (fun i : Fin 0 => i.elim0) (edgeChords bl bt) ↔
      q.1 ∈ Icc (0 : ℝ) 1 ∧ |q.2.1| = 1 / 4 ∧ q.2.2 = slantHeight bl bt q.1 q.2.1 := by
  have e1 : ∀ t, pairChordHeight (9 / 16) bl t = slantHeight bl bt t (-(1 / 4)) := fun t => by
    rw [pairChordHeight, slantHeight, rightHeight_bot]; ring
  have e2 : ∀ t, pairChordHeight (7 / 16) bt t = slantHeight bl bt t (1 / 4) := fun t => by
    rw [pairChordHeight, slantHeight, rightHeight_top]; ring
  rw [mem_coordSet_arcs, Fin.exists_fin_two]
  constructor
  · rintro (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩) <;>
      refine ⟨ht, by norm_num [edgeChords, StripCurve.coord, graphCurve], ?_⟩
    exacts [e1 t, e2 t]
  · rintro ⟨ht, hy, hz⟩
    obtain ⟨x, y, z⟩ := q
    simp only at ht hy hz
    rcases (abs_eq (by norm_num)).1 hy with rfl | rfl
    · exact .inr ⟨x, ht, Prod.ext rfl (Prod.ext rfl ((e2 x).trans hz.symm))⟩
    · exact .inl ⟨x, ht, Prod.ext rfl (Prod.ext rfl ((e1 x).trans hz.symm))⟩

lemma slantHeight_left {x y : ℝ} (h : x ≤ 3 / 4) : slantHeight bl bt x y = 1 / 2 - y / 4 := by
  rw [slantHeight, lateRamp_of_le h]; ring

lemma coordSet_edgeChords :
    coordSet (fun i : Fin 0 => i.elim0) (edgeChords bl bt) =
      coordSet (fun i : Fin 0 => i.elim0) (edgeChords bl bt) \ edgePoint 1 '' halfBox ∪
        edgePoint 1 '' (strandsModel ∩ halfBox) := by
  refine eq_diff_union_image (fun p hp => ?_) (fun q hq => .inl hq) fun q hq => .inl hq
  have hI := inWindow_edgePoint (b := 1) hp
  rw [mem_coordSet_edgeChords, slantHeight_left hI.1.2,
    and_iff_right ⟨hI.1.1, hI.1.2.trans (by norm_num)⟩, edgePoint_eq hp]
  simp only [one_mul, strandsModel, mem_ofPred_eq]
  refine and_congr ?_ ?_
  · rw [← sq_abs (p 1)]
    exact ⟨fun h => by rw [h]; norm_num, fun h => by nlinarith [abs_nonneg (p 1)]⟩
  · constructor <;> intro h <;> linarith

lemma coordSet_farArc :
    coordSet (fun i : Fin 0 => i.elim0) (farArc bl bt) =
      coordSet (fun i : Fin 0 => i.elim0) (edgeChords bl bt) \ edgePoint 1 '' halfBox ∪
        edgePoint 1 '' (turnbackModel ∩ halfBox) := by
  obtain ⟨k1, k2⟩ := farScale_bounds
  have hsq : farScale ^ 2 = 255 := Real.sq_sqrt (by norm_num)
  have hT : ∀ q, q ∈ coordSet (fun i : Fin 0 => i.elim0) (farArc bl bt) ↔
      ∃ σ, |σ| ≤ farScale ∧ q.1 = turnX σ / 256 ∧ q.2.1 = turnWidth (2 * σ) ∧
        q.2.2 = slantHeight bl bt q.1 q.2.1 := fun q => by
    rw [mem_coordSet_arcs, Fin.exists_fin_one]
    constructor
    · rintro ⟨t, ht, rfl⟩
      refine ⟨farScale * (2 * t - 1), ?_, rfl, ?_, rfl⟩
      · exact abs_mul_le_of_mem (by linarith) (two_mul_sub_one_mem ht)
      · simp [farArc, StripCurve.coord, uCurve, farY, mul_assoc]
    · rintro ⟨σ, hσ, h0, h1, h2⟩
      obtain ⟨a, b⟩ := abs_le.1 hσ
      have hk : (0 : ℝ) < farScale := by linarith
      refine ⟨(σ / farScale + 1) / 2, ⟨?_, ?_⟩, ?_⟩
      · have : -1 ≤ σ / farScale := by rw [le_div_iff₀ hk]; linarith
        linarith
      · have : σ / farScale ≤ 1 := by rw [div_le_one hk]; linarith
        linarith
      · have e : farScale * (2 * ((σ / farScale + 1) / 2) - 1) = σ := by field_simp; ring
        simp only [farArc, StripCurve.coord, uCurve, farX, farY, mul_assoc, e]
        rw [← h0, ← h1, ← h2]
  refine eq_diff_union_image (fun p hp => ?_) (fun q hq => ?_) fun q hq => ?_
  · have hp0 := (abs_lt.1 (hp.2 0)).2
    rw [hT, slantHeight_left (inWindow_edgePoint hp).1.2, edgePoint_eq hp]
    simp only [one_mul, turnbackModel, mem_ofPred_eq]
    constructor
    · rintro ⟨σ, -, h0, h1, h2⟩
      obtain ⟨θ, -, hθ, hw⟩ := exists_angle_of_turnX (s := σ) (by linarith)
      exact ⟨θ, by linarith, by rw [hw, h1], by linarith⟩
    · rintro ⟨θ, h0, h1, h2⟩
      obtain ⟨s, hs, hv, hw⟩ := exists_turnX_of_angle θ
      refine ⟨s, hs.trans (by linarith), ?_, by rw [hw, h1], by linarith⟩
      rw [hv, abs_of_pos (show 0 < Real.cos θ by linarith), h0]
  · obtain ⟨σ, hσ, h0, h1, h2⟩ := (hT q).1 hq
    rcases lt_or_ge q.1 (1 / 256) with h | h
    · refine .inr ?_
      obtain ⟨x, y, z⟩ := q
      simp only at h0 h1 h2 h
      exact mem_image_edgePoint_of_width (by rw [h0]; linarith [half_le_turnX σ]) h
        (h1 ▸ abs_turnWidth_le _) (h2.trans (slantHeight_left (by linarith)))
    · refine .inl (mem_coordSet_edgeChords.2 ⟨⟨by linarith, ?_⟩, ?_, h2⟩)
      · have := turnX_le σ
        have : σ ^ 2 ≤ 255 := by
          rw [← hsq, ← sq_abs σ]; exact pow_le_pow_left₀ (abs_nonneg σ) hσ 2
        linarith
      · rw [h1]
        refine abs_turnWidth_of_half_le ?_
        by_contra hn
        have := turnArc_lt_one (s := σ) (by linarith [not_le.1 hn])
        rw [turnX_of_le (not_le.1 hn).le] at h0
        linarith
  · obtain ⟨hx, hy, hz⟩ := mem_coordSet_edgeChords.1 hq
    rcases lt_or_ge q.1 (1 / 256) with h | h
    · refine .inr ?_
      obtain ⟨x, y, z⟩ := q
      simp only at hx hy hz h
      exact mem_image_edgePoint_of_width hx.1 h hy.le (hz.trans (slantHeight_left (by linarith)))
    · obtain ⟨σ, hσ, hv, hw⟩ := exists_same_width (g := turnX) contDiff_turnX.continuous turnX_neg
        (b := farScale) (v := 256 * q.1) (s := 4 * q.2.1) (by linarith)
        ⟨by rw [turnX_of_le (by norm_num)]; linarith [turnArc_le_one (1 / 2)],
          by rw [turnX_of_ge (by rw [abs_of_pos (by linarith)]; linarith), hsq]; linarith [hx.2]⟩
        (by rw [abs_mul, hy]; norm_num)
      refine .inl ((hT q).2 ⟨σ, hσ, by rw [hv]; ring, ?_, hz⟩)
      rw [hw]
      rcases (abs_eq (by norm_num)).1 hy with e | e <;> rw [e]
      · rw [turnWidth_of_ge (by norm_num)]
      · rw [turnWidth_of_le (by norm_num)]

namespace Bystanders

variable {k : ℕ} (K : Bystanders k bl bt) (hl : bl ∈ Ioo (0 : ℝ) 1) (ht : bt ∈ Ioo (0 : ℝ) 1)
  (hne : bl ≠ bt) (μ μ' : ℤˣ)

/-- The cap that starts as two strands, with both sign orders, and the oval that replaces it. -/
theorem isBoundaryTriple_cap :
    IsBoundaryTriple bigon.puncturedOrientation
      (K.stated (isPairPart_strandCap hl ht hne) ![-1, μ] ![1, μ'])
      (K.stated (isPairPart_strandCap hl ht hne) ![1, μ] ![-1, μ'])
      (K.stated (isPairPart_strandOval hl ht hne) (fun _ => μ) fun _ => μ') := by
  refine ⟨edgeChart 256 1, 1 / 2, 1 / 4,
    frameAt '' K.fixedCoords (coordSet strandOval (turnedArc bl bt) \ edgePoint 1 '' halfBox),
    Prod.map pointAt id '' K.fixedEnds (rightEnds bl bt μ μ'),
    isPositiveHalfPlaneChart_edgeChart (by norm_num) one_pos,
    K.isColumn (G := edgePoint 1) (fun p hp => column_edgeChart hp)
      (fun p hp => inWindow_edgePoint hp)
      (fun q hq => (isPairPart_strandOval hl ht hne).isStripTangle.x_mem_of_mem_coordSet hq.1)
      (fun p hp hq => hq.2 ⟨p, hp, rfl⟩), ?_,
    K.agreesInColumn (G := edgePoint 1) _ (fun p hp => column_edgeChart hp) ?_
      coordSet_strandCap ?_,
    K.agreesInColumn (G := edgePoint 1) _ (fun p hp => column_edgeChart hp) ?_
      coordSet_strandCap ?_,
    K.agreesInColumn (G := edgePoint 1) _ (fun p hp => column_edgeChart hp) (by simp)
      coordSet_strandOval ?_⟩
  · rw [edgeChart_origin]
    refine K.isHeightGap fun q hq => ⟨?_,
      ((isPairPart_strandOval hl ht hne).isStripTangle.x_mem_of_mem_coordSet hq.1).2⟩
    rcases mem_coordSet_strandOval.1 hq.1 with ⟨θ, h0, -, -⟩ | h
    · rw [h0]; linarith [Real.cos_le_one θ]
    · linarith [lt_of_mem_turnedArc h]
  all_goals obtain ⟨e0, e1⟩ := (isTurn_smoothing (bl := bl) (bt := bt) hl ht).coord_ends
  · rintro q (rfl | rfl)
    exacts [strandEnds_mem.1, strandEnds_mem.2]
  · rw [endSet_two, image_pair, edgePoint_strandEnds.1, edgePoint_strandEnds.2, rightEnds]
    simp only [strandCapArcs, turnedArc, Matrix.cons_val_one, Matrix.cons_val_fin_one, e0, e1]
    ext q
    norm_num [StripCurve.coord, uCurve, strandCapX, strandCapY, turnX_neg, turnX_one,
      turnWidth_of_ge, turnWidth_of_le]
  · rintro q (rfl | rfl)
    exacts [strandEnds_mem.1, strandEnds_mem.2]
  · rw [endSet_two, image_pair, edgePoint_strandEnds.1, edgePoint_strandEnds.2, rightEnds]
    simp only [strandCapArcs, turnedArc, Matrix.cons_val_one, Matrix.cons_val_fin_one, e0, e1]
    ext q
    norm_num [StripCurve.coord, uCurve, strandCapX, strandCapY, turnX_neg, turnX_one,
      turnWidth_of_ge, turnWidth_of_le]
  · rw [endSet_one, image_empty, union_empty, rightEnds]
    simp only [turnedArc, e0, e1]

/-- Two chords, with both sign orders on the left, and the turnback that replaces them. -/
theorem isBoundaryTriple_chords :
    IsBoundaryTriple bigon.puncturedOrientation
      (K.stated (isPairPart_edgeChords hl ht hne) ![-1, 1] ![μ, μ'])
      (K.stated (isPairPart_edgeChords hl ht hne) ![1, -1] ![μ, μ'])
      (K.stated (isPairPart_farArc hl ht hne) (fun _ => μ) fun _ => μ') := by
  refine ⟨edgeChart 256 1, 1 / 2, 1 / 4,
    frameAt '' K.fixedCoords
      (coordSet (fun i : Fin 0 => i.elim0) (edgeChords bl bt) \ edgePoint 1 '' halfBox),
    Prod.map pointAt id '' K.fixedEnds (rightEnds bl bt μ μ'),
    isPositiveHalfPlaneChart_edgeChart (by norm_num) one_pos,
    K.isColumn (G := edgePoint 1) (fun p hp => column_edgeChart hp)
      (fun p hp => inWindow_edgePoint hp)
      (fun q hq => (mem_coordSet_edgeChords.1 hq.1).1) (fun p hp hq => hq.2 ⟨p, hp, rfl⟩), ?_,
    K.agreesInColumn (G := edgePoint 1) _ (fun p hp => column_edgeChart hp) ?_
      coordSet_edgeChords ?_,
    K.agreesInColumn (G := edgePoint 1) _ (fun p hp => column_edgeChart hp) ?_
      coordSet_edgeChords ?_,
    K.agreesInColumn (G := edgePoint 1) _ (fun p hp => column_edgeChart hp) (by simp)
      coordSet_farArc ?_⟩
  · rw [edgeChart_origin]
    refine K.isHeightGap fun q hq => ?_
    obtain ⟨h, hy, hz⟩ := mem_coordSet_edgeChords.1 hq.1
    refine ⟨lt_of_le_of_ne h.1 fun e => hq.2 ?_, h.2⟩
    obtain ⟨x, y, z⟩ := q
    simp only at e hy hz h
    exact mem_image_edgePoint_of_width h.1 (by linarith) hy.le
      (hz.trans (slantHeight_left (by linarith)))
  · rintro q (rfl | rfl)
    exacts [strandEnds_mem.1, strandEnds_mem.2]
  · rw [endSet_two, image_pair, edgePoint_strandEnds.1, edgePoint_strandEnds.2, rightEnds]
    ext q
    norm_num [edgeChords, StripCurve.coord, graphCurve, pairChordHeight, isProfile_lateRamp.zero,
      isProfile_lateRamp.one]
    tauto
  · rintro q (rfl | rfl)
    exacts [strandEnds_mem.1, strandEnds_mem.2]
  · rw [endSet_two, image_pair, edgePoint_strandEnds.1, edgePoint_strandEnds.2, rightEnds]
    ext q
    norm_num [edgeChords, StripCurve.coord, graphCurve, pairChordHeight, isProfile_lateRamp.zero,
      isProfile_lateRamp.one]
    tauto
  · obtain ⟨e0, e1⟩ := (isTurn_far (bl := bl) (bt := bt) hl ht).coord_ends
    rw [endSet_one, image_empty, union_empty, rightEnds]
    simp only [farArc, e0, e1]

end Bystanders

end Canon.Skein.Bigon

end
