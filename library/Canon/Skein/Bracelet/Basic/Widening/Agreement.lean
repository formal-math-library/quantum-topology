import Canon.Skein.Bracelet.Basic
import Mathlib.Algebra.Field.Periodic
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Separation.Hausdorff

namespace BraceletAgreement

open Set Topology Filter CurveDiagram

/-- A complex number has norm `1` iff its coordinates satisfy `x ^ 2 + y ^ 2 = 1`. -/
theorem norm_eq_one_iff_sq (u : ℂ) : ‖u‖ = 1 ↔ u.re ^ 2 + u.im ^ 2 = 1 := by
  rw [← pow_eq_one_iff_of_nonneg (norm_nonneg u) two_ne_zero, Complex.sq_norm,
    Complex.normSq_apply]
  constructor <;> intro h <;> linear_combination h

/-- A complex number has norm at most `1` iff `x ^ 2 + y ^ 2 ≤ 1`. -/
theorem norm_le_one_iff_sq (u : ℂ) : ‖u‖ ≤ 1 ↔ u.re ^ 2 + u.im ^ 2 ≤ 1 := by
  rw [← pow_le_one_iff_of_nonneg (norm_nonneg u) two_ne_zero, Complex.sq_norm,
    Complex.normSq_apply]
  constructor <;> intro h <;> nlinarith [h]

/-- A complex number has norm less than `1` iff `x ^ 2 + y ^ 2 < 1`. -/
theorem norm_lt_one_iff_sq (u : ℂ) : ‖u‖ < 1 ↔ u.re ^ 2 + u.im ^ 2 < 1 := by
  rw [← pow_lt_one_iff_of_nonneg (norm_nonneg u) two_ne_zero, Complex.sq_norm,
    Complex.normSq_apply]
  constructor <;> intro h <;> nlinarith [h]

/-- A complex number has norm `r ≥ 0` iff `x ^ 2 + y ^ 2 = r ^ 2`. -/
theorem norm_eq_iff_sq (u : ℂ) {r : ℝ} (hr : 0 ≤ r) : ‖u‖ = r ↔ u.re ^ 2 + u.im ^ 2 = r ^ 2 := by
  rw [← sq_eq_sq₀ (norm_nonneg u) hr, Complex.sq_norm, Complex.normSq_apply]
  constructor <;> intro h <;> linear_combination h

/-- The arc of the unit circle about `p + q i` (`p, q = ±1`) inside the closed unit disc, read
by its height parameter `t ∈ [0, 1]`: from `q i` at `t = 0` to `p` at `t = 1`. -/
noncomputable def smoothingArc (p q t : ℝ) : ℂ :=
  ((p * (1 - √(1 - t ^ 2)) : ℝ) : ℂ) + ((q * (1 - t) : ℝ) : ℂ) * Complex.I

/-- The real part of a point of the arc. -/
theorem smoothingArc_re (p q t : ℝ) : (smoothingArc p q t).re = p * (1 - √(1 - t ^ 2)) := by
  simp [smoothingArc]

/-- The imaginary part of a point of the arc. -/
theorem smoothingArc_im (p q t : ℝ) : (smoothingArc p q t).im = q * (1 - t) := by
  simp [smoothingArc]

/-- The arc is a continuous path. -/
theorem continuous_smoothingArc (p q : ℝ) : Continuous (smoothingArc p q) := by
  unfold smoothingArc
  fun_prop

/-- The arc is injective (its imaginary part determines the parameter). -/
theorem smoothingArc_injective (p q : ℝ) (hq : q * q = 1) :
    Function.Injective (smoothingArc p q) := by
  intro a b h
  have h' := congrArg Complex.im h
  rw [smoothingArc_im, smoothingArc_im] at h'
  linear_combination (-q) * h' + (b - a) * hq

/-- The arc is exactly the part of the unit circle about `p + q i` in the closed unit disc. -/
theorem mem_smoothingArc_Icc_iff (p q : ℝ) (hp : p * p = 1) (hq : q * q = 1) (z : ℂ) :
    (∃ t ∈ Icc (0 : ℝ) 1, smoothingArc p q t = z) ↔
      (z.re - p) ^ 2 + (z.im - q) ^ 2 = 1 ∧ z.re ^ 2 + z.im ^ 2 ≤ 1 := by
  constructor
  · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
    rw [smoothingArc_re, smoothingArc_im]
    have hs0 : 0 ≤ √(1 - t ^ 2) := Real.sqrt_nonneg _
    have hs2 : √(1 - t ^ 2) ^ 2 = 1 - t ^ 2 := Real.sq_sqrt (by nlinarith)
    set s := √(1 - t ^ 2)
    have hst : 1 ≤ s + t := by nlinarith [mul_nonneg hs0 ht0, add_nonneg hs0 ht0]
    refine ⟨by linear_combination s ^ 2 * hp + t ^ 2 * hq + hs2, ?_⟩
    have e1 : (p * (1 - s)) ^ 2 = (1 - s) ^ 2 := by linear_combination (1 - s) ^ 2 * hp
    have e2 : (q * (1 - t)) ^ 2 = (1 - t) ^ 2 := by linear_combination (1 - t) ^ 2 * hq
    rw [e1, e2]
    nlinarith
  · rintro ⟨hc, hn⟩
    set x := z.re
    set y := z.im
    have hpx : 0 ≤ p * x := by nlinarith [sq_nonneg (y - q), sq_nonneg x]
    have hqy : 0 ≤ q * y := by nlinarith [sq_nonneg (x - p), sq_nonneg y]
    have hpx1 : p * x ≤ 1 := by nlinarith [sq_nonneg y]
    have hqy1 : q * y ≤ 1 := by nlinarith [sq_nonneg x]
    refine ⟨1 - q * y, ⟨by linarith, by linarith⟩, ?_⟩
    have hs : 1 - (1 - q * y) ^ 2 = (1 - p * x) ^ 2 := by
      linear_combination (-1) * hc + (1 - x ^ 2) * hp + (1 - y ^ 2) * hq
    apply Complex.ext
    · rw [smoothingArc_re, hs, Real.sqrt_sq (by linarith)]
      linear_combination x * hp
    · rw [smoothingArc_im]
      linear_combination y * hq

/-- The open arc is exactly the part of the unit circle about `p + q i` in the open unit disc. -/
theorem mem_smoothingArc_Ioo_iff (p q : ℝ) (hp : p * p = 1) (hq : q * q = 1) (z : ℂ) :
    (∃ t ∈ Ioo (0 : ℝ) 1, smoothingArc p q t = z) ↔
      (z.re - p) ^ 2 + (z.im - q) ^ 2 = 1 ∧ z.re ^ 2 + z.im ^ 2 < 1 := by
  constructor
  · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
    obtain ⟨hc, -⟩ := (mem_smoothingArc_Icc_iff p q hp hq _).1 ⟨t, ⟨ht0.le, ht1.le⟩, rfl⟩
    refine ⟨hc, ?_⟩
    rw [smoothingArc_re, smoothingArc_im]
    have hs0 : 0 < √(1 - t ^ 2) := Real.sqrt_pos.2 (by nlinarith)
    have hs2 : √(1 - t ^ 2) ^ 2 = 1 - t ^ 2 := Real.sq_sqrt (by nlinarith)
    set s := √(1 - t ^ 2)
    have hst : 1 < s + t := by nlinarith [mul_pos hs0 ht0, add_pos hs0 ht0]
    have e1 : (p * (1 - s)) ^ 2 = (1 - s) ^ 2 := by linear_combination (1 - s) ^ 2 * hp
    have e2 : (q * (1 - t)) ^ 2 = (1 - t) ^ 2 := by linear_combination (1 - t) ^ 2 * hq
    rw [e1, e2]
    nlinarith
  · rintro ⟨hc, hn⟩
    obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ := (mem_smoothingArc_Icc_iff p q hp hq z).2 ⟨hc, hn.le⟩
    refine ⟨t, ⟨?_, ?_⟩, rfl⟩
    · rcases ht0.lt_or_eq with h | h
      · exact h
      · subst h
        rw [smoothingArc_re, smoothingArc_im] at hn
        norm_num at hn
        nlinarith [abs_mul_abs_self q, abs_nonneg q]
    · rcases ht1.lt_or_eq with h | h
      · exact h
      · subst h
        rw [smoothingArc_re, smoothingArc_im] at hn
        norm_num at hn
        nlinarith [abs_mul_abs_self p, abs_nonneg p]

/-- Two arcs about opposite centres `±(p + q i)` are disjoint. -/
theorem disjoint_smoothingArc (p q : ℝ) (hp : p * p = 1) (hq : q * q = 1) :
    Disjoint (smoothingArc p q '' Icc 0 1) (smoothingArc (-p) (-q) '' Icc 0 1) := by
  rw [Set.disjoint_left]
  rintro z h₁ h₂
  obtain ⟨hc₁, -⟩ := (mem_smoothingArc_Icc_iff p q hp hq z).1 h₁
  obtain ⟨hc₂, -⟩ := (mem_smoothingArc_Icc_iff (-p) (-q) (by linarith [hp]) (by linarith [hq])
    z).1 h₂
  nlinarith [sq_nonneg z.re, sq_nonneg z.im]

/-- Membership in `smoothingPicture (p + q i)` inside the closed disc, in coordinates. -/
theorem mem_smoothingPicture_iff (p q : ℝ) (z : ℂ) :
    z ∈ smoothingPicture ((p : ℂ) + (q : ℂ) * Complex.I) ↔
      (z.re - p) ^ 2 + (z.im - q) ^ 2 = 1 ∨ (z.re - -p) ^ 2 + (z.im - -q) ^ 2 = 1 := by
  simp only [smoothingPicture, mem_ofPred_eq, norm_eq_one_iff_sq, Complex.sub_re, Complex.add_re,
    Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.ofReal_im, Complex.I_im,
    Complex.sub_im, Complex.add_im, Complex.mul_im]
  constructor <;> rintro (h | h)
  · left; linear_combination h
  · right; linear_combination h
  · left; linear_combination h
  · right; linear_combination h

/-- The resolution for `w` meets the open unit disc in the two open arcs about `±w`, and the
closed unit disc in the two closed arcs, whenever `w = p + q i` with `p, q = ±1`. -/
theorem smoothingPicture_inter_eq (p q : ℝ) (hp : p * p = 1) (hq : q * q = 1) :
    smoothingPicture ((p : ℂ) + (q : ℂ) * Complex.I) ∩ Metric.ball 0 1 =
        smoothingArc p q '' Ioo 0 1 ∪ smoothingArc (-p) (-q) '' Ioo 0 1 ∧
      smoothingPicture ((p : ℂ) + (q : ℂ) * Complex.I) ∩ Metric.closedBall 0 1 =
        smoothingArc p q '' Icc 0 1 ∪ smoothingArc (-p) (-q) '' Icc 0 1 := by
  have hp' : -p * -p = 1 := by linarith [hp]
  have hq' : -q * -q = 1 := by linarith [hq]
  constructor
  · ext z
    simp only [mem_inter_iff, mem_union, mem_smoothingPicture_iff, Metric.mem_ball,
      dist_zero_right, norm_lt_one_iff_sq]
    rw [show z ∈ smoothingArc p q '' Ioo 0 1 ↔ _ from mem_smoothingArc_Ioo_iff p q hp hq z,
      show z ∈ smoothingArc (-p) (-q) '' Ioo 0 1 ↔ _ from mem_smoothingArc_Ioo_iff _ _ hp' hq' z]
    tauto
  · ext z
    simp only [mem_inter_iff, mem_union, mem_smoothingPicture_iff, Metric.mem_closedBall,
      dist_zero_right, norm_le_one_iff_sq]
    rw [show z ∈ smoothingArc p q '' Icc 0 1 ↔ _ from mem_smoothingArc_Icc_iff p q hp hq z,
      show z ∈ smoothingArc (-p) (-q) '' Icc 0 1 ↔ _ from mem_smoothingArc_Icc_iff _ _ hp' hq' z]
    tauto

/-- The two ends of the arc about `p + q i`: `q i` at `0`, `p` at `1`. -/
theorem smoothingArc_ends (p q : ℝ) :
    smoothingArc p q 0 = (q : ℂ) * Complex.I ∧ smoothingArc p q 1 = (p : ℂ) := by
  constructor <;> apply Complex.ext <;>
    simp [smoothingArc_re, smoothingArc_im]

/-- (Fig. 4 (C)) For `w = 1 + i` the resolution `smoothingPicture w` meets the open unit disc in
two disjoint arcs, the open parts of two injective paths: one from `i` to `1`, one from `-i` to
`-1`; in the closed disc it is the two closed arcs, so its rim points are `±1`, `±i`.
Module: `Canon.Skein.Bracelet.Basic`.
Catalogue: qt-def-skein-relations-q-1-specialization. -/
theorem smoothingPicture_one_add_I_arcs :
    ∃ γ₁ γ₂ : ℝ → ℂ, Continuous γ₁ ∧ Continuous γ₂ ∧ InjOn γ₁ (Icc 0 1) ∧
      InjOn γ₂ (Icc 0 1) ∧ Disjoint (γ₁ '' Icc 0 1) (γ₂ '' Icc 0 1) ∧
      γ₁ 0 = Complex.I ∧ γ₁ 1 = 1 ∧ γ₂ 0 = -Complex.I ∧ γ₂ 1 = -1 ∧
      smoothingPicture (1 + Complex.I) ∩ Metric.ball 0 1 = γ₁ '' Ioo 0 1 ∪ γ₂ '' Ioo 0 1 ∧
      smoothingPicture (1 + Complex.I) ∩ Metric.closedBall 0 1 =
        γ₁ '' Icc 0 1 ∪ γ₂ '' Icc 0 1 := by
  obtain ⟨h₁, h₂⟩ := smoothingPicture_inter_eq 1 1 (by norm_num) (by norm_num)
  have hw : ((1 : ℝ) : ℂ) + ((1 : ℝ) : ℂ) * Complex.I = 1 + Complex.I := by simp
  rw [hw] at h₁ h₂
  refine ⟨smoothingArc 1 1, smoothingArc (-1) (-1), continuous_smoothingArc _ _,
    continuous_smoothingArc _ _, (smoothingArc_injective _ _ (by norm_num)).injOn,
    (smoothingArc_injective _ _ (by norm_num)).injOn,
    disjoint_smoothingArc 1 1 (by norm_num) (by norm_num), ?_, ?_, ?_, ?_, h₁, h₂⟩ <;>
    simp [smoothingArc_ends]

/-- (Fig. 4 (C)) For `w = 1 - i` the resolution `smoothingPicture w` meets the open unit disc in
two disjoint arcs, the open parts of two injective paths: one from `-i` to `1`, one from `i` to
`-1`; in the closed disc it is the two closed arcs, so its rim points are `±1`, `±i`.
Module: `Canon.Skein.Bracelet.Basic`.
Catalogue: qt-def-skein-relations-q-1-specialization. -/
theorem smoothingPicture_one_sub_I_arcs :
    ∃ γ₁ γ₂ : ℝ → ℂ, Continuous γ₁ ∧ Continuous γ₂ ∧ InjOn γ₁ (Icc 0 1) ∧
      InjOn γ₂ (Icc 0 1) ∧ Disjoint (γ₁ '' Icc 0 1) (γ₂ '' Icc 0 1) ∧
      γ₁ 0 = -Complex.I ∧ γ₁ 1 = 1 ∧ γ₂ 0 = Complex.I ∧ γ₂ 1 = -1 ∧
      smoothingPicture (1 - Complex.I) ∩ Metric.ball 0 1 = γ₁ '' Ioo 0 1 ∪ γ₂ '' Ioo 0 1 ∧
      smoothingPicture (1 - Complex.I) ∩ Metric.closedBall 0 1 =
        γ₁ '' Icc 0 1 ∪ γ₂ '' Icc 0 1 := by
  obtain ⟨h₁, h₂⟩ := smoothingPicture_inter_eq 1 (-1) (by norm_num) (by norm_num)
  have hw : ((1 : ℝ) : ℂ) + ((-1 : ℝ) : ℂ) * Complex.I = 1 - Complex.I := by
    push_cast; ring
  rw [hw, neg_neg] at h₁ h₂
  refine ⟨smoothingArc 1 (-1), smoothingArc (-1) 1, continuous_smoothingArc _ _,
    continuous_smoothingArc _ _, (smoothingArc_injective _ _ (by norm_num)).injOn,
    (smoothingArc_injective _ _ (by norm_num)).injOn, ?_, ?_, ?_, ?_, ?_, h₁, h₂⟩
  · simpa using disjoint_smoothingArc 1 (-1) (by norm_num) (by norm_num)
  all_goals simp [smoothingArc_ends]

/-- No path inside `smoothingPicture w` runs from `a` to `b` when `a` lies on the circle about
`w`, `b` lies at distance at least `3/2` from `w`, and `‖w‖ > 5/4` (the two circles about `±w`
are then at distance more than `1/2`). -/
theorem not_joined_of_far (w a b : ℂ) (hw : 5 / 4 < ‖w‖) (ha : ‖a - w‖ = 1)
    (hb : 3 / 2 ≤ ‖b - w‖) :
    ¬ ∃ γ : ℝ → ℂ, ContinuousOn γ (Icc 0 1) ∧ γ '' Icc 0 1 ⊆ smoothingPicture w ∧
      γ 0 = a ∧ γ 1 = b := by
  rintro ⟨γ, hγ, hsub, h0, h1⟩
  have hf : ContinuousOn (fun t ↦ ‖γ t - w‖) (Icc 0 1) :=
    (hγ.sub continuousOn_const).norm
  obtain ⟨t, ht, hteq⟩ := intermediate_value_Icc (zero_le_one' ℝ) hf
    (show (3 / 2 - 1 / 4 : ℝ) ∈ Icc _ _ by simp only [h0, h1, ha]; constructor <;> linarith)
  simp only at hteq
  rcases hsub ⟨t, ht, rfl⟩ with h | h
  · rw [h] at hteq; norm_num at hteq
  · have : ‖(2 : ℂ) * w‖ ≤ ‖γ t + w‖ + ‖γ t - w‖ := by
      calc ‖(2 : ℂ) * w‖ = ‖(γ t + w) - (γ t - w)‖ := by ring_nf
        _ ≤ ‖γ t + w‖ + ‖γ t - w‖ := norm_sub_le _ _
    rw [norm_mul, h, hteq] at this
    norm_num at this
    linarith

/-- `‖1 ± i‖ > 5/4`. -/
theorem norm_one_add_mul_I_gt (q : ℝ) (hq : q * q = 1) :
    5 / 4 < ‖(1 : ℂ) + (q : ℂ) * Complex.I‖ := by
  have h : ‖(1 : ℂ) + (q : ℂ) * Complex.I‖ ^ 2 = 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp
    linarith [hq]
  nlinarith [norm_nonneg ((1 : ℂ) + (q : ℂ) * Complex.I)]

/-- (Fig. 4 (C)) The two resolutions pair the four rim points differently: in the closed disc
the picture for `w = 1 + i` joins `1` to `i` and the picture for `w = 1 - i` joins `1` to `-i`,
while no path inside the picture for `1 + i` runs from `1` to `-i` and none inside the picture
for `1 - i` runs from `1` to `i`.
Module: `Canon.Skein.Bracelet.Basic`.
Catalogue: qt-def-skein-relations-q-1-specialization. -/
theorem smoothingPicture_pairings_differ :
    (∃ γ : ℝ → ℂ, Continuous γ ∧
        γ '' Icc 0 1 ⊆ smoothingPicture (1 + Complex.I) ∩ Metric.closedBall 0 1 ∧
        γ 0 = 1 ∧ γ 1 = Complex.I) ∧
    (∃ γ : ℝ → ℂ, Continuous γ ∧
        γ '' Icc 0 1 ⊆ smoothingPicture (1 - Complex.I) ∩ Metric.closedBall 0 1 ∧
        γ 0 = 1 ∧ γ 1 = -Complex.I) ∧
    (¬ ∃ γ : ℝ → ℂ, ContinuousOn γ (Icc 0 1) ∧ γ '' Icc 0 1 ⊆ smoothingPicture (1 + Complex.I) ∧
        γ 0 = 1 ∧ γ 1 = -Complex.I) ∧
    (¬ ∃ γ : ℝ → ℂ, ContinuousOn γ (Icc 0 1) ∧ γ '' Icc 0 1 ⊆ smoothingPicture (1 - Complex.I) ∧
        γ 0 = 1 ∧ γ 1 = Complex.I) := by
  obtain ⟨γ₁, γ₂, hc₁, hc₂, hi₁, hi₂, hj, h₁0, h₁1, h₂0, h₂1, hA', hA⟩ :=
    smoothingPicture_one_add_I_arcs
  obtain ⟨δ₁, δ₂, hd₁, hd₂, hk₁, hk₂, hk, hd0, hd1, he0, he1, hB', hB⟩ :=
    smoothingPicture_one_sub_I_arcs
  refine ⟨⟨fun t ↦ γ₁ (1 - t), hc₁.comp (continuous_const.sub continuous_id), ?_, ?_, ?_⟩,
    ⟨fun t ↦ δ₁ (1 - t), hd₁.comp (continuous_const.sub continuous_id), ?_, ?_, ?_⟩, ?_, ?_⟩
  · rintro _ ⟨t, ⟨ht0, ht1⟩, rfl⟩
    rw [hA]
    exact Or.inl ⟨1 - t, ⟨by linarith, by linarith⟩, rfl⟩
  · simpa using h₁1
  · simpa using h₁0
  · rintro _ ⟨t, ⟨ht0, ht1⟩, rfl⟩
    rw [hB]
    exact Or.inl ⟨1 - t, ⟨by linarith, by linarith⟩, rfl⟩
  · simpa using hd1
  · simpa using hd0
  · have := not_joined_of_far (1 + Complex.I) 1 (-Complex.I)
      (by simpa using norm_one_add_mul_I_gt 1 (by norm_num)) (by simp)
      (le_trans (by simp; norm_num) (Complex.abs_im_le_norm _))
    exact this
  · have := not_joined_of_far (1 - Complex.I) 1 Complex.I
      (by simpa [sub_eq_add_neg] using norm_one_add_mul_I_gt (-1) (by norm_num)) (by simp)
      (le_trans (by simp; norm_num) (Complex.abs_im_le_norm _))
    exact this

section Pictures

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fact (Module.finrank ℝ E = 2)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S]
  [ChartedSpace H S] {P : Finset S}

/-- The radial shrinking about `c`: `y ↦ c + ((9 - 2 ‖y - c‖) / 8) (y - c)`, which fixes the
circle of radius `1/2` about `c` and pulls the rest of the unit disc towards it. -/
noncomputable def discShrink (c y : ℂ) : ℂ := c + ((9 - 2 * ‖y - c‖) / 8 : ℝ) • (y - c)

/-- The displacement of the shrinking from its centre. -/
theorem discShrink_sub (c y : ℂ) :
    discShrink c y - c = ((9 - 2 * ‖y - c‖) / 8 : ℝ) • (y - c) := by
  simp [discShrink]

/-- The distance of the shrunk point from the centre: `ρ(s) = s (9 - 2 s) / 8`. -/
theorem norm_discShrink_sub (c y : ℂ) (hy : ‖y - c‖ ≤ 4) :
    ‖discShrink c y - c‖ = ‖y - c‖ * (9 - 2 * ‖y - c‖) / 8 := by
  rw [discShrink_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
  ring

/-- The shrinking is continuous. -/
theorem continuous_discShrink (c : ℂ) : Continuous (discShrink c) := by
  unfold discShrink
  fun_prop

/-- A point of the closed unit disc is at distance at most `3/2` from a centre of norm `≤ 1/2`. -/
theorem norm_sub_le_three_halves {c y : ℂ} (hc : ‖c‖ ≤ 2⁻¹) (hy : ‖y‖ ≤ 1) :
    ‖y - c‖ ≤ 3 / 2 := by
  have := norm_sub_le y c
  linarith

/-- The shrinking is injective on the closed unit disc. -/
theorem discShrink_inj {c y y' : ℂ} (hc : ‖c‖ ≤ 2⁻¹) (hy : ‖y‖ ≤ 1) (hy' : ‖y'‖ ≤ 1)
    (h : discShrink c y = discShrink c y') : y = y' := by
  have hs := norm_sub_le_three_halves hc hy
  have hs' := norm_sub_le_three_halves hc hy'
  have h0 := norm_nonneg (y - c)
  have h0' := norm_nonneg (y' - c)
  have hn : ‖discShrink c y - c‖ = ‖discShrink c y' - c‖ := by rw [h]
  rw [norm_discShrink_sub c y (by linarith), norm_discShrink_sub c y' (by linarith)] at hn
  have hm : (‖y - c‖ - ‖y' - c‖) * (9 - 2 * ‖y - c‖ - 2 * ‖y' - c‖) = 0 := by
    linear_combination 8 * hn
  have hss : ‖y - c‖ = ‖y' - c‖ := by
    rcases mul_eq_zero.1 hm with h1 | h1
    · linarith
    · linarith
  have h1 := congrArg (· - c) h
  simp only [discShrink_sub] at h1
  rw [hss] at h1
  have hl : ((9 - 2 * ‖y' - c‖) / 8 : ℝ) ≠ 0 := by
    have : 0 < ((9 - 2 * ‖y' - c‖) / 8 : ℝ) := by linarith
    exact this.ne'
  exact sub_left_injective (smul_right_injective ℂ hl h1)

/-- The shrunk point lies in the open unit disc, unless it is a fixed point on the circle of
radius `1/2` about the centre. -/
theorem norm_discShrink_lt {c y : ℂ} (hc : ‖c‖ ≤ 2⁻¹) (hy : ‖y‖ ≤ 1) :
    ‖discShrink c y‖ < 1 ∨ (discShrink c y = y ∧ ‖y - c‖ = 2⁻¹) := by
  have hs := norm_sub_le_three_halves hc hy
  have h0 := norm_nonneg (y - c)
  rcases lt_trichotomy ‖y - c‖ 2⁻¹ with h | h | h
  · left
    calc ‖discShrink c y‖ = ‖c + (discShrink c y - c)‖ := by congr 1; abel
      _ ≤ ‖c‖ + ‖discShrink c y - c‖ := norm_add_le _ _
      _ < 1 := by
        rw [norm_discShrink_sub c y (by linarith)]
        nlinarith [mul_pos (show (0 : ℝ) < 1 - 2 * ‖y - c‖ by linarith)
          (show (0 : ℝ) < 4 - ‖y - c‖ by linarith)]
  · right
    refine ⟨?_, h⟩
    simp only [discShrink, h]
    norm_num
  · left
    set l : ℝ := (9 - 2 * ‖y - c‖) / 8 with hl
    have hl0 : 0 ≤ l := by rw [hl]; linarith
    have hl1 : l < 1 := by rw [hl]; linarith
    have key : discShrink c y = (1 - l) • c + l • y := by
      simp only [discShrink, ← hl]
      rw [smul_sub, sub_smul, one_smul]
      abel
    rw [key]
    calc ‖(1 - l) • c + l • y‖ ≤ ‖(1 - l) • c‖ + ‖l • y‖ := norm_add_le _ _
      _ = (1 - l) * ‖c‖ + l * ‖y‖ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hl0,
          abs_of_nonneg (by linarith)]
      _ < 1 := by
        nlinarith [mul_le_mul_of_nonneg_left hc (show (0 : ℝ) ≤ 1 - l by linarith),
          mul_le_mul_of_nonneg_left hy hl0]

/-- The shrinking keeps the circle of radius `1/2` about its centre and its complement. -/
theorem discShrink_mem_circle_iff {c y : ℂ} (hs : ‖y - c‖ ≤ 3 / 2) :
    ‖discShrink c y - c‖ = 2⁻¹ ↔ ‖y - c‖ = 2⁻¹ := by
  rw [norm_discShrink_sub c y (by linarith)]
  constructor
  · intro h
    have hm : (1 - 2 * ‖y - c‖) * (‖y - c‖ - 4) = 0 := by linear_combination 8 * h
    rcases mul_eq_zero.1 hm with h1 | h1
    · linarith
    · linarith
  · intro h
    rw [h]
    norm_num

/-- The shrinking of the closed unit disc into itself, about a centre of norm `≤ 1/2`. -/
noncomputable def shrinkChart (c : ℂ) (hc : ‖c‖ ≤ 2⁻¹) :
    Metric.closedBall (0 : ℂ) 1 → Metric.closedBall (0 : ℂ) 1 :=
  fun y ↦ ⟨discShrink c y, by
    rw [mem_closedBall_zero_iff]
    rcases norm_discShrink_lt hc (mem_closedBall_zero_iff.1 y.2) with h | ⟨h, -⟩
    · exact h.le
    · rw [h]; exact mem_closedBall_zero_iff.1 y.2⟩

/-- The shrinking of the closed disc is a topological embedding. -/
theorem isEmbedding_shrinkChart (c : ℂ) (hc : ‖c‖ ≤ 2⁻¹) : IsEmbedding (shrinkChart c hc) := by
  have : CompactSpace (Metric.closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall 0 1)
  refine (Continuous.isClosedEmbedding ?_ ?_).toIsEmbedding
  · exact ((continuous_discShrink c).comp continuous_subtype_val).subtype_mk _
  · intro y y' h
    exact Subtype.ext (discShrink_inj hc (mem_closedBall_zero_iff.1 y.2)
      (mem_closedBall_zero_iff.1 y'.2) (congrArg Subtype.val h))

/-- The closed-disc form of a picture, from the open-disc form and a shrinking `ψ` of the disc
that fixes the marks `Q`, keeps the picture `A` and its complement, and sends every point into
the open disc except points of `A` whose image lies on `D`. -/
theorem closedPicture_of_shrink {D : CurveDiagram I S P}
    {e : Metric.closedBall (0 : ℂ) 1 → S} {Q A : Set ℂ} (h : D.IsPictureIn e Q A)
    (ψ : Metric.closedBall (0 : ℂ) 1 → Metric.closedBall (0 : ℂ) 1) (hψ : IsEmbedding ψ)
    (hQ : ∀ y : Metric.closedBall (0 : ℂ) 1, (y : ℂ) ∈ Q → ψ y = y)
    (hA : ∀ y : Metric.closedBall (0 : ℂ) 1, ((ψ y : ℂ) ∈ A ↔ (y : ℂ) ∈ A))
    (hrim : ∀ y : Metric.closedBall (0 : ℂ) 1, ¬ ‖(ψ y : ℂ)‖ < 1 →
      (y : ℂ) ∈ A ∧ e (ψ y) ∈ D.support) :
    IsEmbedding (e ∘ ψ) ∧ ↑P ∩ range (e ∘ ψ) = (e ∘ ψ) '' {z | ↑z ∈ Q} ∧
      D.support ∩ range (e ∘ ψ) = (e ∘ ψ) '' {z | ↑z ∈ A} := by
  obtain ⟨he, hP, hD⟩ := h
  refine ⟨he.comp hψ, ?_, ?_⟩
  · ext x
    constructor
    · rintro ⟨hxP, y, rfl⟩
      have hm : e (ψ y) ∈ ↑P ∩ range e := ⟨hxP, _, rfl⟩
      rw [hP] at hm
      obtain ⟨q, hq, hqe⟩ := hm
      have hq' : q = ψ y := he.injective hqe
      have hfix : ψ q = q := hQ q hq
      rw [hq'] at hfix hq
      have hy : ψ y = y := hψ.injective hfix
      rw [hy] at hq
      exact ⟨y, hq, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      have hm : e y ∈ ↑P ∩ range e := by rw [hP]; exact ⟨y, hy, rfl⟩
      refine ⟨?_, y, rfl⟩
      simp only [Function.comp_apply, hQ y hy]
      exact hm.1
  · ext x
    constructor
    · rintro ⟨hxD, y, rfl⟩
      by_cases hlt : ‖(ψ y : ℂ)‖ < 1
      · have hm : e (ψ y) ∈ D.support ∩ e '' {z | ‖(z : ℂ)‖ < 1} := ⟨hxD, ψ y, hlt, rfl⟩
        rw [hD] at hm
        obtain ⟨a, ⟨-, ha⟩, hae⟩ := hm
        rw [he.injective hae] at ha
        exact ⟨y, (hA y).1 ha, rfl⟩
      · exact ⟨y, (hrim y hlt).1, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      refine ⟨?_, y, rfl⟩
      by_cases hlt : ‖(ψ y : ℂ)‖ < 1
      · have hm : e (ψ y) ∈ e '' {z : Metric.closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ < 1 ∧ ↑z ∈ A} :=
          ⟨ψ y, ⟨hlt, (hA y).2 hy⟩, rfl⟩
        rw [← hD] at hm
        exact hm.1
      · exact (hrim y hlt).2

/-- The closed-disc form of a picture gives the open-disc form, in the same chart. -/
theorem isPictureIn_of_closedPicture {D : CurveDiagram I S P}
    {e : Metric.closedBall (0 : ℂ) 1 → S} {Q A : Set ℂ} (he : IsEmbedding e)
    (hP : ↑P ∩ range e = e '' {z | ↑z ∈ Q}) (hD : D.support ∩ range e = e '' {z | ↑z ∈ A}) :
    D.IsPictureIn e Q A := by
  refine ⟨he, hP, ?_⟩
  ext x
  constructor
  · rintro ⟨hxD, y, hy, rfl⟩
    have hm : e y ∈ D.support ∩ range e := ⟨hxD, y, rfl⟩
    rw [hD] at hm
    obtain ⟨a, ha, hae⟩ := hm
    rw [he.injective hae] at ha
    exact ⟨y, ⟨hy, ha⟩, rfl⟩
  · rintro ⟨y, ⟨hy, hyA⟩, rfl⟩
    have hm : e y ∈ e '' {z : Metric.closedBall (0 : ℂ) 1 | ↑z ∈ A} := ⟨y, hyA, rfl⟩
    rw [← hD] at hm
    exact ⟨hm.1, y, hy, rfl⟩

/-- On a Hausdorff surface the support of a diagram is closed (a finite union of images of
compact intervals). -/
theorem isClosed_support [T2Space S] (D : CurveDiagram I S P) : IsClosed D.support := by
  apply isClosed_iUnion_of_finite
  intro c
  apply IsCompact.isClosed
  rcases c with i | j
  · show IsCompact (D.path (.inl i) '' Icc 0 1)
    exact isCompact_Icc.image_of_continuousOn (D.contMDiffOn (.inl i)).continuousOn
  · have hc : Continuous (D.path (.inr j)) :=
      continuousOn_univ.mp (D.contMDiffOn (.inr j)).continuousOn
    show IsCompact (D.path (.inr j) '' univ)
    rw [image_univ, ← (D.periodic j).image_Icc one_pos 0]
    exact isCompact_Icc.image hc

/-- The monogon picture meets the unit circle only at its mark `1`. -/
theorem eq_one_of_mem_monogon {z : ℂ} (hz : ‖z - 2⁻¹‖ = 2⁻¹) (h1 : ‖z‖ = 1) : z = 1 := by
  rw [norm_eq_iff_sq _ (by norm_num)] at hz
  rw [norm_eq_one_iff_sq] at h1
  simp only [Complex.sub_re, Complex.sub_im] at hz
  norm_num at hz
  apply Complex.ext <;> simp only [Complex.one_re, Complex.one_im] <;> nlinarith

/-- On a Hausdorff surface, the rim mark `e 1` of a monogon picture lies on the diagram (it is a
limit of points of the monogon inside the open disc). -/
theorem mem_support_of_isPictureIn_monogon [T2Space S] {D : CurveDiagram I S P}
    {e : Metric.closedBall (0 : ℂ) 1 → S} (h : D.IsPictureIn e {1} monogonPicture) :
    e ⟨1, by simp⟩ ∈ D.support := by
  set T : Set (Metric.closedBall (0 : ℂ) 1) := {y | ‖(y : ℂ)‖ < 1 ∧ ↑y ∈ monogonPicture}
  have hsub : e '' T ⊆ D.support := fun x hx ↦ by
    rw [← h.2.2] at hx
    exact hx.1
  set m : ℝ → ℂ := fun r ↦ ((2⁻¹ + √(4⁻¹ - r ^ 2) : ℝ) : ℂ) + (r : ℂ) * Complex.I with hm
  have hmc : Continuous m := by rw [hm]; fun_prop
  have hm0 : m 0 = 1 := by
    have : √(4⁻¹ : ℝ) = 2⁻¹ := by
      rw [show (4⁻¹ : ℝ) = 2⁻¹ ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    apply Complex.ext <;> simp [hm, this] <;> norm_num
  have h1 : (⟨1, by simp⟩ : Metric.closedBall (0 : ℂ) 1) ∈ closure T := by
    rw [closure_subtype]
    have ht : Tendsto m (𝓝[>] 0) (𝓝 1) := hm0 ▸ (hmc.tendsto 0).mono_left nhdsWithin_le_nhds
    refine mem_closure_of_tendsto ht (Filter.eventually_of_mem (Ioo_mem_nhdsGT
      (show (0 : ℝ) < 2⁻¹ by norm_num)) fun r hr ↦ ?_)
    obtain ⟨hr0, hr1⟩ := hr
    have hs0 : 0 ≤ √(4⁻¹ - r ^ 2) := Real.sqrt_nonneg _
    have hs2 : √(4⁻¹ - r ^ 2) ^ 2 = 4⁻¹ - r ^ 2 := Real.sq_sqrt (by nlinarith)
    have hre : (m r).re = 2⁻¹ + √(4⁻¹ - r ^ 2) := by simp [hm]
    have him : (m r).im = r := by simp [hm]
    generalize √(4⁻¹ - r ^ 2) = s at hre hs0 hs2
    have hs1 : s < 2⁻¹ := by nlinarith [mul_pos hr0 hr0]
    have hlt : ‖m r‖ < 1 := by
      rw [norm_lt_one_iff_sq, hre, him]
      nlinarith
    refine ⟨⟨m r, mem_closedBall_zero_iff.2 hlt.le⟩, ⟨hlt, ?_⟩, rfl⟩
    show ‖m r - 2⁻¹‖ = 2⁻¹
    rw [norm_eq_iff_sq _ (by norm_num), Complex.sub_re, Complex.sub_im, hre, him]
    norm_num
    linear_combination hs2
  have := image_closure_subset_closure_image h.1.continuous ⟨_, h1, rfl⟩
  exact (isClosed_support D).closure_subset (closure_mono hsub this)

/-- The norm of a point `y` of the closed disc, as a complex number. -/
theorem norm_le_one_of_mem (y : Metric.closedBall (0 : ℂ) 1) : ‖(y : ℂ)‖ ≤ 1 :=
  mem_closedBall_zero_iff.1 y.2

/-- The shrinking about `0` is a positive real multiple of the point. -/
theorem discShrink_zero (y : ℂ) : discShrink 0 y = ((9 - 2 * ‖y‖) / 8 : ℝ) • y := by
  simp [discShrink]

/-- The shrinking about `0` sends the closed disc into the open disc. -/
theorem norm_shrinkChart_zero_lt (y : Metric.closedBall (0 : ℂ) 1) :
    ‖(shrinkChart 0 (by simp) y : ℂ)‖ < 1 := by
  rcases norm_discShrink_lt (c := 0) (by simp) (norm_le_one_of_mem y) with h | ⟨h, h'⟩
  · exact h
  · show ‖discShrink 0 (y : ℂ)‖ < 1
    rw [sub_zero] at h'
    rw [h, h']
    norm_num

/-- (Fig. 4 (C), (U), (P)) A picture of the crossing, or of the circle with no mark or with the
mark `0` at the centre, in the open disc of a chart `e` is, in a shrunk chart, the picture on the
whole closed disc: `D` meets the closed disc exactly in the picture and the marks in it are the
prescribed ones. No separation axiom on `S` is used. -/
theorem exists_closedPicture_of_isPictureIn_center {D : CurveDiagram I S P}
    {e : Metric.closedBall (0 : ℂ) 1 → S} {Q A : Set ℂ} (hQ : Q ⊆ {0})
    (hA : A = crossPicture ∨ A = circlePicture) (h : D.IsPictureIn e Q A) :
    ∃ e' : Metric.closedBall (0 : ℂ) 1 → S, IsEmbedding e' ∧
      ↑P ∩ range e' = e' '' {z | ↑z ∈ Q} ∧ D.support ∩ range e' = e' '' {z | ↑z ∈ A} := by
  have hc : ‖(0 : ℂ)‖ ≤ 2⁻¹ := by simp
  refine ⟨_, closedPicture_of_shrink h (shrinkChart 0 hc) (isEmbedding_shrinkChart 0 hc)
    ?_ ?_ ?_⟩
  · intro y hy
    have h0 : (y : ℂ) = 0 := hQ hy
    apply Subtype.ext
    show discShrink 0 (y : ℂ) = y
    rw [h0]; simp [discShrink]
  · intro y
    show discShrink 0 (y : ℂ) ∈ A ↔ (y : ℂ) ∈ A
    have hy := norm_le_one_of_mem y
    rcases hA with rfl | rfl
    · rw [discShrink_zero]
      have hl : ((9 - 2 * ‖(y : ℂ)‖) / 8 : ℝ) ≠ 0 := by
        have : 0 < ((9 - 2 * ‖(y : ℂ)‖) / 8 : ℝ) := by linarith
        exact this.ne'
      simp only [crossPicture, mem_ofPred_eq, Complex.real_smul, Complex.mul_re,
        Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero,
        mul_eq_zero, hl, false_or]
    · simp only [circlePicture, mem_ofPred_eq]
      have := discShrink_mem_circle_iff (c := 0) (y := y) (by rw [sub_zero]; linarith)
      simpa only [sub_zero] using this
  · intro y hy
    exact absurd (norm_shrinkChart_zero_lt y) hy

/-- (Fig. 4 (M)) On a Hausdorff surface, a monogon picture with its mark `1` on the rim, in
the open disc of a chart `e`, is, in a chart shrunk towards the monogon and fixing `1`, the
picture on the whole closed disc: `D` meets the closed disc exactly in the monogon and the only
mark in it is
`e 1`. -/
theorem exists_closedPicture_of_isPictureIn_monogon [T2Space S] {D : CurveDiagram I S P}
    {e : Metric.closedBall (0 : ℂ) 1 → S} (h : D.IsPictureIn e {1} monogonPicture) :
    ∃ e' : Metric.closedBall (0 : ℂ) 1 → S, IsEmbedding e' ∧
      ↑P ∩ range e' = e' '' {z | ↑z ∈ ({1} : Set ℂ)} ∧
      D.support ∩ range e' = e' '' {z | ↑z ∈ monogonPicture} := by
  have hc : ‖(2⁻¹ : ℂ)‖ ≤ 2⁻¹ := by simp
  have h1 : ‖(1 : ℂ) - 2⁻¹‖ = 2⁻¹ := by
    rw [show (1 : ℂ) - 2⁻¹ = 2⁻¹ by norm_num]; simp
  have hfix1 : discShrink 2⁻¹ 1 = 1 := by
    simp only [discShrink, h1]; norm_num
  refine ⟨_, closedPicture_of_shrink h (shrinkChart 2⁻¹ hc) (isEmbedding_shrinkChart 2⁻¹ hc)
    ?_ ?_ ?_⟩
  · intro y hy
    have h0 : (y : ℂ) = 1 := hy
    apply Subtype.ext
    show discShrink 2⁻¹ (y : ℂ) = y
    rw [h0, hfix1]
  · intro y
    show ‖discShrink 2⁻¹ (y : ℂ) - 2⁻¹‖ = 2⁻¹ ↔ ‖(y : ℂ) - 2⁻¹‖ = 2⁻¹
    exact discShrink_mem_circle_iff (norm_sub_le_three_halves hc (norm_le_one_of_mem y))
  · intro y hy
    rcases norm_discShrink_lt hc (norm_le_one_of_mem y) with h' | ⟨h', h''⟩
    · exact absurd h' hy
    · have hy1 : ‖(y : ℂ)‖ = 1 := by
        refine le_antisymm (norm_le_one_of_mem y) ?_
        have : ¬ ‖discShrink 2⁻¹ (y : ℂ)‖ < 1 := hy
        rw [h'] at this
        exact not_lt.1 this
      have hy' : (y : ℂ) = 1 := eq_one_of_mem_monogon h'' hy1
      have hψ : shrinkChart 2⁻¹ hc y = ⟨1, by simp⟩ := Subtype.ext (by
        show discShrink 2⁻¹ (y : ℂ) = 1
        rw [h', hy'])
      refine ⟨h'', ?_⟩
      rw [hψ]
      exact mem_support_of_isPictureIn_monogon h

/-- (Fig. 4, reduction disc) For each of the four pictures of the skein relations (the crossing
with no mark, the circle with no mark, the circle round the mark `0`, the monogon at the rim mark
`1`), `D` is the picture in the open disc of some chart iff there is a chart `e'` in which `D`
meets the closed disc exactly in the picture, `e' '' A`, and the marks in it are `e' '' Q`. The
charts are topological embeddings of the closed disc only (no smoothness, the rim of the open-disc
chart unconstrained); `S` is taken Hausdorff, which only the monogon case uses.
Module: `Canon.Skein.Bracelet.Basic`.
Catalogue: qt-def-skein-relations-q-1-specialization. -/
theorem exists_isPictureIn_iff_exists_closedPicture [T2Space S] (D : CurveDiagram I S P)
    (Q A : Set ℂ)
    (hQA : (Q = ∅ ∧ A = crossPicture) ∨ (Q = ∅ ∧ A = circlePicture) ∨
      (Q = {0} ∧ A = circlePicture) ∨ (Q = {1} ∧ A = monogonPicture)) :
    (∃ e, D.IsPictureIn e Q A) ↔
      ∃ e' : Metric.closedBall (0 : ℂ) 1 → S, IsEmbedding e' ∧
        ↑P ∩ range e' = e' '' {z | ↑z ∈ Q} ∧ D.support ∩ range e' = e' '' {z | ↑z ∈ A} := by
  constructor
  · rintro ⟨e, h⟩
    rcases hQA with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact exists_closedPicture_of_isPictureIn_center (empty_subset _) (Or.inl rfl) h
    · exact exists_closedPicture_of_isPictureIn_center (empty_subset _) (Or.inr rfl) h
    · exact exists_closedPicture_of_isPictureIn_center subset_rfl (Or.inr rfl) h
    · exact exists_closedPicture_of_isPictureIn_monogon h
  · rintro ⟨e', he, hP, hD⟩
    exact ⟨e', isPictureIn_of_closedPicture he hP hD⟩

end Pictures

end BraceletAgreement
