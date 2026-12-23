import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Johnson.Model.Layout

/-!
# The order of the legs of the model graph

The legs are smooth functions of the height that keep their order from left to right, stay in the
handlebody where they run in the plane of the holes, and reach their tracks and ports where they
should.

## Main results

* `Canon.JohnsonModel.Layout.base_false_lt_base_true`, `Canon.JohnsonModel.Layout.base_lt_base`
* `Canon.JohnsonModel.Layout.leg_mem_disc`: the legs keep within the disc with holes.
-/

noncomputable section

open Real Set
open scoped ContDiff

namespace Canon.JohnsonModel

open StandardSurface (holeAbscissa arcMiddle holeEdge rim)

lemma contDiff_ramp (a b : ℝ) : ContDiff ℝ ∞ (ramp a b) :=
  smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)

lemma ramp_nonneg (a b h : ℝ) : 0 ≤ ramp a b h := smoothTransition.nonneg _

lemma ramp_le_one (a b h : ℝ) : ramp a b h ≤ 1 := smoothTransition.le_one _

lemma ramp_of_le {a b h : ℝ} (hab : a < b) (hh : h ≤ a) : ramp a b h = 0 :=
  smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))

lemma ramp_of_ge {a b h : ℝ} (hab : a < b) (hh : b ≤ h) : ramp a b h = 1 :=
  smoothTransition.one_of_one_le ((one_le_div (by linarith)).2 (by linarith))

lemma strictMonoOn_ramp {a b : ℝ} (hab : a < b) : StrictMonoOn (ramp a b) (Icc a b) := by
  intro x hx y hy hxy
  refine smoothTransition_strictMonoOn ?_ ?_ (div_lt_div_of_pos_right (by linarith) (by linarith))
  all_goals
    refine ⟨div_nonneg (by linarith [hx.1, hy.1]) (by linarith), (div_le_one (by linarith)).2 ?_⟩
    linarith [hx.2, hy.2]

/-- An interpolation lies in an interval containing its two ends. -/
lemma lerp_mem {x y t lo hi : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) (hx : x ∈ Icc lo hi)
    (hy : y ∈ Icc lo hi) : x + (y - x) * t ∈ Icc lo hi := by
  constructor <;> nlinarith [hx.1, hx.2, hy.1, hy.2]

/-- An interpolation lies in an open interval containing its two ends. -/
lemma lerp_mem_Ioo {x y t lo hi : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) (hx : x ∈ Ioo lo hi)
    (hy : y ∈ Ioo lo hi) : x + (y - x) * t ∈ Ioo lo hi := by
  obtain ⟨h, h'⟩ := lerp_mem ht ht' (lo := min x y) (hi := max x y) ⟨min_le_left _ _,
    le_max_left _ _⟩
    ⟨min_le_right _ _, le_max_right _ _⟩
  exact ⟨(lt_min hx.1 hy.1).trans_le h, h'.trans_lt (max_lt hx.2 hy.2)⟩

/-- Interpolations keep a strict order. -/
lemma lerp_lt_lerp {x x' y y' t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) (hx : x < x') (hy : y < y') :
    x + (y - x) * t < x' + (y' - x') * t := by
  nlinarith [mul_le_mul_of_nonneg_right (min_le_left (x' - x) (y' - y)) (sub_nonneg.2 ht'),
    mul_le_mul_of_nonneg_right (min_le_right (x' - x) (y' - y)) ht,
    lt_min (sub_pos.2 hx) (sub_pos.2 hy)]

lemma contDiff_window : ContDiff ℝ ∞ window :=
  (contDiff_ramp _ _).mul (contDiff_const.sub (contDiff_ramp _ _))

lemma window_nonneg (d : ℝ) : 0 ≤ window d :=
  mul_nonneg (ramp_nonneg _ _ _) (sub_nonneg.2 (ramp_le_one _ _ _))

lemma window_le_one (d : ℝ) : window d ≤ 1 :=
  mul_le_one₀ (ramp_le_one _ _ _) (sub_nonneg.2 (ramp_le_one _ _ _))
    (by linarith [ramp_nonneg (1 / 2) (13 / 20) d])

lemma window_of_abs_le {d : ℝ} (hd : |d| ≤ 1 / 2) : window d = 1 := by
  obtain ⟨h, h'⟩ := abs_le.1 hd
  rw [window, ramp_of_ge (by norm_num) h, ramp_of_le (by norm_num) h']
  norm_num

lemma window_eq_zero {d : ℝ} (hd : 13 / 20 ≤ |d|) : window d = 0 := by
  rcases le_abs.1 hd with h | h
  · rw [window, ramp_of_ge (a := 1 / 2) (by norm_num) h]
    simp
  · rw [window, ramp_of_le (a := -(13 / 20)) (by norm_num) (by linarith)]
    simp

lemma window_of_le_abs {d : ℝ} (hd : 9 / 10 ≤ |d|) : window d = 0 :=
  window_eq_zero (le_trans (by norm_num) hd)

@[simp] lemma bit_false : bit false = 0 := rfl

@[simp] lemma bit_true : bit true = 1 := rfl

lemma bit_nonneg (s : Bool) : 0 ≤ bit s := by cases s <;> simp

lemma bit_le_one (s : Bool) : bit s ≤ 1 := by cases s <;> simp

namespace Layout

variable (l : Layout) {i j : ℕ} {s : Bool} {h : ℝ}

lemma track_mem (hi : i < l.genus) (s : Bool) : l.track i s ∈ Ioo (-2 : ℝ) (-(13 / 10)) := by
  have h1 : (i : ℝ) + 1 ≤ l.genus := by exact_mod_cast hi
  have h2 : (0 : ℝ) ≤ i := i.cast_nonneg
  have hd : (0 : ℝ) < 2 * l.genus + 1 := by positivity
  have := bit_nonneg s
  have := bit_le_one s
  have e : 0 < (2 * ((l.genus : ℝ) - i) - 1 + bit s) / (2 * l.genus + 1) ∧
      (2 * ((l.genus : ℝ) - i) - 1 + bit s) / (2 * l.genus + 1) < 1 :=
    ⟨div_pos (by linarith) hd, (div_lt_one hd).2 (by linarith)⟩
  rw [track, mul_div_assoc]
  exact ⟨by linarith [e.1], by linarith [e.2]⟩

lemma lowerPort_mem (hi : i ≤ l.pair) (s : Bool) : l.lowerPort i s ∈ Ioo (-2 : ℝ) (1 / 2) := by
  have h1 : (i : ℝ) ≤ l.pair := by exact_mod_cast hi
  have h2 : (0 : ℝ) ≤ i := i.cast_nonneg
  have hd : (0 : ℝ) < 2 * l.pair + l.points + 3 := by positivity
  have := bit_nonneg s
  have := bit_le_one s
  have e : 0 < (2 * ((l.pair : ℝ) - i) + bit s + 1) / (2 * l.pair + l.points + 3) ∧
      (2 * ((l.pair : ℝ) - i) + bit s + 1) / (2 * l.pair + l.points + 3) < 1 :=
    ⟨div_pos (by linarith) hd,
      (div_lt_one hd).2 (by linarith [(l.points.cast_nonneg : (0 : ℝ) ≤ l.points)])⟩
  rw [lowerPort, mul_div_assoc]
  exact ⟨by linarith [e.1], by linarith [e.2]⟩

lemma pointPort_mem (hj : j < l.points) : l.pointPort j ∈ Ioo (-2 : ℝ) (1 / 2) := by
  have h1 : (j : ℝ) + 1 ≤ l.points := by exact_mod_cast hj
  have hd : (0 : ℝ) < 2 * l.pair + l.points + 3 := by positivity
  have e : 0 < (2 * (l.pair : ℝ) + j + 3) / (2 * l.pair + l.points + 3) ∧
      (2 * (l.pair : ℝ) + j + 3) / (2 * l.pair + l.points + 3) < 1 :=
    ⟨by positivity, (div_lt_one hd).2 (by linarith)⟩
  rw [pointPort, mul_div_assoc]
  exact ⟨by linarith [e.1], by linarith [e.2]⟩

lemma middlePort_mem (s : Bool) : middlePort s ∈ Ioo (-2 : ℝ) (-(13 / 10)) := by
  cases s <;> constructor <;> norm_num [middlePort]

lemma upperPort_mem (hi : l.pair < i) (hi' : i < l.genus) (s : Bool) :
    l.upperPort i s ∈ Ioo (-2 : ℝ) (-(13 / 10)) := by
  have h1 : (i : ℝ) + 1 ≤ l.genus := by exact_mod_cast hi'
  have h2 : (l.pair : ℝ) + 1 ≤ i := by exact_mod_cast hi
  have hd : (0 : ℝ) < 2 * ((l.genus : ℝ) - l.pair) - 1 := by linarith
  have := bit_nonneg s
  have := bit_le_one s
  have e : 0 < (2 * ((l.genus : ℝ) - i) - 1 + bit s) / (2 * ((l.genus : ℝ) - l.pair) - 1) ∧
      (2 * ((l.genus : ℝ) - i) - 1 + bit s) / (2 * ((l.genus : ℝ) - l.pair) - 1) < 1 :=
    ⟨div_pos (by linarith) hd, (div_lt_one hd).2 (by linarith)⟩
  rw [upperPort, mul_div_assoc]
  exact ⟨by linarith [e.1], by linarith [e.2]⟩

lemma pointTrack_mem (hj : j < l.points) : l.pointTrack j ∈ Ioo (0 : ℝ) (1 / 2) := by
  have h1 : (j : ℝ) + 1 ≤ l.points := by exact_mod_cast hj
  refine ⟨div_pos (by positivity) (by positivity), (div_lt_iff₀ (by positivity)).2 ?_⟩
  linarith

lemma pointTrack_lt (hij : i < j) : l.pointTrack i < l.pointTrack j :=
  div_lt_div_of_pos_right (add_lt_add_of_lt_of_le (Nat.cast_lt.2 hij) le_rfl) (by positivity)

lemma track_lt_track (hij : i < j) (s t : Bool) : l.track j t < l.track i s := by
  have h1 : (i : ℝ) + 1 ≤ j := by exact_mod_cast hij
  have := bit_nonneg s
  have := bit_le_one t
  refine add_lt_add_of_le_of_lt le_rfl (div_lt_div_of_pos_right ?_ (by positivity))
  linarith

lemma lowerPort_lt_lowerPort (hij : i < j) (s t : Bool) : l.lowerPort j t < l.lowerPort i s := by
  have h1 : (i : ℝ) + 1 ≤ j := by exact_mod_cast hij
  have := bit_nonneg s
  have := bit_le_one t
  refine add_lt_add_of_le_of_lt le_rfl (div_lt_div_of_pos_right ?_ (by positivity))
  linarith

lemma lowerPort_lt_pointPort (i j : ℕ) (s : Bool) : l.lowerPort i s < l.pointPort j := by
  have := (i.cast_nonneg : (0 : ℝ) ≤ i)
  have := (j.cast_nonneg : (0 : ℝ) ≤ j)
  have := bit_le_one s
  refine add_lt_add_of_le_of_lt le_rfl (div_lt_div_of_pos_right ?_ (by positivity))
  linarith

lemma pointPort_lt (hij : i < j) : l.pointPort i < l.pointPort j := by
  have h1 : (i : ℝ) + 1 ≤ j := by exact_mod_cast hij
  refine add_lt_add_of_le_of_lt le_rfl (div_lt_div_of_pos_right ?_ (by positivity))
  linarith

lemma upperPort_lt_upperPort (hi : l.pair < i) (hij : i < j) (hj : j < l.genus) (s t : Bool) :
    l.upperPort j t < l.upperPort i s := by
  have h1 : (i : ℝ) + 1 ≤ j := by exact_mod_cast hij
  have h2 : (l.pair : ℝ) + 1 ≤ i := by exact_mod_cast hi
  have h3 : (j : ℝ) + 1 ≤ l.genus := by exact_mod_cast hj
  have := bit_nonneg s
  have := bit_le_one t
  refine add_lt_add_of_le_of_lt le_rfl (div_lt_div_of_pos_right ?_ (by linarith))
  linarith

lemma contDiff_base (i : ℕ) (s : Bool) : ContDiff ℝ ∞ (l.base i s) := by
  unfold base
  split_ifs
  · exact contDiff_const.add (contDiff_const.mul (contDiff_ramp _ _))
  · exact (contDiff_const.add (contDiff_const.mul (contDiff_ramp _ _))).add
      (contDiff_const.mul (contDiff_ramp _ _))
  · exact contDiff_const.add (contDiff_const.mul (contDiff_ramp _ _))

lemma base_of_le (hi : i ≤ l.pair) (hh : h ≤ holeAbscissa i + 141 / 100) :
    l.base i s h = l.lowerPort i s +
      (l.track i s - l.lowerPort i s) * ramp (-(1 / 2)) (-(3 / 10)) h := by
  rcases hi.lt_or_eq with h' | h'
  · simp [base, h']
  · simp [base, h',
      ramp_of_le (show holeAbscissa l.pair + 141 / 100 < holeAbscissa l.pair + 144 / 100 by
        linarith)
        (h' ▸ hh)]

lemma base_of_lt (hi : l.pair < i) :
    l.base i s h = l.upperPort i s + (l.track i s - l.upperPort i s) *
      ramp (holeAbscissa l.pair + 153 / 100) (holeAbscissa l.pair + 158 / 100) h := by
  simp [base, hi.not_gt, hi.ne']

/-- Over the height `-3/10` the leg of the pair runs from its track to the upper coupon. -/
lemma base_pair_of_ge (hh : -(3 / 10) ≤ h) :
    l.base l.pair s h = l.track l.pair s + (middlePort s - l.track l.pair s) *
      ramp (holeAbscissa l.pair + 141 / 100) (holeAbscissa l.pair + 144 / 100) h := by
  simp only [base, lt_irrefl, if_false, if_true, ramp_of_ge (show (-(1 / 2) : ℝ) < -(3 / 10) by
    norm_num) hh]
  ring

lemma three_le_holeAbscissa (i : ℕ) : 3 ≤ holeAbscissa i := by
  simp only [holeAbscissa]
  linarith [(i.cast_nonneg : (0 : ℝ) ≤ i)]

lemma holeAbscissa_add_three_le (hij : i < j) : holeAbscissa i + 3 ≤ holeAbscissa j := by
  have h1 : (i : ℝ) + 1 ≤ j := by exact_mod_cast hij
  simp only [holeAbscissa]
  linarith

lemma base_mem (hi : i < l.genus) : l.base i s h ∈ Ioo (-2 : ℝ) (1 / 2) := by
  have hl : ∀ {x : ℝ}, x ∈ Ioo (-2 : ℝ) (-(13 / 10)) → x ∈ Ioo (-2 : ℝ) (1 / 2) :=
    fun hx => ⟨hx.1, hx.2.trans (by norm_num)⟩
  rcases lt_trichotomy i l.pair with h' | h' | h'
  · simp only [base, h', if_true]
    exact lerp_mem_Ioo (ramp_nonneg _ _ _) (ramp_le_one _ _ _) (l.lowerPort_mem h'.le s)
      (hl (l.track_mem hi s))
  · rcases le_total h (holeAbscissa i + 141 / 100) with hh | hh
    · rw [l.base_of_le h'.le hh]
      exact lerp_mem_Ioo (ramp_nonneg _ _ _) (ramp_le_one _ _ _) (l.lowerPort_mem h'.le s)
        (hl (l.track_mem hi s))
    · subst h'
      rw [l.base_pair_of_ge (by linarith [three_le_holeAbscissa l.pair])]
      exact lerp_mem_Ioo (ramp_nonneg _ _ _) (ramp_le_one _ _ _) (hl (l.track_mem hi s))
        (hl (middlePort_mem s))
  · rw [l.base_of_lt h']
    exact lerp_mem_Ioo (ramp_nonneg _ _ _) (ramp_le_one _ _ _) (hl (l.upperPort_mem h' hi s))
      (hl (l.track_mem hi s))

lemma base_lt (hi : i < l.genus) (hh : i ≤ l.pair → -(3 / 10) ≤ h) :
    l.base i s h < -(13 / 10) := by
  rcases lt_trichotomy i l.pair with h' | h' | h'
  · simp only [base, h', if_true]
    rw [ramp_of_ge (by norm_num) (hh h'.le)]
    linarith [(l.track_mem hi s).2]
  · subst h'
    rw [l.base_pair_of_ge (hh le_rfl)]
    exact (lerp_mem_Ioo (ramp_nonneg _ _ _) (ramp_le_one _ _ _) (l.track_mem hi s)
      (middlePort_mem s)).2
  · rw [l.base_of_lt h']
    exact (lerp_mem_Ioo (ramp_nonneg _ _ _) (ramp_le_one _ _ _) (l.upperPort_mem h' hi s)
      (l.track_mem hi s)).2

lemma base_false_lt_base_true (hi : i < l.genus) : l.base i false h < l.base i true h := by
  have ht : l.track i false < l.track i true :=
    add_lt_add_of_le_of_lt le_rfl (div_lt_div_of_pos_right (by simp) (by positivity))
  have hl : l.lowerPort i false < l.lowerPort i true :=
    add_lt_add_of_le_of_lt le_rfl (div_lt_div_of_pos_right (by simp) (by positivity))
  have hp : middlePort false < middlePort true := by norm_num [middlePort]
  rcases lt_trichotomy i l.pair with h' | h' | h'
  · simp only [base, h', if_true]
    exact lerp_lt_lerp (ramp_nonneg _ _ _) (ramp_le_one _ _ _) hl ht
  · rcases le_total h (holeAbscissa i + 141 / 100) with hh | hh
    · rw [l.base_of_le h'.le hh, l.base_of_le h'.le hh]
      exact lerp_lt_lerp (ramp_nonneg _ _ _) (ramp_le_one _ _ _) hl ht
    · subst h'
      have h3 : -(3 / 10) ≤ h := by linarith [three_le_holeAbscissa l.pair]
      rw [l.base_pair_of_ge h3, l.base_pair_of_ge h3]
      exact lerp_lt_lerp (ramp_nonneg _ _ _) (ramp_le_one _ _ _) ht hp
  · have hu : l.upperPort i false < l.upperPort i true := by
      have h1 : (i : ℝ) + 1 ≤ l.genus := by exact_mod_cast hi
      have h2 : (l.pair : ℝ) + 1 ≤ i := by exact_mod_cast h'
      exact add_lt_add_of_le_of_lt le_rfl (div_lt_div_of_pos_right (by simp) (by linarith))
    rw [l.base_of_lt h', l.base_of_lt h']
    exact lerp_lt_lerp (ramp_nonneg _ _ _) (ramp_le_one _ _ _) hu ht

/-- On one side of the upper coupon the legs of higher holes are further left. -/
lemma base_lt_base (hij : i < j) (hj : j < l.genus)
    (hside : j ≤ l.pair ∧ h ≤ holeAbscissa l.pair + 141 / 100 ∨ l.pair < i) (s t : Bool) :
    l.base j t h < l.base i s h := by
  rcases hside with ⟨hj', hh⟩ | hi
  · have he : ∀ {k} {u : Bool}, k ≤ l.pair → l.base k u h = l.lowerPort k u +
        (l.track k u - l.lowerPort k u) * ramp (-(1 / 2)) (-(3 / 10)) h := fun {k u} hk => by
      rcases hk.lt_or_eq with h' | h'
      · simp [base, h']
      · exact l.base_of_le hk (h' ▸ hh)
    rw [he hj', he (hij.le.trans hj')]
    exact lerp_lt_lerp (ramp_nonneg _ _ _) (ramp_le_one _ _ _) (l.lowerPort_lt_lowerPort hij s t)
      (l.track_lt_track hij s t)
  · rw [l.base_of_lt hi, l.base_of_lt (hi.trans hij)]
    exact lerp_lt_lerp (ramp_nonneg _ _ _) (ramp_le_one _ _ _)
      (l.upperPort_lt_upperPort hi hij hj s t) (l.track_lt_track hij s t)

lemma pointLeg_mem (hj : j < l.points) : l.pointLeg j h ∈ Ioo (-2 : ℝ) (1 / 2) :=
  lerp_mem_Ioo (ramp_nonneg _ _ _) (ramp_le_one _ _ _) (l.pointPort_mem hj)
    ⟨by linarith [(l.pointTrack_mem hj).1], (l.pointTrack_mem hj).2⟩

lemma pointLeg_of_ge (hh : -(3 / 10) ≤ h) : l.pointLeg j h = l.pointTrack j := by
  rw [pointLeg, ramp_of_ge (by norm_num) hh]
  ring

lemma pointLeg_lt (hij : i < j) : l.pointLeg i h < l.pointLeg j h :=
  lerp_lt_lerp (ramp_nonneg _ _ _) (ramp_le_one _ _ _) (l.pointPort_lt hij)
    (l.pointTrack_lt hij)

lemma base_lt_pointLeg (hi : i ≤ l.pair) (hj : j < l.points)
    (hh : h ≤ holeAbscissa i + 141 / 100) : l.base i s h < l.pointLeg j h := by
  rw [l.base_of_le hi hh]
  refine lerp_lt_lerp (ramp_nonneg _ _ _) (ramp_le_one _ _ _) (l.lowerPort_lt_pointPort i j s) ?_
  linarith [(l.track_mem (hi.trans_lt l.pair_lt) s).2, (l.pointTrack_mem hj).1]

lemma contDiff_pointLeg (j : ℕ) : ContDiff ℝ ∞ (l.pointLeg j) :=
  contDiff_const.add (contDiff_const.mul (contDiff_ramp _ _))

lemma contDiff_swing (i : ℕ) : ContDiff ℝ ∞ (swing i) :=
  (contDiff_ramp _ _).mul (contDiff_const.sub (contDiff_ramp _ _))

lemma swing_nonneg (i : ℕ) (h : ℝ) : 0 ≤ swing i h :=
  mul_nonneg (ramp_nonneg _ _ _) (sub_nonneg.2 (ramp_le_one _ _ _))

lemma swing_le_one (i : ℕ) (h : ℝ) : swing i h ≤ 1 :=
  mul_le_one₀ (ramp_le_one _ _ _) (sub_nonneg.2 (ramp_le_one _ _ _))
    (by linarith [ramp_nonneg (holeAbscissa i + 105 / 100) (holeAbscissa i + 14 / 10) h])

lemma swing_eq_one (hh : |h - holeAbscissa i| ≤ 105 / 100) : swing i h = 1 := by
  obtain ⟨h1, h2⟩ := abs_le.1 hh
  simp [swing,
    ramp_of_ge (show holeAbscissa i - 14 / 10 < holeAbscissa i - 105 / 100 by linarith)
      (by linarith : holeAbscissa i - 105 / 100 ≤ h),
    ramp_of_le (show holeAbscissa i + 105 / 100 < holeAbscissa i + 14 / 10 by linarith)
      (by linarith : h ≤ holeAbscissa i + 105 / 100)]

lemma swing_eq_zero (hh : 14 / 10 ≤ |h - holeAbscissa i|) : swing i h = 0 := by
  rcases le_abs.1 hh with h' | h'
  · simp [swing,
      ramp_of_ge (show holeAbscissa i + 105 / 100 < holeAbscissa i + 14 / 10 by linarith)
        (by linarith : holeAbscissa i + 14 / 10 ≤ h)]
  · simp [swing,
      ramp_of_le (show holeAbscissa i - 14 / 10 < holeAbscissa i - 105 / 100 by linarith)
        (by linarith : h ≤ holeAbscissa i - 14 / 10)]

variable {g : ℕ}

/-- Near the centre of a hole the middle between it and the rim is smooth. -/
lemma contDiffAt_arcMiddle (hi : i < g) (hh : |h - holeAbscissa i| < 1) :
    ContDiffAt ℝ ∞ (arcMiddle g i) h := by
  have hi' : (i : ℝ) + 1 ≤ g := by exact_mod_cast hi
  obtain ⟨h1, h2⟩ := abs_lt.1 hh
  have h0 := three_le_holeAbscissa i
  simp only [holeAbscissa] at h1 h2 h0
  refine (((contDiff_const.sub ((contDiff_id.sub contDiff_const).pow 2)).contDiffAt.sqrt ?_).add
    ((contDiff_const.sub (contDiff_id.pow 2)).contDiffAt.sqrt ?_)).div_const 2
  · simp only [id_eq, holeAbscissa]
    nlinarith
  · simp only [id_eq]
    nlinarith

/-- In the window the middle is to the right of `3/2` and short of the rim. -/
lemma arcMiddle_mem (hi : i < g) (hh : |h - holeAbscissa i| ≤ 9 / 10) :
    3 / 2 < arcMiddle g i h ∧ arcMiddle g i h < rim g h := by
  have hi' : (i : ℝ) + 1 ≤ g := by exact_mod_cast hi
  obtain ⟨h1, h2⟩ := abs_le.1 hh
  have h0 := three_le_holeAbscissa i
  have he0 : 0 ≤ holeEdge i h := Real.sqrt_nonneg _
  have he1 : holeEdge i h ≤ 1 :=
    (Real.sqrt_le_one).2 (by nlinarith [sq_nonneg (h - holeAbscissa i)])
  simp only [holeAbscissa] at h1 h2 h0
  have hr : 3 < rim g h := by
    refine (Real.lt_sqrt (by norm_num)).2 ?_
    nlinarith
  unfold arcMiddle
  constructor <;> linarith

lemma contDiff_window_mul_arcMiddle (hi : i < g) {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ fun h => window (h - holeAbscissa i) * (arcMiddle g i h + f h) := by
  refine contDiff_iff_contDiffAt.2 fun h => ?_
  rcases lt_or_ge |h - holeAbscissa i| 1 with hh | hh
  · exact (contDiff_window.comp (contDiff_id.sub contDiff_const)).contDiffAt.mul
      ((contDiffAt_arcMiddle hi hh).add hf.contDiffAt)
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt continuous_const
      (continuous_abs.comp (continuous_id.sub continuous_const))).mem_nhds
        (show 9 / 10 < |h - holeAbscissa i| by linarith)] with x hx
    rw [window_of_le_abs (show 9 / 10 ≤ |x - holeAbscissa i| from le_of_lt hx), zero_mul]

lemma contDiff_rightPath (hi : i < l.genus) : ContDiff ℝ ∞ (l.rightPath i) := by
  show ContDiff ℝ ∞ fun h => l.rightPath i h
  unfold rightPath
  simpa only [← sub_eq_add_neg] using (contDiff_const (c := (3 / 2 : ℝ))).add
    (contDiff_window_mul_arcMiddle hi (contDiff_const (c := (-(3 / 2) : ℝ))))

lemma contDiff_leg (hi : i < l.genus) : ∀ s, ContDiff ℝ ∞ (l.leg i s)
  | false => by
    show ContDiff ℝ ∞ fun h => l.leftLeg i h
    unfold leftLeg
    split_ifs with hp
    · refine (l.contDiff_base i false).add ?_
      have hn := (contDiff_window_mul_arcMiddle hi (l.contDiff_base i false)).neg
      simpa only [← mul_neg, neg_add, ← sub_eq_add_neg] using hn
    · exact l.contDiff_base i false
  | true =>
    (l.contDiff_base i true).add ((contDiff_swing i).mul
      ((l.contDiff_rightPath hi).sub (l.contDiff_base i true)))

/-- The path to the right of a hole is at least at `3/2`, and at most at the larger of that and
the middle. -/
lemma rightPath_mem (hi : i < l.genus) :
    3 / 2 ≤ l.rightPath i h ∧
      (l.rightPath i h = 3 / 2 ∨ |h - holeAbscissa i| ≤ 9 / 10 ∧
        l.rightPath i h ≤ arcMiddle l.genus i h) := by
  unfold rightPath
  rcases le_or_gt |h - holeAbscissa i| (9 / 10) with hh | hh
  · have h1 := (arcMiddle_mem hi hh).1
    have := window_nonneg (h - holeAbscissa i)
    have := window_le_one (h - holeAbscissa i)
    exact ⟨by nlinarith, .inr ⟨hh, by nlinarith⟩⟩
  · simp [window_of_le_abs hh.le]

lemma base_true_le_rightLeg (hi : i < l.genus) : l.base i true h ≤ l.rightLeg i h := by
  have := (l.base_mem hi (s := true) (h := h)).2
  have := (l.rightPath_mem hi (h := h)).1
  unfold rightLeg
  nlinarith [swing_nonneg i h]

lemma rightLeg_of_window (hh : |h - holeAbscissa i| ≤ 105 / 100) :
    l.rightLeg i h = l.rightPath i h := by
  simp [rightLeg, swing_eq_one hh]

lemma rightLeg_of_swing_zero (hh : 14 / 10 ≤ |h - holeAbscissa i|) :
    l.rightLeg i h = l.base i true h := by
  simp [rightLeg, swing_eq_zero hh]

lemma leftLeg_of_ne (hi : i ≠ l.pair) : l.leftLeg i h = l.base i false h := if_neg hi

lemma leftLeg_of_window_zero (hh : 9 / 10 ≤ |h - holeAbscissa i|) :
    l.leftLeg i h = l.base i false h := by
  unfold leftLeg
  split_ifs
  · simp [window_of_le_abs hh]
  · rfl

lemma rightLeg_of_beside (hh : |h - holeAbscissa i| ∈ Icc (13 / 20 : ℝ) (105 / 100)) :
    l.rightLeg i h = 3 / 2 := by
  simp [l.rightLeg_of_window hh.2, rightPath, window_eq_zero hh.1]

/-- From the track on the left leg is to the left of `-13/10`. -/
lemma leftLeg_lt (hi : i < l.genus) (hh : i ≤ l.pair → -(3 / 10) ≤ h) :
    l.leftLeg i h < -(13 / 10) := by
  have hb := l.base_lt hi hh (s := false)
  unfold leftLeg
  split_ifs
  · rcases le_or_gt |h - holeAbscissa i| (9 / 10) with hd | hd
    · have hM := (arcMiddle_mem hi hd).1
      rw [mul_comm (window _)]
      set lo := min (l.base i false h) (-arcMiddle l.genus i h) - 1
      exact (lerp_mem_Ioo (window_nonneg _) (window_le_one _) (lo := lo)
        ⟨by linarith [min_le_left (l.base i false h) (-arcMiddle l.genus i h)], hb⟩
        ⟨by linarith [min_le_right (l.base i false h) (-arcMiddle l.genus i h)], by linarith⟩).2
    · simpa [window_of_le_abs hd.le] using hb
  · exact hb

lemma leftLeg_lt_rightLeg (hi : i < l.genus) : l.leftLeg i h < l.rightLeg i h := by
  rcases le_or_gt |h - holeAbscissa i| (9 / 10) with hd | hd
  · have hh : -(3 / 10) ≤ h := by linarith [(abs_le.1 hd).1, three_le_holeAbscissa i]
    rw [l.rightLeg_of_window (hd.trans (by norm_num))]
    linarith [l.leftLeg_lt hi fun _ => hh, (l.rightPath_mem hi (h := h)).1]
  · rw [l.leftLeg_of_window_zero hd.le]
    exact (l.base_false_lt_base_true hi).trans_le (l.base_true_le_rightLeg hi)

/-- The legs keep within the disc with holes, whatever the shares of the two legs at the top of a
loop. -/
lemma leg_mem_disc (hi : i < l.genus) (s : Bool) :
    l.leg i s h ∈ Ioo (-(2 : ℝ)) (3 / 2 + 1 / 100) ∨
      |h - holeAbscissa i| ≤ 9 / 10 ∧
        |l.leg i s h| ≤ max 2 (arcMiddle l.genus i h) := by
  cases s with
  | false =>
    show l.leftLeg i h ∈ _ ∨ _ ∧ |l.leftLeg i h| ≤ _
    rcases le_or_gt |h - holeAbscissa i| (9 / 10) with hh | hh
    · refine .inr ⟨hh, abs_le.2 ⟨?_, ?_⟩⟩
      · have hb := (l.base_mem hi (s := false) (h := h)).1
        have hM := (arcMiddle_mem hi hh).1
        unfold leftLeg
        split_ifs
        · nlinarith [window_nonneg (h - holeAbscissa i), window_le_one (h - holeAbscissa i),
            le_max_left (2 : ℝ) (arcMiddle l.genus i h),
              le_max_right (2 : ℝ) (arcMiddle l.genus i h)]
        · linarith [le_max_left (2 : ℝ) (arcMiddle l.genus i h)]
      · linarith [l.leftLeg_lt hi (h := h) fun _ => by
            linarith [(abs_le.1 hh).1, three_le_holeAbscissa i],
          le_max_left (2 : ℝ) (arcMiddle l.genus i h)]
    · left
      rw [l.leftLeg_of_window_zero hh.le]
      exact ⟨(l.base_mem hi).1, (l.base_mem hi).2.trans (by norm_num)⟩
  | true =>
    show l.rightLeg i h ∈ _ ∨ _ ∧ |l.rightLeg i h| ≤ _
    obtain ⟨hlo, hp | ⟨hh, hhi⟩⟩ := l.rightPath_mem hi (h := h)
    · left
      unfold rightLeg
      rw [mul_comm (swing i h)]
      refine lerp_mem_Ioo (swing_nonneg i h) (swing_le_one i h) ?_ ?_
      · exact ⟨(l.base_mem hi).1, (l.base_mem hi).2.trans (by norm_num)⟩
      · rw [hp]; norm_num
    · refine .inr ⟨hh, ?_⟩
      rw [l.rightLeg_of_window (hh.trans (by norm_num)), abs_of_nonneg (by linarith)]
      exact hhi.trans (le_max_right _ _)

end Layout

end Canon.JohnsonModel

end
