import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Johnson.Model.Pieces
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Johnson.Model.Region

/-!
# Where the arcs of the model graph are

At each height an arc of a hole lies between the two legs of that hole and within the disc with
holes, and an arc through a point lies on one of its two legs or, near its top, between them at the
depth of the mirror. Hence different arcs of the model graph are apart.

## Main definitions

* `Canon.JohnsonModel.Layout.IsSpot`: a place in reach of an arc of a hole.
* `Canon.JohnsonModel.Layout.IsPointSpot`: a place in reach of an arc through a point.

## Main results

* `Canon.JohnsonModel.arcPath_loop`, `Canon.JohnsonModel.arcPath_rise`,
  `Canon.JohnsonModel.arcPath_point`: where the arcs are.
* `Canon.JohnsonModel.Layout.IsSpot.abscissa_lt`: arcs of different holes are apart.
-/

noncomputable section

open Real Set
open scoped ContDiff

namespace Canon.JohnsonModel

open HandlebodyProfile (edge edge_pos)
open StandardSurface (holeAbscissa arcMiddle rim Space)

variable (l : Layout)

@[simp] lemma place_one (m : Bool) (X h : ℝ) : place l m X h 1 = h := by cases m <;> simp [place]

lemma place_zero (m : Bool) (X h : ℝ) :
    place l m X h 0 = bif m then 2 * l.centre - X else X := by cases m <;> simp [place]

lemma place_two (m : Bool) (X h : ℝ) : place l m X h 2 = bif m then Layout.depth else 0 := by
  cases m <;> simp [place]

lemma place_inj {m m' : Bool} {X X' h h' : ℝ} (he : place l m X h = place l m' X' h') :
    m = m' ∧ X = X' ∧ h = h' := by
  have h0 := congrArg (fun q => q 0) he
  have h1 := congrArg (fun q => q 1) he
  have h2 := congrArg (fun q => q 2) he
  have := Layout.depth_pos
  simp only [place_zero, place_one, place_two] at h0 h1 h2
  cases m <;> cases m' <;> simp at h0 h1 h2 ⊢ <;>
    first
      | exact ⟨h0, h1⟩
      | linarith

lemma place_affine (m : Bool) (S X Y h : ℝ) :
    (1 - S) • place l m X h + S • place l m Y h = place l m ((1 - S) * X + S * Y) h := by
  ext k
  fin_cases k <;> cases m <;> simp [place] <;> ring

lemma contDiff_place {X H : ℝ → ℝ} (hX : ContDiff ℝ ∞ X) (hH : ContDiff ℝ ∞ H) (m : Bool) :
    ContDiff ℝ ∞ fun h => place l m (X h) (H h) := by
  refine contDiff_euclidean.2 fun k => ?_
  fin_cases k <;> cases m <;> simp [place] <;>
    first
      | exact contDiff_const.sub hX
      | exact hX
      | exact hH
      | exact contDiff_const

namespace Layout

lemma contDiff_lift : ContDiff ℝ ∞ lift := contDiff_const.mul (contDiff_ramp _ _)

lemma lift_of_le {h : ℝ} (hh : h ≤ 1 / 10) : lift h = 0 := by
  rw [lift, ramp_of_le (by norm_num) hh, mul_zero]

lemma lift_of_ge {h : ℝ} (hh : 1 / 2 ≤ h) : lift h = depth := by
  rw [lift, ramp_of_ge (by norm_num) hh, mul_one]

lemma lift_nonneg (h : ℝ) : 0 ≤ lift h := mul_nonneg depth_pos.le (ramp_nonneg _ _ _)

lemma lowerTop_mem (m : Bool) : lowerTop m ∈ Icc (-(9 / 10) : ℝ) (-(3 / 4)) := by
  cases m <;> constructor <;> norm_num [lowerTop]

lemma loopTop_mem (i : ℕ) (m : Bool) :
    loopTop i m ∈ Icc (holeAbscissa i + 102 / 100) (holeAbscissa i + 104 / 100) := by
  cases m <;> constructor <;> simp [loopTop] <;> norm_num

lemma upperBottom_mem (m : Bool) :
    l.upperBottom m ∈ Icc (holeAbscissa l.pair + 145 / 100) (holeAbscissa l.pair + 149 / 100) := by
  cases m <;> constructor <;> simp [upperBottom] <;> norm_num

lemma upperTop_mem (m : Bool) :
    l.upperTop m ∈ Icc (holeAbscissa l.pair + 148 / 100) (holeAbscissa l.pair + 152 / 100) := by
  cases m <;> constructor <;> simp [upperTop] <;> norm_num

lemma upperBottom_lt_upperTop (m : Bool) : l.upperBottom m < l.upperTop m := by
  cases m <;> simp [upperBottom, upperTop] <;> norm_num

/-- The height is in reach of the arcs of a hole, in the spine or in its mirror. -/
def InSpan (i : ℕ) (m : Bool) (h : ℝ) : Prop :=
  i < l.pair ∧ h ∈ Icc (lowerTop m) (loopTop i m) ∨
    i = l.pair ∧ h ∈ Icc (lowerTop m) (l.upperBottom m) ∨
      l.pair < i ∧ h ∈ Icc (l.upperTop m) (loopTop i m)

/-- A place in reach of an arc of hole `i`. -/
structure IsSpot (i : ℕ) (m : Bool) (X h : ℝ) : Prop where
  span : l.InSpan i m h
  mem : X ∈ Icc (l.leftLeg i h) (l.rightLeg i h)
  inDisc : InDisc l.genus X h
  gap : ∀ j < l.genus, |h - holeAbscissa j| ≤ 9 / 10 → X < -(13 / 10) ∨ 3 / 2 ≤ X

variable {l} {i j : ℕ} {m : Bool} {X Y h : ℝ}

lemma InSpan.lo (hs : l.InSpan i m h) : -(9 / 10) ≤ h := by
  rcases hs with ⟨-, h1, -⟩ | ⟨-, h1, -⟩ | ⟨-, h1, -⟩
  · exact (lowerTop_mem m).1.trans h1
  · exact (lowerTop_mem m).1.trans h1
  · linarith [(l.upperTop_mem m).1, three_le_holeAbscissa l.pair]

lemma InSpan.hi (hs : l.InSpan i m h) (hi : i < l.genus) :
    h ≤ 3 * (l.genus : ℝ) + 152 / 100 := by
  have hi' : (i : ℝ) + 1 ≤ l.genus := by exact_mod_cast hi
  have hc : holeAbscissa i ≤ 3 * l.genus := by simp only [holeAbscissa]; linarith
  rcases hs with ⟨-, -, h2⟩ | ⟨rfl, -, h2⟩ | ⟨-, -, h2⟩
  · linarith [(loopTop_mem i m).2]
  · linarith [(l.upperBottom_mem m).2]
  · linarith [(loopTop_mem i m).2]

lemma leg_gap (hi : i < l.genus) (hj : |h - holeAbscissa j| ≤ 1) (s : Bool) :
    l.leg i s h < -(13 / 10) ∨ 3 / 2 ≤ l.leg i s h := by
  have h3 : -(3 / 10) ≤ h := by linarith [(abs_le.1 hj).1, three_le_holeAbscissa j]
  cases s with
  | false => exact .inl (l.leftLeg_lt hi fun _ => h3)
  | true =>
    rcases eq_or_ne j i with rfl | hne
    · right
      show 3 / 2 ≤ l.rightLeg j h
      rw [l.rightLeg_of_window (hj.trans (by norm_num))]
      exact (l.rightPath_mem hi).1
    · left
      show l.rightLeg i h < _
      rw [l.rightLeg_of_swing_zero ?_]
      · exact l.base_lt hi fun _ => h3
      obtain ⟨h1, h2⟩ := abs_le.1 hj
      rcases lt_or_gt_of_ne hne with h' | h'
      · exact le_abs.2 (.inr (by linarith [holeAbscissa_add_three_le h']))
      · exact le_abs.2 (.inl (by linarith [holeAbscissa_add_three_le h']))

lemma isSpot_leg (hi : i < l.genus) (hs : l.InSpan i m h) (s : Bool) :
    l.IsSpot i m (l.leg i s h) h where
  span := hs
  mem := by
    cases s
    · exact ⟨le_rfl, (l.leftLeg_lt_rightLeg hi).le⟩
    · exact ⟨(l.leftLeg_lt_rightLeg hi).le, le_rfl⟩
  inDisc := l.inDisc_leg hi s (by linarith [hs.lo]) (hs.hi hi)
  gap _ _ hj := leg_gap hi (hj.trans (by norm_num)) s

/-- A place between the legs just below the top of a loop is in reach of it. -/
lemma isSpot_between (hi : i < l.genus) (hs : l.InSpan i m h) (hne : i ≠ l.pair)
    (hh : holeAbscissa i + 1 < h) (hh' : h ≤ holeAbscissa i + 104 / 100) {S : ℝ} (hS : 0 ≤ S)
    (hS' : S ≤ 1) : l.IsSpot i m ((1 - S) * l.leg i false h + S * l.leg i true h) h := by
  have hfar : ∀ j, 1 < |h - holeAbscissa j| := fun j => by
    rcases lt_trichotomy j i with h' | rfl | h'
    · exact lt_abs.2 (.inl (by linarith [holeAbscissa_add_three_le h']))
    · exact lt_abs.2 (.inl (by linarith))
    · exact lt_abs.2 (.inr (by linarith [holeAbscissa_add_three_le h']))
  have hmem : ∀ s, l.leg i s h ∈ Ioo (-(2 : ℝ)) (3 / 2 + 1 / 100) := fun s =>
    (l.leg_mem_disc hi s).resolve_right fun hd => by linarith [hd.1, hfar i]
  have hlt : l.leg i false h < l.leg i true h := l.leftLeg_lt_rightLeg hi
  refine ⟨hs, ⟨?_, ?_⟩, l.inDisc_of_strip (by linarith [hs.lo]) (hs.hi hi) ⟨?_, ?_⟩
    fun j _ => .inl (hfar j), fun j _ hj => absurd (hfar j) (by linarith)⟩
  · show l.leg i false h ≤ _
    nlinarith
  · show _ ≤ l.leg i true h
    nlinarith
  · nlinarith [(hmem false).1, (hmem true).1]
  · nlinarith [(hmem false).2, (hmem true).2]

/-- The arcs of a higher hole are to the left. -/
theorem IsSpot.abscissa_lt (hX : l.IsSpot i m X h) (hY : l.IsSpot j m Y h) (hij : i < j)
    (hj : j < l.genus) : Y < X := by
  have hc := holeAbscissa_add_three_le hij
  have hcj := three_le_holeAbscissa l.pair
  have h1 : h ≤ holeAbscissa i + 152 / 100 := by
    rcases hX.span with ⟨-, -, h2⟩ | ⟨rfl, -, h2⟩ | ⟨-, -, h2⟩
    · linarith [(loopTop_mem i m).2]
    · linarith [(l.upperBottom_mem m).2]
    · linarith [(loopTop_mem i m).2]
  have hY' : Y ≤ l.base j true h := hY.mem.2.trans
    (l.rightLeg_of_swing_zero (le_abs.2 (.inr (by linarith)))).le
  obtain ⟨hne, hside⟩ : i ≠ l.pair ∧
      (j ≤ l.pair ∧ h ≤ holeAbscissa l.pair + 141 / 100 ∨ l.pair < i) := by
    rcases hX.span with ⟨hi, -, h2⟩ | ⟨rfl, -, h2⟩ | ⟨hi, -, -⟩
    · have := holeAbscissa_add_three_le hi
      refine ⟨hi.ne, .inl ⟨?_, by linarith [(loopTop_mem i m).2]⟩⟩
      rcases hY.span with ⟨hj', -⟩ | ⟨hj', -⟩ | ⟨-, h3, -⟩
      · exact hj'.le
      · exact hj'.le
      · linarith [(loopTop_mem i m).2, (l.upperTop_mem m).1]
    · rcases hY.span with ⟨hj', -⟩ | ⟨hj', -⟩ | ⟨-, h3, -⟩
      · exact absurd hj' (not_lt.2 hij.le)
      · exact absurd hj' hij.ne'
      · exact absurd h3 (not_le.2 (h2.trans_lt (l.upperBottom_lt_upperTop m)))
    · exact ⟨hi.ne', .inr hi⟩
  have hX' : l.base i false h ≤ X := (l.leftLeg_of_ne hne).ge.trans hX.mem.1
  exact hY'.trans_lt ((l.base_lt_base hij hj hside false true).trans_le hX')

/-- Below the swing of the lowest hole the arcs of the holes are to the left of the base legs. -/
lemma IsSpot.abscissa_le_base (hX : l.IsSpot i m X h) (hh : h ≤ 3 / 2) :
    i ≤ l.pair ∧ X ≤ l.base i true h := by
  have := three_le_holeAbscissa i
  refine ⟨?_, hX.mem.2.trans (l.rightLeg_of_swing_zero (le_abs.2 (.inr (by linarith)))).le⟩
  rcases hX.span with ⟨hi, -⟩ | ⟨hi, -⟩ | ⟨-, h1, -⟩
  · exact hi.le
  · exact hi.le
  · linarith [(l.upperTop_mem m).1, three_le_holeAbscissa l.pair]

lemma IsSpot.abs_lt_centre (hX : l.IsSpot i m X h) : |X| < l.centre - 2 := by
  have h1 := hX.inDisc.1
  have : (0 : ℝ) ≤ l.genus := by positivity
  refine abs_lt_of_sq_lt_sq ?_ (by unfold centre; linarith)
  unfold centre
  nlinarith [sq_nonneg h]

variable (l) in
/-- A place in reach of the arc through point `j`: on its rising leg, on its falling leg, or near
its top between them at the depth of the mirror. -/
def IsPointSpot (j : ℕ) (X h z : ℝ) : Prop :=
  h ≤ l.pointTop j ∧
    ((-(9 / 10) ≤ h ∧ X = l.pointLeg j h ∧ z = lift h) ∨
      (-(3 / 4) ≤ h ∧ X = 2 * l.centre - l.pointLeg j h ∧ z = depth) ∨
      (l.pointTop j - (1 / (4 * ((l.points : ℝ) + 1))) ^ 2 < h ∧ z = depth ∧
        X ∈ Icc (l.pointTrack j) (2 * l.centre - l.pointTrack j)))

lemma pointTop_mem (hj : j < l.points) : l.pointTop j ∈ Ioo (1 : ℝ) (3 / 2) := by
  have h1 : (j : ℝ) + 1 ≤ l.points := by exact_mod_cast hj
  have h2 : ((j : ℝ) + 1) / ((l.points : ℝ) + 1) < 1 := (div_lt_one (by positivity)).2 (by linarith)
  have h3 : 0 < ((j : ℝ) + 1) / ((l.points : ℝ) + 1) := by positivity
  rw [pointTop, mul_div_assoc]
  exact ⟨by linarith, by linarith⟩

lemma pointTop_gap (hij : i < j) :
    l.pointTop j + (1 / (4 * ((l.points : ℝ) + 1))) ^ 2 < l.pointTop i := by
  have h1 : (i : ℝ) + 1 ≤ j := by exact_mod_cast hij
  have hd : (0 : ℝ) < (l.points : ℝ) + 1 := by positivity
  have h3 : (1 / (4 * ((l.points : ℝ) + 1))) ^ 2 < 1 / 2 * (1 / ((l.points : ℝ) + 1)) := by
    rw [div_pow, one_pow, mul_one_div, div_div, div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have h2 : 1 / 2 * (1 / ((l.points : ℝ) + 1)) ≤
      1 / 2 * ((j : ℝ) + 1) / ((l.points : ℝ) + 1) -
        1 / 2 * ((i : ℝ) + 1) / ((l.points : ℝ) + 1) := by
    rw [← sub_div, mul_one_div]
    gcongr
    linarith
  unfold pointTop
  linarith

lemma pointSpot_sq_le : (1 / (4 * ((l.points : ℝ) + 1))) ^ 2 ≤ 1 / 16 := by
  have h : (1 : ℝ) / (4 * ((l.points : ℝ) + 1)) ≤ 1 / 4 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith
      [(l.points.cast_nonneg : (0 : ℝ) ≤ l.points)])
  have h0 : (0 : ℝ) ≤ 1 / (4 * ((l.points : ℝ) + 1)) := by positivity
  nlinarith

/-- The falling leg through a point is to the right of the rising one. -/
lemma pointLeg_lt_centre (hj : j < l.points) : l.pointLeg j h < l.centre := by
  have := (l.pointLeg_mem hj (h := h)).2
  have : (0 : ℝ) ≤ l.genus := by positivity
  unfold centre
  linarith

/-- Arcs through different points are apart. -/
theorem IsPointSpot.ne {z : ℝ} (hX : l.IsPointSpot i X h z) (hY : l.IsPointSpot j Y h z)
    (hij : i < j) (hj : j < l.points) : X ≠ Y := by
  have hgap := pointTop_gap (l := l) hij
  have hleg := l.pointLeg_lt (h := h) hij
  have hcj := l.pointLeg_lt_centre hj (h := h)
  obtain ⟨htop, hY⟩ := hY
  obtain ⟨-, ⟨-, hX, -⟩ | ⟨-, hX, -⟩ | ⟨h1, -, -⟩⟩ := hX
  rotate_left
  rotate_left
  · linarith
  all_goals
    intro he
    rcases hY with ⟨-, hY, -⟩ | ⟨-, hY, -⟩ | ⟨h2, -, hY⟩
    · linarith
    · linarith
    · have := (pointTop_mem (l := l) hj).1
      have := pointSpot_sq_le (l := l)
      rw [l.pointLeg_of_ge (by linarith : -(3 / 10) ≤ h)] at hX
      linarith [hY.1, hY.2, l.pointTrack_lt hij, (l.pointTrack_mem hj).2,
        (l.pointTrack_mem (hij.trans hj)).2, l.pointLeg_lt_centre hj (h := h)]

/-- An arc through a point is apart from the arcs of the holes. -/
theorem IsPointSpot.ne_place {z : ℝ} (hX : l.IsPointSpot j X h z) (hj : j < l.points)
    (hY : l.IsSpot i m Y h) : place l m Y h ≠ !₂[X, h, z] := by
  intro he
  have h0 : (bif m then 2 * l.centre - Y else Y) = X := by
    simpa [place_zero] using congrArg (fun q => q 0) he
  have h2 : (bif m then depth else 0) = z := by
    simpa [place_two] using congrArg (fun q => q 2) he
  have hd := depth_pos
  obtain ⟨htop, hX⟩ := hX
  have hh : h ≤ 3 / 2 := htop.trans (pointTop_mem (l := l) hj).2.le
  obtain ⟨hi, hY'⟩ := hY.abscissa_le_base hh
  have hb : l.base i true h < l.pointLeg j h :=
    l.base_lt_pointLeg hi hj (by linarith [three_le_holeAbscissa i])
  have hY2 := abs_lt.1 hY.abs_lt_centre
  have ht := (l.pointTrack_mem hj)
  rcases hX with ⟨-, hX, hz⟩ | ⟨-, hX, hz⟩ | ⟨h1, hz, hX⟩
  · cases m <;> simp at h0 h2
    · linarith
    · linarith [(l.pointLeg_mem hj (h := h)).2]
  · cases m <;> simp at h0 h2 <;> linarith
  · cases m <;> simp at h0 h2
    · linarith
    · have := (pointTop_mem (l := l) hj).1
      have := pointSpot_sq_le (l := l)
      rw [l.pointLeg_of_ge (by linarith : -(3 / 10) ≤ h)] at hb
      linarith [hX.2]

end Layout

variable {l}

/-- The loop of a hole at a height: between its legs and in reach. -/
theorem arcPath_loop {i : Fin l.genus} (hne : i.1 ≠ l.pair) (m : Bool) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    ∃ X h, arcPath l (.inl (⟨i, hne⟩, m)) t = place l m X h ∧ l.IsSpot i m X h := by
  set a := if i.1 < l.pair then Layout.lowerTop m else l.upperTop m with ha
  set H := Layout.loopTop i m
  obtain ⟨haH, hspan⟩ : a < H ∧ ∀ h ∈ Icc a H, l.InSpan i m h := by
    rcases lt_or_gt_of_ne hne with h | h
    · rw [ha, if_pos h]
      exact ⟨by linarith [(Layout.lowerTop_mem m).2, (Layout.loopTop_mem i m).1,
        Layout.three_le_holeAbscissa i], fun x hx => .inl ⟨h, hx⟩⟩
    · rw [ha, if_neg h.not_gt]
      exact ⟨by linarith [(l.upperTop_mem m).2, (Layout.loopTop_mem i m).1,
        Layout.holeAbscissa_add_three_le h], fun x hx => .inr (.inr ⟨h, hx⟩)⟩
  set h := archHeight H a a t
  have hh : h ∈ Icc a H := ⟨by simpa using min_le_archHeight haH.le haH ht, archHeight_le⟩
  rcases arch_eq_or_lt (f := fun h => place l m (l.leg i false h) h)
    (f' := fun h => place l m (l.leg i true h) h) (H := H) (a := a) (b := a) (t := t)
    (show (0 : ℝ) < 1 / 10 by norm_num) with he | he | he
  · exact ⟨_, h, he, Layout.isSpot_leg i.2 (hspan h hh) false⟩
  · exact ⟨_, h, he, Layout.isSpot_leg i.2 (hspan h hh) true⟩
  · refine ⟨_, h, place_affine l m _ _ _ h, Layout.isSpot_between i.2 (hspan h hh) hne ?_ ?_
      (changeover_nonneg _ _) (changeover_le_one _ _)⟩
    · have : H - (1 / 10 : ℝ) ^ 2 < h := he
      linarith [(Layout.loopTop_mem i m).1]
    · linarith [(Layout.loopTop_mem i m).2, hh.2]

/-- A leg of the pair at a height. -/
theorem arcPath_rise (s m : Bool) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    let h := Layout.lowerTop m + (l.upperBottom m - Layout.lowerTop m) * t
    arcPath l (.inr (.inl (s, m))) t = place l m (l.leg l.pair s h) h ∧
      l.IsSpot l.pair m (l.leg l.pair s h) h := by
  intro h
  have hlt : Layout.lowerTop m ≤ l.upperBottom m := by
    linarith [(Layout.lowerTop_mem m).2, (l.upperBottom_mem m).1,
      Layout.three_le_holeAbscissa l.pair]
  refine ⟨rfl, Layout.isSpot_leg l.pair_lt (.inr (.inl ⟨rfl, ?_, ?_⟩)) s⟩ <;>
    simp only [h] <;> nlinarith [ht.1, ht.2]

/-- The arc through a point at a height. -/
theorem arcPath_point (j : Fin l.points) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ∃ X h z, arcPath l (.inr (.inr j)) t = !₂[X, h, z] ∧ l.IsPointSpot j X h z := by
  obtain ⟨hH1, hH2⟩ := Layout.pointTop_mem (l := l) j.2
  set w := 1 / (4 * ((l.points : ℝ) + 1))
  have hw : 0 < w := by positivity
  set H := l.pointTop j
  set h := archHeight H (Layout.lowerTop false) (Layout.lowerTop true) t
  set p := archParam H (Layout.lowerTop false) (Layout.lowerTop true) t
  have hlo : -(9 / 10) ≤ h := by
    have := min_le_archHeight (a := Layout.lowerTop false) (b := Layout.lowerTop true) (H := H)
      (by linarith [(Layout.lowerTop_mem false).2]) (by linarith [(Layout.lowerTop_mem true).2]) ht
    linarith [le_min (Layout.lowerTop_mem false).1 (Layout.lowerTop_mem true).1]
  rcases le_or_gt p (-w) with hp | hp
  · refine ⟨_, h, _, ?_, archHeight_le, .inl ⟨hlo, rfl, rfl⟩⟩
    show (1 - changeover w p) • (!₂[l.pointLeg j h, h, Layout.lift h] : Space) +
      changeover w p • !₂[2 * l.centre - l.pointLeg j h, h, Layout.depth] = _
    rw [changeover_of_le hw hp]
    simp
  rcases le_or_gt w p with hp' | hp'
  · refine ⟨_, h, _, ?_, archHeight_le, .inr (.inl ⟨?_, rfl, rfl⟩)⟩
    · show (1 - changeover w p) • (!₂[l.pointLeg j h, h, Layout.lift h] : Space) +
      changeover w p • !₂[2 * l.centre - l.pointLeg j h, h, Layout.depth] = _
      rw [changeover_of_ge hw hp']
      simp
    · have h1 : p ≤ √(H - Layout.lowerTop true) := by
        have := (strictMono_archParam (a := Layout.lowerTop false) (H := H)
          (b := Layout.lowerTop true) (by linarith [(Layout.lowerTop_mem true).2])).monotone ht.2
        simpa [archParam_one] using this
      have h2 := (Real.le_sqrt (by linarith)
        (by linarith [(Layout.lowerTop_mem true).2] : 0 ≤ H - Layout.lowerTop true)).1 h1
      have h3 : Layout.lowerTop true = -(3 / 4) := rfl
      show -(3 / 4) ≤ H - p ^ 2
      linarith
  · have hclose : H - w ^ 2 < h := by
      have := sq_lt_sq' hp hp'
      show H - w ^ 2 < H - p ^ 2
      linarith
    have hw2 : w ^ 2 ≤ 1 / 16 := Layout.pointSpot_sq_le
    refine ⟨(1 - changeover w p) * l.pointTrack j +
        changeover w p * (2 * l.centre - l.pointTrack j), h, Layout.depth, ?_, archHeight_le,
      .inr (.inr ⟨hclose, rfl, ?_⟩)⟩
    · show (1 - changeover w p) • (!₂[l.pointLeg j h, h, Layout.lift h] : Space) +
      changeover w p • !₂[2 * l.centre - l.pointLeg j h, h, Layout.depth] = _
      rw [l.pointLeg_of_ge (by linarith : -(3 / 10) ≤ h), Layout.lift_of_ge (by linarith)]
      ext k
      fin_cases k <;> simp <;> ring
    · have := changeover_nonneg w p
      have := changeover_le_one w p
      have := (l.pointTrack_mem j.2).2
      have : (4 : ℝ) ≤ l.centre := by
        unfold Layout.centre
        linarith [(l.genus.cast_nonneg : (0 : ℝ) ≤ l.genus)]
      constructor <;> nlinarith

end Canon.JohnsonModel

end
