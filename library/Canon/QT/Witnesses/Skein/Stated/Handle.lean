import Canon.Skein.Stated.Handle
import Mathlib.Topology.Instances.AddCircle.Real

noncomputable section

open Set unitInterval Topology
open scoped Manifold

namespace QT.Witnesses.Skein.Stated.Handle

/-- The boundary loop of the source square, anticlockwise from `(7/8, 0)`. -/
def srcLoop (p : ℝ) : ℝ × ℝ :=
  (max (max (min (min (7 / 8 + p) 1) (17 / 8 - p)) 0) (p - 25 / 8),
    max 0 (min (min (p - 1 / 8) 1) (25 / 8 - p)))

/-- The boundary loop of the target square, anticlockwise from `(0, 0)`. -/
def tgtLoop (p : ℝ) : ℝ × ℝ :=
  (max 0 (min (min (4 * p / 13) 1) (15 - 4 * p)),
    max 0 (min (min (4 * p - 13) 1) (16 - 4 * p)))

/-- The point at parameter `l` on the segment from the centre `(½, ½)` to `b`. -/
def fan (b : ℝ × ℝ) (l : ℝ) : ℝ × ℝ := (1 / 2 + l * (b.1 - 1 / 2), 1 / 2 + l * (b.2 - 1 / 2))

/-- The sup-distance from the centre `(½, ½)`. -/
def gauge (v : ℝ × ℝ) : ℝ := max |v.1 - 1 / 2| |v.2 - 1 / 2|

/-- `b` lies on the boundary of `[0, 1]²`. -/
def OnBd (b : ℝ × ℝ) : Prop :=
  (0 ≤ b.1 ∧ b.1 ≤ 1 ∧ 0 ≤ b.2 ∧ b.2 ≤ 1) ∧ (b.1 = 0 ∨ b.1 = 1 ∨ b.2 = 0 ∨ b.2 = 1)

theorem srcLoop_eq₁ {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1 / 8) : srcLoop p = (7 / 8 + p, 0) := by
  refine Prod.ext ?_ ?_ <;>
    (simp only [srcLoop, max_def, min_def]; split_ifs <;> linarith)

theorem srcLoop_eq₂ {p : ℝ} (h0 : 1 / 8 ≤ p) (h1 : p ≤ 9 / 8) : srcLoop p = (1, p - 1 / 8) := by
  refine Prod.ext ?_ ?_ <;>
    (simp only [srcLoop, max_def, min_def]; split_ifs <;> linarith)

theorem srcLoop_eq₃ {p : ℝ} (h0 : 9 / 8 ≤ p) (h1 : p ≤ 17 / 8) : srcLoop p = (17 / 8 - p, 1) := by
  refine Prod.ext ?_ ?_ <;>
    (simp only [srcLoop, max_def, min_def]; split_ifs <;> linarith)

theorem srcLoop_eq₄ {p : ℝ} (h0 : 17 / 8 ≤ p) (h1 : p ≤ 25 / 8) :
    srcLoop p = (0, 25 / 8 - p) := by
  refine Prod.ext ?_ ?_ <;>
    (simp only [srcLoop, max_def, min_def]; split_ifs <;> linarith)

theorem srcLoop_eq₅ {p : ℝ} (h0 : 25 / 8 ≤ p) (h1 : p ≤ 4) : srcLoop p = (p - 25 / 8, 0) := by
  refine Prod.ext ?_ ?_ <;>
    (simp only [srcLoop, max_def, min_def]; split_ifs <;> linarith)

theorem tgtLoop_eq₁ {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 13 / 4) : tgtLoop p = (4 * p / 13, 0) := by
  simp only [tgtLoop, Prod.mk.injEq, max_def, min_def]; split_ifs <;> constructor <;> linarith

theorem tgtLoop_eq₂ {p : ℝ} (h0 : 13 / 4 ≤ p) (h1 : p ≤ 7 / 2) : tgtLoop p = (1, 4 * p - 13) := by
  simp only [tgtLoop, Prod.mk.injEq, max_def, min_def]; split_ifs <;> constructor <;> linarith

theorem tgtLoop_eq₃ {p : ℝ} (h0 : 7 / 2 ≤ p) (h1 : p ≤ 15 / 4) : tgtLoop p = (15 - 4 * p, 1) := by
  simp only [tgtLoop, Prod.mk.injEq, max_def, min_def]; split_ifs <;> constructor <;> linarith

theorem tgtLoop_eq₄ {p : ℝ} (h0 : 15 / 4 ≤ p) (h1 : p ≤ 4) : tgtLoop p = (0, 16 - 4 * p) := by
  simp only [tgtLoop, Prod.mk.injEq, max_def, min_def]; split_ifs <;> constructor <;> linarith

/-- The source loop parametrises the boundary of the square, once. -/
theorem srcLoop_spec {p : ℝ} (h0 : 0 ≤ p) (h4 : p ≤ 4) :
    OnBd (srcLoop p) ∧ ∀ p', 0 ≤ p' → p' ≤ 4 → srcLoop p = srcLoop p' →
      p = p' ∨ (p = 0 ∧ p' = 4) ∨ (p = 4 ∧ p' = 0) := by
  have key : ∀ q, 0 ≤ q → q ≤ 4 → ∃ x y, srcLoop q = (x, y) ∧
      ((q ≤ 1 / 8 ∧ x = 7 / 8 + q ∧ y = 0) ∨ (1 / 8 ≤ q ∧ q ≤ 9 / 8 ∧ x = 1 ∧ y = q - 1 / 8) ∨
        (9 / 8 ≤ q ∧ q ≤ 17 / 8 ∧ x = 17 / 8 - q ∧ y = 1) ∨
        (17 / 8 ≤ q ∧ q ≤ 25 / 8 ∧ x = 0 ∧ y = 25 / 8 - q) ∨
        (25 / 8 ≤ q ∧ x = q - 25 / 8 ∧ y = 0)) := by
    intro q h0 h4
    rcases le_total q (1 / 8) with h1 | h1
    · exact ⟨_, _, srcLoop_eq₁ h0 h1, Or.inl ⟨h1, rfl, rfl⟩⟩
    rcases le_total q (9 / 8) with h2 | h2
    · exact ⟨_, _, srcLoop_eq₂ h1 h2, Or.inr (Or.inl ⟨h1, h2, rfl, rfl⟩)⟩
    rcases le_total q (17 / 8) with h3 | h3
    · exact ⟨_, _, srcLoop_eq₃ h2 h3, Or.inr (Or.inr (Or.inl ⟨h2, h3, rfl, rfl⟩))⟩
    rcases le_total q (25 / 8) with h5 | h5
    · exact ⟨_, _, srcLoop_eq₄ h3 h5, Or.inr (Or.inr (Or.inr (Or.inl ⟨h3, h5, rfl, rfl⟩)))⟩
    · exact ⟨_, _, srcLoop_eq₅ h5 h4, Or.inr (Or.inr (Or.inr (Or.inr ⟨h5, rfl, rfl⟩)))⟩
  obtain ⟨x, y, hxy, hc⟩ := key p h0 h4
  refine ⟨?_, fun p' h0' h4' he => ?_⟩
  · rw [hxy]
    rcases hc with ⟨_, rfl, rfl⟩ | ⟨_, _, rfl, rfl⟩ | ⟨_, _, rfl, rfl⟩ | ⟨_, _, rfl, rfl⟩ |
        ⟨_, rfl, rfl⟩ <;>
      refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩ <;> simp <;> linarith
  · obtain ⟨x', y', hxy', hc'⟩ := key p' h0' h4'
    rw [hxy, hxy', Prod.mk.injEq] at he
    obtain ⟨e1, e2⟩ := he
    rcases hc with ⟨_, rfl, rfl⟩ | ⟨_, _, rfl, rfl⟩ | ⟨_, _, rfl, rfl⟩ | ⟨_, _, rfl, rfl⟩ |
        ⟨_, rfl, rfl⟩ <;>
      rcases hc' with ⟨_, rfl, rfl⟩ | ⟨_, _, rfl, rfl⟩ | ⟨_, _, rfl, rfl⟩ | ⟨_, _, rfl, rfl⟩ |
        ⟨_, rfl, rfl⟩ <;>
      first
      | (left; linarith)
      | (right; left; constructor <;> linarith)
      | (right; right; constructor <;> linarith)

/-- The target loop parametrises the boundary of the square, once. -/
theorem tgtLoop_spec {p : ℝ} (h0 : 0 ≤ p) (h4 : p ≤ 4) :
    OnBd (tgtLoop p) ∧ ∀ p', 0 ≤ p' → p' ≤ 4 → tgtLoop p = tgtLoop p' →
      p = p' ∨ (p = 0 ∧ p' = 4) ∨ (p = 4 ∧ p' = 0) := by
  have key : ∀ q, 0 ≤ q → q ≤ 4 → ∃ x y, tgtLoop q = (x, y) ∧
      ((q ≤ 13 / 4 ∧ x = 4 * q / 13 ∧ y = 0) ∨ (13 / 4 ≤ q ∧ q ≤ 7 / 2 ∧ x = 1 ∧ y = 4 * q - 13) ∨
        (7 / 2 ≤ q ∧ q ≤ 15 / 4 ∧ x = 15 - 4 * q ∧ y = 1) ∨
        (15 / 4 ≤ q ∧ x = 0 ∧ y = 16 - 4 * q)) := by
    intro q h0 h4
    rcases le_total q (13 / 4) with h1 | h1
    · exact ⟨_, _, tgtLoop_eq₁ h0 h1, Or.inl ⟨h1, rfl, rfl⟩⟩
    rcases le_total q (7 / 2) with h2 | h2
    · exact ⟨_, _, tgtLoop_eq₂ h1 h2, Or.inr (Or.inl ⟨h1, h2, rfl, rfl⟩)⟩
    rcases le_total q (15 / 4) with h3 | h3
    · exact ⟨_, _, tgtLoop_eq₃ h2 h3, Or.inr (Or.inr (Or.inl ⟨h2, h3, rfl, rfl⟩))⟩
    · exact ⟨_, _, tgtLoop_eq₄ h3 h4, Or.inr (Or.inr (Or.inr ⟨h3, rfl, rfl⟩))⟩
  obtain ⟨x, y, hxy, hc⟩ := key p h0 h4
  refine ⟨?_, fun p' h0' h4' he => ?_⟩
  · rw [hxy]
    rcases hc with ⟨_, rfl, rfl⟩ | ⟨_, _, rfl, rfl⟩ | ⟨_, _, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ <;>
      refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩ <;> simp <;> linarith
  · obtain ⟨x', y', hxy', hc'⟩ := key p' h0' h4'
    rw [hxy, hxy', Prod.mk.injEq] at he
    obtain ⟨e1, e2⟩ := he
    rcases hc with ⟨_, rfl, rfl⟩ | ⟨_, _, rfl, rfl⟩ | ⟨_, _, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ <;>
      rcases hc' with ⟨_, rfl, rfl⟩ | ⟨_, _, rfl, rfl⟩ | ⟨_, _, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ <;>
      first
      | (left; linarith)
      | (right; left; constructor <;> linarith)
      | (right; right; constructor <;> linarith)

/-- Every boundary point is on the source loop. -/
theorem exists_srcLoop {b : ℝ × ℝ} (hb : OnBd b) : ∃ p, 0 ≤ p ∧ p ≤ 4 ∧ srcLoop p = b := by
  obtain ⟨x, y⟩ := b
  obtain ⟨⟨h1, h2, h3, h4⟩, h | h | h | h⟩ := hb <;> dsimp only at *
  · exact ⟨25 / 8 - y, by linarith, by linarith, by
      rw [srcLoop_eq₄ (by linarith) (by linarith), h]; ext <;> simp⟩
  · exact ⟨y + 1 / 8, by linarith, by linarith, by
      rw [srcLoop_eq₂ (by linarith) (by linarith), h]; ext <;> simp⟩
  · rcases le_total (7 / 8) x with hx | hx
    · exact ⟨x - 7 / 8, by linarith, by linarith, by
        rw [srcLoop_eq₁ (by linarith) (by linarith), h]; ext <;> simp⟩
    · exact ⟨x + 25 / 8, by linarith, by linarith, by
        rw [srcLoop_eq₅ (by linarith) (by linarith), h]; ext <;> simp⟩
  · exact ⟨17 / 8 - x, by linarith, by linarith, by
      rw [srcLoop_eq₃ (by linarith) (by linarith), h]; ext <;> simp⟩

/-- Every boundary point is on the target loop. -/
theorem exists_tgtLoop {b : ℝ × ℝ} (hb : OnBd b) : ∃ p, 0 ≤ p ∧ p ≤ 4 ∧ tgtLoop p = b := by
  obtain ⟨x, y⟩ := b
  obtain ⟨⟨h1, h2, h3, h4⟩, h | h | h | h⟩ := hb <;> dsimp only at *
  · exact ⟨(16 - y) / 4, by linarith, by linarith, by
      rw [tgtLoop_eq₄ (by linarith) (by linarith), h]; ext <;> simp; ring⟩
  · exact ⟨(13 + y) / 4, by linarith, by linarith, by
      rw [tgtLoop_eq₂ (by linarith) (by linarith), h]; ext <;> simp; ring⟩
  · exact ⟨13 * x / 4, by linarith, by linarith, by
      rw [tgtLoop_eq₁ (by linarith) (by linarith), h]; ext <;> simp; ring⟩
  · exact ⟨(15 - x) / 4, by linarith, by linarith, by
      rw [tgtLoop_eq₃ (by linarith) (by linarith), h]; ext <;> simp; ring⟩

theorem gauge_fan (b : ℝ × ℝ) {l : ℝ} (hl : 0 ≤ l) : gauge (fan b l) = l * gauge b := by
  simp only [gauge, fan, add_sub_cancel_left, abs_mul, abs_of_nonneg hl, mul_max_of_nonneg _ _ hl]

theorem gauge_of_onBd {b : ℝ × ℝ} (hb : OnBd b) : gauge b = 1 / 2 := by
  obtain ⟨⟨h1, h2, h3, h4⟩, h⟩ := hb
  have a1 : |b.1 - 1 / 2| ≤ 1 / 2 := abs_le.2 ⟨by linarith, by linarith⟩
  have a2 : |b.2 - 1 / 2| ≤ 1 / 2 := abs_le.2 ⟨by linarith, by linarith⟩
  rcases h with h | h | h | h <;> simp only [gauge, h] <;> norm_num <;> assumption

/-- The fan over the boundary is injective off the centre. -/
theorem fan_inj {b b' : ℝ × ℝ} (hb : OnBd b) (hb' : OnBd b') {l l' : ℝ} (hl : 0 ≤ l)
    (hl' : 0 ≤ l') (h : fan b l = fan b' l') : l = l' ∧ (l = 0 ∨ b = b') := by
  have hg := congrArg gauge h
  rw [gauge_fan _ hl, gauge_fan _ hl', gauge_of_onBd hb, gauge_of_onBd hb'] at hg
  have hll : l = l' := by linarith
  subst hll
  refine ⟨rfl, or_iff_not_imp_left.2 fun h0 => ?_⟩
  simp only [fan, Prod.mk.injEq, add_right_inj] at h
  exact Prod.ext (by linarith [mul_left_cancel₀ h0 h.1]) (by linarith [mul_left_cancel₀ h0 h.2])

theorem fan_zero (b : ℝ × ℝ) : fan b 0 = (1 / 2, 1 / 2) := by simp [fan]

theorem fan_one (b : ℝ × ℝ) : fan b 1 = b := by ext <;> simp [fan]

theorem fan_mem {b : ℝ × ℝ} (hb : OnBd b) {l : ℝ} (hl0 : 0 ≤ l) (hl1 : l ≤ 1) :
    (0 ≤ (fan b l).1 ∧ (fan b l).1 ≤ 1) ∧ 0 ≤ (fan b l).2 ∧ (fan b l).2 ≤ 1 := by
  obtain ⟨⟨h1, h2, h3, h4⟩, -⟩ := hb
  simp only [fan]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;>
    nlinarith [mul_nonneg hl0 h1, mul_nonneg hl0 h3, mul_le_mul_of_nonneg_left h2 hl0,
      mul_le_mul_of_nonneg_left h4 hl0]

/-- Every point of the square is on the fan. -/
theorem exists_fan {w : ℝ × ℝ} (h1 : 0 ≤ w.1) (h2 : w.1 ≤ 1) (h3 : 0 ≤ w.2) (h4 : w.2 ≤ 1) :
    ∃ l, 0 ≤ l ∧ l ≤ 1 ∧ ∃ b, OnBd b ∧ fan b l = w := by
  set n := gauge w with hn
  have a1 : |w.1 - 1 / 2| ≤ 1 / 2 := abs_le.2 ⟨by linarith, by linarith⟩
  have a2 : |w.2 - 1 / 2| ≤ 1 / 2 := abs_le.2 ⟨by linarith, by linarith⟩
  have hn1 : |w.1 - 1 / 2| ≤ n := le_max_left _ _
  have hn2 : |w.2 - 1 / 2| ≤ n := le_max_right _ _
  have hnle : n ≤ 1 / 2 := max_le a1 a2
  rcases (abs_nonneg (w.1 - 1 / 2)).trans hn1 |>.eq_or_lt with h0 | h0
  · refine ⟨0, le_rfl, zero_le_one, (0, 0), ⟨⟨le_rfl, zero_le_one, le_rfl, zero_le_one⟩,
      Or.inl rfl⟩, ?_⟩
    rw [← h0] at hn1 hn2
    have e1 := abs_nonpos_iff.1 hn1
    have e2 := abs_nonpos_iff.1 hn2
    rw [fan_zero]; ext <;> simp <;> linarith
  set b : ℝ × ℝ := (1 / 2 + (w.1 - 1 / 2) / (2 * n), 1 / 2 + (w.2 - 1 / 2) / (2 * n))
  have hpos : 0 < 2 * n := by linarith
  have c1 : |(w.1 - 1 / 2) / (2 * n)| ≤ 1 / 2 := by
    rw [abs_div, abs_of_pos hpos, div_le_iff₀ hpos]; linarith
  have c2 : |(w.2 - 1 / 2) / (2 * n)| ≤ 1 / 2 := by
    rw [abs_div, abs_of_pos hpos, div_le_iff₀ hpos]; linarith
  obtain ⟨c1l, c1r⟩ := abs_le.1 c1
  obtain ⟨c2l, c2r⟩ := abs_le.1 c2
  refine ⟨2 * n, hpos.le, by linarith, b, ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩, ?_⟩
  · simp only [b]; linarith
  · simp only [b]; linarith
  · simp only [b]; linarith
  · simp only [b]; linarith
  · have hmax : n = |w.1 - 1 / 2| ∨ n = |w.2 - 1 / 2| := by
      rcases le_total |w.1 - 1 / 2| |w.2 - 1 / 2| with h | h
      · exact Or.inr (max_eq_right h)
      · exact Or.inl (max_eq_left h)
    have key : ∀ u : ℝ, n = |u| → 1 / 2 + u / (2 * n) = 0 ∨ 1 / 2 + u / (2 * n) = 1 := by
      intro u hu
      rcases abs_choice u with h | h <;> rw [h] at hu
      · right; rw [← hu]; field_simp; ring
      · left; rw [show u = -n by linarith]; field_simp; ring
    rcases hmax with h | h
    · rcases key _ h with h' | h'
      · exact Or.inl h'
      · exact Or.inr (Or.inl h')
    · rcases key _ h with h' | h'
      · exact Or.inr (Or.inr (Or.inl h'))
      · exact Or.inr (Or.inr (Or.inr h'))
  · simp only [fan, b]
    ext <;> simp <;> field_simp <;> ring

/-- The left end `1` or `1/2` of a chart window `(a, a + 1)` on the unit circle. -/
noncomputable def torusWindow (b : Bool) : ℝ := if b then 1 / 2 else 1

/-- Chart windows start at `1/2` or later. -/
theorem half_le_torusWindow (b : Bool) : 1 / 2 ≤ torusWindow b := by
  cases b <;> norm_num [torusWindow]
/-- The window used at a point of the circle (avoiding the point `1 = 0`). -/
noncomputable def torusPick (t : UnitAddCircle) : Bool := by
  classical exact decide (t = ((1 : ℝ) : UnitAddCircle))

/-- A point of the circle avoids the end of its chosen window. -/
theorem ne_torusWindow_torusPick (t : UnitAddCircle) :
    t ≠ ((torusWindow (torusPick t) : ℝ) : UnitAddCircle) := by
  classical
  by_cases h : t = ((1 : ℝ) : UnitAddCircle)
  · have hp : torusPick t = true := by simp [torusPick, h]
    rw [hp, h, torusWindow, if_pos rfl]
    intro h'
    have := (AddCircle.coe_eq_coe_iff_of_mem_Ico (p := (1 : ℝ)) (a := 1 / 2)
      (x := 1) (y := 1 / 2) (by norm_num) (by norm_num)).1 h'
    norm_num at this
  · have hp : torusPick t = false := by simp [torusPick, h]
    rw [hp, torusWindow, if_neg Bool.false_ne_true]
    exact h

/-- The annulus `S¹ × [0, 1]`. -/
abbrev Annulus : Type := UnitAddCircle × Icc (0 : ℝ) 1

/-- The sign of an end chart (`1` at `t = 0`, `-1` at `t = 1`). -/
def annSign (e : Bool) : ℝ := if e then -1 else 1

/-- The end of the annulus read by an end chart. -/
def annEnd (e : Bool) : ℝ := if e then 1 else 0

/-- An end chart squares its sign away. -/
theorem annSign_mul_self (e : Bool) : annSign e * annSign e = 1 := by
  cases e <;> norm_num [annSign]

/-- An end chart lands in the half-plane. -/
theorem annSign_mul_nonneg (e : Bool) (t : Icc (0 : ℝ) 1) :
    0 ≤ annSign e * ((t : ℝ) - annEnd e) := by
  obtain ⟨t, h0, h1⟩ := t
  cases e <;> simp [annSign, annEnd] <;> linarith

/-- An end chart is inverted inside `[0, 1]`. -/
theorem annEnd_add_mem (e : Bool) {u : ℝ} (h0 : 0 ≤ u) (h1 : u < 1) :
    annEnd e + annSign e * u ∈ Icc (0 : ℝ) 1 := by
  cases e <;> simp [annSign, annEnd] <;> constructor <;> linarith

/-- The circle coordinate on the window `(a, a + 1)`. -/
noncomputable def circ (a : ℝ) (θ : UnitAddCircle) : ℝ :=
  (AddCircle.openPartialHomeomorphCoe (1 : ℝ) a).symm θ

/-- The circle coordinate lies in its window. -/
theorem circ_mem {a : ℝ} {θ : UnitAddCircle} (h : θ ≠ (a : UnitAddCircle)) :
    circ a θ ∈ Ioo a (a + 1) :=
  (AddCircle.openPartialHomeomorphCoe (1 : ℝ) a).map_target (x := θ) h

/-- The circle coordinate is a section of the projection. -/
theorem coe_circ {a : ℝ} {θ : UnitAddCircle} (h : θ ≠ (a : UnitAddCircle)) :
    ((circ a θ : ℝ) : UnitAddCircle) = θ :=
  (AddCircle.openPartialHomeomorphCoe (1 : ℝ) a).right_inv (x := θ) h

/-- The circle coordinate of a point of the window. -/
theorem circ_coe {a v : ℝ} (h : v ∈ Ioo a (a + 1)) : circ a (v : UnitAddCircle) = v :=
  (AddCircle.openPartialHomeomorphCoe (1 : ℝ) a).left_inv (x := v) h

/-- A point of the window avoids its end. -/
theorem coe_ne_of_mem {a v : ℝ} (h : v ∈ Ioo a (a + 1)) :
    (v : UnitAddCircle) ≠ (a : UnitAddCircle) :=
  (AddCircle.openPartialHomeomorphCoe (1 : ℝ) a).map_source (x := v) h

/-- The end chart of the annulus on the circle window `c.1`, at the end `c.2`; both
coordinates carry the sign of the end, so every chart change is `±1`, of determinant `1`. -/
noncomputable def annulusChart (c : Bool × Bool) :
    OpenPartialHomeomorph Annulus (EuclideanHalfSpace 2) where
  toFun p := ⟨WithLp.toLp 2 ![annSign c.2 * ((p.2 : ℝ) - annEnd c.2),
    annSign c.2 * circ (torusWindow c.1) p.1], by simpa using annSign_mul_nonneg c.2 p.2⟩
  invFun x := (((annSign c.2 * x.1 1 : ℝ) : UnitAddCircle),
    projIcc 0 1 zero_le_one (annEnd c.2 + annSign c.2 * x.1 0))
  source := {p | p.1 ≠ ((torusWindow c.1 : ℝ) : UnitAddCircle) ∧
    annSign c.2 * ((p.2 : ℝ) - annEnd c.2) < 1}
  target := {x | x.1 0 < 1 ∧ annSign c.2 * x.1 1 ∈ Ioo (torusWindow c.1) (torusWindow c.1 + 1)}
  map_source' p hp := by
    refine ⟨by simpa using hp.2, ?_⟩
    simpa [← mul_assoc, annSign_mul_self] using circ_mem hp.1
  map_target' x hx := by
    have h0 : (0 : ℝ) ≤ x.1 0 := x.2
    refine ⟨coe_ne_of_mem hx.2, ?_⟩
    rw [projIcc_of_mem _ (annEnd_add_mem c.2 h0 hx.1)]
    simpa [← mul_assoc, annSign_mul_self] using hx.1
  left_inv' p hp := by
    obtain ⟨θ, t⟩ := p
    obtain ⟨h1, -⟩ := hp
    refine Prod.ext ?_ ?_
    · simpa [← mul_assoc, annSign_mul_self] using coe_circ h1
    · have e : annEnd c.2 + annSign c.2 * (annSign c.2 * ((t : ℝ) - annEnd c.2)) = t := by
        rw [← mul_assoc, annSign_mul_self]; ring
      change projIcc 0 1 zero_le_one (annEnd c.2 + annSign c.2 *
        (annSign c.2 * ((t : ℝ) - annEnd c.2))) = t
      rw [e, projIcc_val]
  right_inv' x hx := by
    have h0 : (0 : ℝ) ≤ x.1 0 := x.2
    apply Subtype.ext
    ext i
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
      rw [projIcc_of_mem _ (annEnd_add_mem c.2 h0 hx.1)]
      simp only [add_sub_cancel_left, ← mul_assoc, annSign_mul_self, one_mul]
    · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [circ_coe hx.2, ← mul_assoc, annSign_mul_self, one_mul]
  open_source := by
    refine (isOpen_compl_singleton.preimage continuous_fst).inter ?_
    exact isOpen_lt (continuous_const.mul ((continuous_subtype_val.comp
      continuous_snd).sub continuous_const)) continuous_const
  open_target := by
    have c0 := (EuclideanSpace.proj (0 : Fin 2)).continuous.comp
      (continuous_subtype_val (p := fun x : EuclideanSpace ℝ (Fin 2) => 0 ≤ x 0))
    have c1 : Continuous fun x : EuclideanHalfSpace 2 => annSign c.2 * x.1 1 :=
      continuous_const.mul ((EuclideanSpace.proj (1 : Fin 2)).continuous.comp
        continuous_subtype_val)
    exact (isOpen_lt c0 continuous_const).inter (isOpen_Ioo.preimage c1)
  continuousOn_toFun := by
    have hc : ContinuousOn (fun p : Annulus => circ (torusWindow c.1) p.1)
        {p | p.1 ≠ ((torusWindow c.1 : ℝ) : UnitAddCircle) ∧
          annSign c.2 * ((p.2 : ℝ) - annEnd c.2) < 1} :=
      (AddCircle.openPartialHomeomorphCoe (1 : ℝ) _).continuousOn_invFun.comp
        continuous_fst.continuousOn fun p hp => hp.1
    refine Topology.IsInducing.subtypeVal.continuousOn_iff.2 ?_
    exact (PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.2 fun i => by
      fin_cases i
      · exact (continuous_const.mul ((continuous_subtype_val.comp
          continuous_snd).sub continuous_const)).continuousOn
      · exact continuousOn_const.mul hc)
  continuousOn_invFun := by
    refine Continuous.continuousOn (Continuous.prodMk ?_ ?_)
    · exact (AddCircle.continuous_mk' 1).comp (continuous_const.mul
        ((EuclideanSpace.proj (1 : Fin 2)).continuous.comp continuous_subtype_val))
    · exact continuous_projIcc.comp (continuous_const.add (continuous_const.mul
        ((EuclideanSpace.proj (0 : Fin 2)).continuous.comp continuous_subtype_val)))

/-- The end chart picked at height `t` reaches `t`. -/
theorem annPick_lt_one {t : ℝ} (_h0 : 0 ≤ t) (_h1 : t ≤ 1) :
    annSign (decide (1 / 2 < t)) * (t - annEnd (decide (1 / 2 < t))) < 1 := by
  by_cases h : 1 / 2 < t
  · rw [decide_eq_true h]; simp only [annSign, annEnd, ↓reduceIte]; linarith
  · rw [decide_eq_false h]; simp only [annSign, annEnd, Bool.false_eq_true, ↓reduceIte]; linarith

/-- The picked end chart reads the boundary as the line `x₀ = 0`. -/
theorem annPick_boundary {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    ¬ 0 < annSign (decide (1 / 2 < t)) * (t - annEnd (decide (1 / 2 < t))) ↔ t = 0 ∨ t = 1 := by
  by_cases h : 1 / 2 < t
  · rw [decide_eq_true h]; simp only [annSign, annEnd, ↓reduceIte]
    constructor
    · intro h'; right; by_contra h''; exact h' (by have := lt_of_le_of_ne h1 h''; linarith)
    · rintro (h' | h') <;> (subst h'; norm_num at *)
  · rw [decide_eq_false h]; simp only [annSign, annEnd, Bool.false_eq_true, ↓reduceIte]
    constructor
    · intro h'; left; by_contra h''; exact h' (by have := lt_of_le_of_ne h0 (Ne.symm h''); linarith)
    · rintro (h' | h') <;> (subst h'; norm_num at *)

/-- The chart used at a point of the annulus. -/
noncomputable def annPick (p : Annulus) : Bool × Bool :=
  (torusPick p.1, decide (1 / 2 < (p.2 : ℝ)))

/-- A point lies in the source of its chart. -/
theorem mem_annulusChart_source (p : Annulus) : p ∈ (annulusChart (annPick p)).source :=
  ⟨ne_torusWindow_torusPick _, annPick_lt_one p.2.2.1 p.2.2.2⟩

/-- The annulus as a surface charted on the half-plane. -/
noncomputable instance : ChartedSpace (EuclideanHalfSpace 2) Annulus where
  atlas := Set.range annulusChart
  chartAt p := annulusChart (annPick p)
  mem_chart_source := mem_annulusChart_source
  chart_mem_atlas _ := ⟨_, rfl⟩

/-- The boundary of the annulus is its two circles `t = 0`, `t = 1`. -/
theorem mem_boundary_annulus (p : Annulus) :
    p ∈ (𝓡∂ 2).boundary Annulus ↔ (p.2 : ℝ) = 0 ∨ (p.2 : ℝ) = 1 := by
  rw [← ModelWithCorners.compl_interior, mem_compl_iff]
  change ¬ extChartAt (𝓡∂ 2) p p ∈ interior (range (𝓡∂ 2)) ↔ _
  rw [interior_range_modelWithCornersEuclideanHalfSpace]
  change ¬ 0 < annSign (decide (1 / 2 < (p.2 : ℝ))) *
    ((p.2 : ℝ) - annEnd (decide (1 / 2 < (p.2 : ℝ)))) ↔ _
  exact annPick_boundary p.2.2.1 p.2.2.2

/-- A circle coordinate is determined on a window of length one. -/
theorem ang_inj {a b c : ℝ} (ha : a ∈ Ico c (c + 1)) (hb : b ∈ Ico c (c + 1))
    (h : (a : UnitAddCircle) = (b : UnitAddCircle)) : a = b :=
  (AddCircle.coe_eq_coe_iff_of_mem_Ico (p := (1 : ℝ)) ha hb).1 h

/-- The level `r = 1` of the annulus. -/
def topLevel : Icc (0 : ℝ) 1 := ⟨1, zero_le_one, le_rfl⟩

/-- The marked edge `t ↦ (3/8 - t/4, 1)` on the boundary circle `r = 1`. -/
def markedEdge : C(I, Annulus) :=
  ⟨fun t => (((3 / 8 - (t : ℝ) / 4 : ℝ) : UnitAddCircle), topLevel),
    ((AddCircle.continuous_mk' 1).comp
      (continuous_const.sub (continuous_subtype_val.div_const 4))).prodMk continuous_const⟩

/-- The annulus `S¹ × [0, 1]`, charted on the half-plane, with one marked edge on its boundary
circle `r = 1`. -/
def markedAnnulus : ArcMarkedSurface (𝓡∂ 2) Annulus where
  Edge := Unit
  edge _ := markedEdge
  injective := by
    rintro ⟨⟨⟩, s⟩ ⟨⟨⟩, t⟩ h
    have h1 : (((3 / 8 - (s : ℝ) / 4 : ℝ)) : UnitAddCircle) = ((3 / 8 - (t : ℝ) / 4 : ℝ)) :=
      congrArg Prod.fst h
    have := ang_inj (c := 0) ⟨by linarith [s.2.2], by linarith [s.2.1]⟩
      ⟨by linarith [t.2.2], by linarith [t.2.1]⟩ h1
    exact Prod.ext rfl (Subtype.ext (by linarith))
  edge_mem _ _ := (mem_boundary_annulus _).2 (Or.inr rfl)
  finrank_eq := finrank_euclideanSpace_fin
  compactSpace := inferInstance
  t2Space := inferInstance

@[fun_prop]
theorem continuous_srcLoop : Continuous srcLoop := by unfold srcLoop; fun_prop

@[fun_prop]
theorem continuous_tgtLoop : Continuous tgtLoop := by unfold tgtLoop; fun_prop

/-- Fan coordinates `(l, p)`: radius and boundary parameter. -/
abbrev FanCoord : Type := I × Icc (0 : ℝ) 4

/-- The fan parametrisation of the source square. -/
def srcFan (k : FanCoord) : ℝ × ℝ := fan (srcLoop k.2) k.1

/-- The fan parametrisation of the target square. -/
def tgtFan (k : FanCoord) : ℝ × ℝ := fan (tgtLoop k.2) k.1

theorem continuous_srcFan : Continuous srcFan := by unfold srcFan fan; fun_prop

theorem continuous_tgtFan : Continuous tgtFan := by unfold tgtFan fan; fun_prop

theorem srcFan_mem (k : FanCoord) :
    (0 ≤ (srcFan k).1 ∧ (srcFan k).1 ≤ 1) ∧ 0 ≤ (srcFan k).2 ∧ (srcFan k).2 ≤ 1 :=
  fan_mem (srcLoop_spec k.2.2.1 k.2.2.2).1 k.1.2.1 k.1.2.2

theorem tgtFan_mem (k : FanCoord) :
    (0 ≤ (tgtFan k).1 ∧ (tgtFan k).1 ≤ 1) ∧ 0 ≤ (tgtFan k).2 ∧ (tgtFan k).2 ≤ 1 :=
  fan_mem (tgtLoop_spec k.2.2.1 k.2.2.2).1 k.1.2.1 k.1.2.2

/-- The fan parametrisation of the source square, as a map onto `I × I`. -/
def srcQ (k : FanCoord) : I × I :=
  (⟨(srcFan k).1, (srcFan_mem k).1⟩, ⟨(srcFan k).2, (srcFan_mem k).2⟩)

theorem continuous_srcQ : Continuous srcQ :=
  (continuous_srcFan.fst.subtype_mk _).prodMk (continuous_srcFan.snd.subtype_mk _)

theorem fan_loop_eq_iff {L : ℝ → ℝ × ℝ} (hL : ∀ p, 0 ≤ p → p ≤ 4 → OnBd (L p) ∧
      ∀ p', 0 ≤ p' → p' ≤ 4 → L p = L p' → p = p' ∨ (p = 0 ∧ p' = 4) ∨ (p = 4 ∧ p' = 0))
    (hL04 : L 0 = L 4) (k k' : FanCoord) :
    fan (L k.2) k.1 = fan (L k'.2) k'.1 ↔ (k.1 : ℝ) = k'.1 ∧ ((k.1 : ℝ) = 0 ∨
      (k.2 : ℝ) = k'.2 ∨ ((k.2 : ℝ) = 0 ∧ (k'.2 : ℝ) = 4) ∨ ((k.2 : ℝ) = 4 ∧ (k'.2 : ℝ) = 0)) := by
  constructor
  · intro h
    obtain ⟨hl, h'⟩ := fan_inj (hL _ k.2.2.1 k.2.2.2).1 (hL _ k'.2.2.1 k'.2.2.2).1 k.1.2.1
      k'.1.2.1 h
    refine ⟨hl, ?_⟩
    rcases h' with h' | h'
    · exact Or.inl h'
    · exact Or.inr ((hL _ k.2.2.1 k.2.2.2).2 _ k'.2.2.1 k'.2.2.2 h')
  · rintro ⟨hl, h | h | ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · rw [← hl, h, fan_zero, fan_zero]
    · rw [hl, h]
    · rw [hl, h1, h2, hL04]
    · rw [hl, h1, h2, hL04]

theorem srcLoop_zero_four : srcLoop 0 = srcLoop 4 := by
  rw [srcLoop_eq₁ le_rfl (by norm_num), srcLoop_eq₅ (by norm_num) le_rfl]; norm_num

theorem tgtLoop_zero_four : tgtLoop 0 = tgtLoop 4 := by
  rw [tgtLoop_eq₁ le_rfl (by norm_num), tgtLoop_eq₄ (by norm_num) le_rfl]; norm_num

/-- The two fans have the same fibres. -/
theorem srcQ_eq_iff (k k' : FanCoord) : srcQ k = srcQ k' ↔ tgtFan k = tgtFan k' := by
  have e : srcQ k = srcQ k' ↔ srcFan k = srcFan k' := by
    simp only [srcQ, Prod.mk.injEq, Subtype.ext_iff]
    exact ⟨fun h => Prod.ext h.1 h.2, fun h => ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩⟩
  rw [e]
  exact (fan_loop_eq_iff (fun p h0 h4 => srcLoop_spec h0 h4) srcLoop_zero_four k k').trans
    (fan_loop_eq_iff (fun p h0 h4 => tgtLoop_spec h0 h4) tgtLoop_zero_four k k').symm

theorem srcQ_surjective : Function.Surjective srcQ := by
  rintro ⟨x, y⟩
  obtain ⟨l, hl0, hl1, b, hb, hw⟩ := exists_fan (w := ((x : ℝ), (y : ℝ))) x.2.1 x.2.2 y.2.1 y.2.2
  obtain ⟨p, hp0, hp4, hp⟩ := exists_srcLoop hb
  refine ⟨(⟨l, hl0, hl1⟩, ⟨p, hp0, hp4⟩), ?_⟩
  apply Prod.ext <;> apply Subtype.ext <;> simp [srcQ, srcFan, hp, hw]

theorem exists_tgtFan {w : ℝ × ℝ} (h1 : 0 ≤ w.1) (h2 : w.1 ≤ 1) (h3 : 0 ≤ w.2) (h4 : w.2 ≤ 1) :
    ∃ k, tgtFan k = w := by
  obtain ⟨l, hl0, hl1, b, hb, hw⟩ := exists_fan h1 h2 h3 h4
  obtain ⟨p, hp0, hp4, hp⟩ := exists_tgtLoop hb
  exact ⟨(⟨l, hl0, hl1⟩, ⟨p, hp0, hp4⟩), by simp [tgtFan, hp, hw]⟩

/-- The target square `[0, 1]²` placed as the half `θ ∈ [0, ½]` of the annulus. -/
def place (w : ℝ × ℝ) : Annulus := (((w.1 / 2 : ℝ) : UnitAddCircle), projIcc 0 1 zero_le_one w.2)

theorem continuous_place : Continuous place :=
  ((AddCircle.continuous_mk' 1).comp (continuous_fst.div_const 2)).prodMk
    (continuous_projIcc.comp continuous_snd)

theorem place_inj {w w' : ℝ × ℝ} (h1 : 0 ≤ w.1 ∧ w.1 ≤ 1) (h2 : 0 ≤ w.2 ∧ w.2 ≤ 1)
    (h1' : 0 ≤ w'.1 ∧ w'.1 ≤ 1) (h2' : 0 ≤ w'.2 ∧ w'.2 ≤ 1) (h : place w = place w') :
    w = w' := by
  have e1 := ang_inj (c := 0) ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
    (congrArg Prod.fst h)
  have e2 := congrArg (fun q : Annulus => (q.2 : ℝ)) h
  simp only [place, projIcc_of_mem _ h2, projIcc_of_mem _ h2'] at e2
  exact Prod.ext (by linarith) e2

/-- The 0-handle as a function, through the fan quotient `srcQ`. -/
def squareFun (z : I × I) : Annulus := place (tgtFan (Function.surjInv srcQ_surjective z))

theorem squareFun_srcQ (k : FanCoord) : squareFun (srcQ k) = place (tgtFan k) := by
  rw [squareFun, (srcQ_eq_iff _ _).1 (Function.surjInv_eq srcQ_surjective (srcQ k))]

theorem continuous_squareFun : Continuous squareFun := by
  rw [(Topology.IsQuotientMap.of_surjective_continuous srcQ_surjective
    continuous_srcQ).continuous_iff]
  have : squareFun ∘ srcQ = place ∘ tgtFan := funext squareFun_srcQ
  rw [this]
  exact continuous_place.comp continuous_tgtFan

/-- The 0-handle. -/
def squareHandle : C(I × I, Annulus) := ⟨squareFun, continuous_squareFun⟩

theorem squareHandle_injective : Function.Injective squareHandle := by
  intro z z' h
  obtain ⟨k, rfl⟩ := srcQ_surjective z
  obtain ⟨k', rfl⟩ := srcQ_surjective z'
  change squareFun (srcQ k) = squareFun (srcQ k') at h
  rw [squareFun_srcQ, squareFun_srcQ] at h
  exact (srcQ_eq_iff k k').2 (place_inj (tgtFan_mem k).1 (tgtFan_mem k).2 (tgtFan_mem k').1
    (tgtFan_mem k').2 h)

/-- The bottom side of the square, point `x`, in fan coordinates. -/
theorem srcQ_bottom {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 7 / 8) :
    srcQ ((1 : I), ⟨x + 25 / 8, by linarith, by linarith⟩) = (projIcc 0 1 zero_le_one x, 0) := by
  apply Prod.ext <;> apply Subtype.ext <;>
    simp [srcQ, srcFan, fan_one, srcLoop_eq₅ (by linarith : 25 / 8 ≤ x + 25 / 8) (by linarith),
      projIcc_of_mem _ (⟨h0, by linarith⟩ : x ∈ Icc (0 : ℝ) 1)]

theorem squareHandle_bottom {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 7 / 8) :
    squareHandle (projIcc 0 1 zero_le_one x, 0) = place (tgtLoop (x + 25 / 8)) := by
  rw [← srcQ_bottom h0 h1]
  change squareFun _ = _
  rw [squareFun_srcQ]
  simp [tgtFan, fan_one]

theorem squareHandle_fst (z : I × I) :
    ∃ a : ℝ, 0 ≤ a ∧ a ≤ 1 / 2 ∧ (squareHandle z).1 = (a : UnitAddCircle) := by
  obtain ⟨k, rfl⟩ := srcQ_surjective z
  obtain ⟨⟨h1, h2⟩, -⟩ := tgtFan_mem k
  refine ⟨(tgtFan k).1 / 2, by linarith, by linarith, ?_⟩
  change (squareFun (srcQ k)).1 = _
  rw [squareFun_srcQ]
  rfl

/-- The 1-handle, the band `θ ∈ [½, 1]` (band coordinate `s = r`, core direction `t`). -/
def bandHandle : C(I × I, Annulus) :=
  ⟨fun x => (((1 / 2 + (x.2 : ℝ) / 2 : ℝ) : UnitAddCircle), x.1),
    ((AddCircle.continuous_mk' 1).comp (continuous_const.add
      ((continuous_subtype_val.comp continuous_snd).div_const 2))).prodMk continuous_fst⟩

theorem bandHandle_apply (x : I × I) :
    bandHandle x = (((1 / 2 + (x.2 : ℝ) / 2 : ℝ) : UnitAddCircle), x.1) := rfl

theorem bandHandle_injective : Function.Injective bandHandle := by
  rintro ⟨s, t⟩ ⟨s', t'⟩ h
  rw [bandHandle_apply, bandHandle_apply, Prod.mk.injEq] at h
  have := ang_inj (c := 1 / 2) ⟨by linarith [t.2.1], by linarith [t.2.2]⟩
    ⟨by linarith [t'.2.1], by linarith [t'.2.2]⟩ h.1
  exact Prod.ext h.2 (Subtype.ext (by dsimp only at this ⊢; linarith))

theorem attachPos_false (s : ℝ) :
    ArcMarkedSurface.handleAttachPos 0 1 0 false s = 1 / 8 + s / 4 := by
  rw [ArcMarkedSurface.handleAttachPos, if_neg (by norm_num)]
  simp only [cond_false, cond_true]; push_cast; ring

theorem attachPos_true (s : ℝ) :
    ArcMarkedSurface.handleAttachPos 0 1 0 true s = 7 / 8 - s / 4 := by
  rw [ArcMarkedSurface.handleAttachPos, if_neg (by norm_num)]
  simp only [cond_false, cond_true]; push_cast; ring

/-- Müller's handle decomposition (Figure 12) of the annulus `S¹ × [0, 1]`, `g = 0`, `h = 1`: the
0-handle is the half `θ ∈ [0, ½]` (its bottom slots `[1/8, 3/8]`, `[5/8, 7/8]` on the arcs
`θ = ½`, `θ = 0`, its bottom middle on the circle `r = 1`, the rest of its boundary on the circle
`r = 0`); the 1-handle is the band `θ ∈ [½, 1]`; the marked edge lies on the 0-handle. -/
def annulusDecomp : ArcMarkedSurface.HandleDecomposition markedAnnulus where
  g := 0
  h := 1
  zeroHandle := squareHandle
  oneHandle _ := bandHandle
  zeroHandle_injective := squareHandle_injective
  oneHandle_injective _ := bandHandle_injective
  attach k s e := by
    try dsimp only
    have hk : (k : ℕ) = 0 := by have := k.2; omega
    rw [if_neg (show ¬ ((k : ℕ) < 2 * 0) by omega), hk]
    cases e
    · rw [attachPos_false, squareHandle_bottom (by linarith [s.2.1]) (by linarith [s.2.2]),
        tgtLoop_eq₂ (by linarith [s.2.1]) (by linarith [s.2.2]), bandHandle_apply]
      refine Prod.ext ?_ (Subtype.ext ?_)
      · exact congrArg (fun u : ℝ => (u : UnitAddCircle)) (by simp)
      · show (s : ℝ) = (projIcc 0 1 zero_le_one (4 * (1 / 8 + (s : ℝ) / 4 + 25 / 8) - 13) : ℝ)
        rw [show 4 * (1 / 8 + (s : ℝ) / 4 + 25 / 8) - 13 = s by ring, projIcc_val]
    · rw [attachPos_true, squareHandle_bottom (by linarith [s.2.2]) (by linarith [s.2.1]),
        tgtLoop_eq₄ (by linarith [s.2.2]) (by linarith [s.2.1]), bandHandle_apply]
      refine Prod.ext ?_ (Subtype.ext ?_)
      · show (((1 / 2 + ((cond true (1 : I) 0 : I) : ℝ) / 2 : ℝ)) : UnitAddCircle) =
          (((0 : ℝ) / 2 : ℝ) : UnitAddCircle)
        rw [show (1 / 2 + ((cond true (1 : I) 0 : I) : ℝ) / 2 : ℝ) = 1 by simp; norm_num,
          AddCircle.coe_period]
        simp
      · show (s : ℝ) = (projIcc 0 1 zero_le_one (16 - 4 * (7 / 8 - (s : ℝ) / 4 + 25 / 8)) : ℝ)
        rw [show 16 - 4 * (7 / 8 - (s : ℝ) / 4 + 25 / 8) = s by ring, projIcc_val]
  interior_disjoint k s t ht0 ht1 := by
    refine ⟨?_, fun k' x hk' => absurd (Fin.ext (by have := k.2; have := k'.2; omega)) hk'⟩
    rintro ⟨z, hz⟩
    obtain ⟨a, ha0, ha1, hza⟩ := squareHandle_fst z
    have h1 := congrArg Prod.fst hz
    rw [hza] at h1
    try dsimp only at h1
    rw [bandHandle_apply] at h1
    have ht0' : (0 : ℝ) < t := ht0
    have ht1' : (t : ℝ) < 1 := ht1
    have := ang_inj (c := 0) ⟨ha0, by linarith⟩ ⟨by linarith, by linarith⟩ h1
    dsimp only at this
    linarith
  cover := by
    refine eq_univ_of_forall fun q => ?_
    obtain ⟨θ, r⟩ := q
    obtain ⟨u, hu0, hu1, rfl⟩ : ∃ u : ℝ, 0 ≤ u ∧ u < 1 ∧ (u : UnitAddCircle) = θ := by
      by_cases hθ : θ = ((0 : ℝ) : UnitAddCircle)
      · exact ⟨0, le_rfl, one_pos, hθ.symm⟩
      · obtain ⟨h1, h2⟩ := circ_mem hθ
        exact ⟨circ 0 θ, h1.le, by linarith, coe_circ hθ⟩
    rcases le_total u (1 / 2) with hu | hu
    · refine Or.inl ?_
      obtain ⟨k, hk⟩ := exists_tgtFan (w := (2 * u, (r : ℝ))) (by dsimp only; linarith)
        (by dsimp only; linarith) r.2.1 r.2.2
      refine ⟨srcQ k, ?_⟩
      change squareFun (srcQ k) = _
      rw [squareFun_srcQ, hk]
      refine Prod.ext ?_ ?_
      · exact congrArg (fun v : ℝ => (v : UnitAddCircle)) (by ring)
      · exact projIcc_val zero_le_one _
    · refine Or.inr (mem_iUnion.2 ⟨⟨0, by norm_num⟩,
        (r, ⟨2 * u - 1, by linarith, by linarith⟩), ?_⟩)
      try dsimp only
      rw [bandHandle_apply]
      refine Prod.ext ?_ rfl
      exact congrArg (fun v : ℝ => (v : UnitAddCircle)) (by dsimp only; ring)
  edge_mem _ t := by
    refine ⟨⟨(projIcc 0 1 zero_le_one (7 / 16 + (t : ℝ) / 8), 0),
      Or.inr (Or.inr (Or.inl rfl)), ?_⟩, fun k => ?_⟩
    · rw [squareHandle_bottom (by linarith [t.2.1]) (by linarith [t.2.2]),
        tgtLoop_eq₃ (by linarith [t.2.1]) (by linarith [t.2.2])]
      refine Prod.ext ?_ ?_
      · show (((15 - 4 * (7 / 16 + (t : ℝ) / 8 + 25 / 8)) / 2 : ℝ) : UnitAddCircle) =
          ((3 / 8 - (t : ℝ) / 4 : ℝ) : UnitAddCircle)
        exact congrArg (fun v : ℝ => (v : UnitAddCircle)) (by ring)
      · show projIcc 0 1 zero_le_one (1 : ℝ) = topLevel
        exact Subtype.ext (by simp [topLevel])
    · rintro ⟨x, hx⟩
      have h1 := congrArg Prod.fst hx
      try dsimp only at h1
      rw [bandHandle_apply] at h1
      have h1' : (((1 / 2 + (x.2 : ℝ) / 2 : ℝ)) : UnitAddCircle) =
          ((3 / 8 - (t : ℝ) / 4 : ℝ) : UnitAddCircle) := h1
      have := ang_inj (c := 1 / 8) ⟨by linarith [x.2.2.1], by linarith [x.2.2.2]⟩
        ⟨by linarith [t.2.2], by linarith [t.2.1]⟩ h1'
      linarith [x.2.2.1, t.2.1]

end QT.Witnesses.Skein.Stated.Handle
