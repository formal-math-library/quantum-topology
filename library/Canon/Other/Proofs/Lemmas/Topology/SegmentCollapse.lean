import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Collapsing a straight segment

In a Hausdorff space the complement of a segment that is straight in an open set homeomorphic to
`ℝ × ℂ` is homeomorphic to the complement of a point: the segment is shrunk to its midpoint
inside that open set.

## Main results

* `Canon.nonempty_homeomorph_compl_segment`
-/

noncomputable section

open Set Topology

namespace Canon

namespace SegmentCollapse

/-- The number `x` cut off at `± a`. -/
def clamp (a x : ℝ) : ℝ := max (-a) (min x a)

/-- The height at which the squeeze of the axis is taken. -/
def squeeze (w : ℂ) : ℝ := min ‖w‖ 1

/-- The piecewise linear map of the axis: `[-1, 1]` goes to `[-c, c]`, fixed beyond `± 2`. -/
def press (c x : ℝ) : ℝ := c * clamp 1 x + (2 - c) * (clamp 2 x - clamp 1 x) + (x - clamp 2 x)

/-- The inverse of `press`; for `c = 0` it is meant away from zero. -/
def release (c y : ℝ) : ℝ :=
  y / max c |y| + (clamp 2 y - clamp c y) / (2 - c) + (y - clamp 2 y)

lemma clamp_of_abs_le {a x : ℝ} (h : |x| ≤ a) : clamp a x = x := by
  rw [abs_le] at h
  rw [clamp, min_eq_left h.2, max_eq_right h.1]

lemma clamp_of_le {a x : ℝ} (ha : 0 ≤ a) (h : a ≤ x) : clamp a x = a := by
  rw [clamp, min_eq_right h, max_eq_right (by linarith)]

lemma clamp_neg {a x : ℝ} (ha : 0 ≤ a) : clamp a (-x) = -clamp a x := by
  simp only [clamp, max_def, min_def]
  split_ifs <;> linarith

lemma press_neg (c x : ℝ) : press c (-x) = -press c x := by
  simp only [press, clamp_neg zero_le_one, clamp_neg zero_le_two]; ring

lemma release_neg {c : ℝ} (hc : 0 ≤ c) (y : ℝ) : release c (-y) = -release c y := by
  simp only [release, clamp_neg hc, clamp_neg zero_le_two, abs_neg]; ring

lemma press_of_le_one {c x : ℝ} (h : |x| ≤ 1) : press c x = c * x := by
  rw [press, clamp_of_abs_le h, clamp_of_abs_le (h.trans one_le_two)]; ring

lemma press_of_mem {c x : ℝ} (h1 : 1 ≤ x) (h2 : x ≤ 2) : press c x = c + (2 - c) * (x - 1) := by
  rw [press, clamp_of_le zero_le_one h1,
    clamp_of_abs_le (abs_le.2 ⟨by linarith, h2⟩)]; ring

lemma press_of_two_le {c x : ℝ} (h : 2 ≤ x) : press c x = x := by
  rw [press, clamp_of_le zero_le_one (by linarith), clamp_of_le zero_le_two h]; ring

lemma release_of_le {c y : ℝ} (hc1 : c ≤ 1) (h : |y| ≤ c) : release c y = y / c := by
  rw [release, max_eq_left h, clamp_of_abs_le h, clamp_of_abs_le (by linarith)]; ring

lemma release_of_mem {c y : ℝ} (hc : 0 ≤ c) (h0 : 0 < y) (h1 : c ≤ y) (h2 : y ≤ 2) :
    release c y = 1 + (y - c) / (2 - c) := by
  rw [release, abs_of_pos h0, max_eq_right h1, clamp_of_le hc h1,
    clamp_of_abs_le (abs_le.2 ⟨by linarith, h2⟩), div_self h0.ne']
  ring

lemma release_of_two_le {c y : ℝ} (hc : 0 ≤ c) (hc1 : c ≤ 1) (h : 2 ≤ y) : release c y = y := by
  rw [release, abs_of_pos (by linarith), max_eq_right (by linarith : c ≤ y),
    clamp_of_le hc (by linarith), clamp_of_le zero_le_two h, div_self (by linarith : y ≠ 0),
    div_self (by linarith : (2 : ℝ) - c ≠ 0)]
  ring

variable {c x y : ℝ}

/-- Off the collapsed segment the axis map does not meet zero at height zero and has the inverse
`release`. -/
theorem release_press (hc : 0 ≤ c) (hc1 : c ≤ 1) (h : 0 < c ∨ 1 < |x|) :
    release c (press c x) = x ∧ (0 < c ∨ press c x ≠ 0) := by
  have pos : ∀ x, 1 < x → release c (press c x) = x ∧ 0 < press c x := fun x h1 => by
    rcases le_total x 2 with h2 | h2
    · have hp : c < press c x := by
        rw [press_of_mem h1.le h2]; nlinarith
      have hp2 : press c x ≤ 2 := by rw [press_of_mem h1.le h2]; nlinarith
      refine ⟨?_, hc.trans_lt hp⟩
      rw [release_of_mem hc (hc.trans_lt hp) hp.le hp2, press_of_mem h1.le h2,
        add_sub_cancel_left, mul_div_cancel_left₀ _ (by linarith : (2 : ℝ) - c ≠ 0)]
      ring
    · rw [press_of_two_le h2, release_of_two_le hc hc1 h2]
      exact ⟨rfl, by linarith⟩
  rcases le_or_gt |x| 1 with hx | hx
  · have hc0 : 0 < c := h.resolve_right hx.not_gt
    refine ⟨?_, Or.inl hc0⟩
    rw [press_of_le_one hx, release_of_le hc1, mul_div_cancel_left₀ _ hc0.ne']
    rw [abs_mul, abs_of_pos hc0]
    exact mul_le_of_le_one_right hc hx
  · rcases abs_cases x with ⟨ha, -⟩ | ⟨ha, -⟩
    · rw [ha] at hx
      exact ⟨(pos x hx).1, Or.inr (pos x hx).2.ne'⟩
    · rw [ha] at hx
      obtain ⟨e, p⟩ := pos (-x) hx
      rw [press_neg] at e p
      refine ⟨?_, Or.inr fun h0 => by rw [h0] at p; simp at p⟩
      rw [release_neg hc] at e
      linarith

/-- Away from the image of the collapsed segment `release` lands off it and is inverted by
`press`. -/
theorem press_release (hc : 0 ≤ c) (hc1 : c ≤ 1) (h : 0 < c ∨ y ≠ 0) :
    press c (release c y) = y ∧ (0 < c ∨ 1 < |release c y|) := by
  have pos : ∀ y, 0 < y → c < y → press c (release c y) = y ∧ 1 < release c y := fun y h0 h1 => by
    rcases le_total y 2 with h2 | h2
    · have hd : (0 : ℝ) < 2 - c := by linarith
      rw [release_of_mem hc h0 h1.le h2]
      have hq : 0 < (y - c) / (2 - c) := div_pos (by linarith) hd
      have hq1 : (y - c) / (2 - c) ≤ 1 := (div_le_one hd).2 (by linarith)
      refine ⟨?_, by linarith⟩
      rw [press_of_mem (by linarith) (by linarith), add_sub_cancel_left, mul_div_cancel₀ _ hd.ne']
      ring
    · rw [release_of_two_le hc hc1 h2, press_of_two_le h2]
      exact ⟨rfl, by linarith⟩
  rcases le_or_gt |y| c with hy | hy
  · have hc0 : 0 < c := h.elim id fun h => (abs_pos.2 h).trans_le hy
    refine ⟨?_, Or.inl hc0⟩
    rw [release_of_le hc1 hy, press_of_le_one, mul_div_cancel₀ _ hc0.ne']
    rw [abs_div, abs_of_pos hc0]
    exact (div_le_one hc0).2 hy
  · rcases abs_cases y with ⟨ha, -⟩ | ⟨ha, -⟩
    · rw [ha] at hy
      obtain ⟨e, p⟩ := pos y (hc.trans_lt hy) hy
      exact ⟨e, Or.inr (p.trans_le (le_abs_self _))⟩
    · rw [ha] at hy
      obtain ⟨e, p⟩ := pos (-y) (hc.trans_lt hy) hy
      rw [release_neg hc] at e p
      rw [press_neg] at e
      exact ⟨by linarith, Or.inr (p.trans_le (neg_le_abs _))⟩

variable {X : Type*} [TopologicalSpace X] [T2Space X]

/-- A map that is read as `g'` in an open set homeomorphic to `ℝ × ℂ` and is the identity
elsewhere is continuous where `g'` is, if `g'` fixes the points outside a compact set. -/
lemma continuousAt_extend {g : ℝ × ℂ → X} (hg : IsOpenEmbedding g) {φ : ℝ × ℂ → ℝ × ℂ}
    {S : Set (ℝ × ℂ)} (hS : IsCompact S) (hφ : ∀ q ∉ S, φ q = q) {x : X}
    (hx : ∀ q, g q = x → ContinuousAt φ q) :
    ContinuousAt (Function.extend g (g ∘ φ) id) x := by
  by_cases hr : x ∈ range g
  · obtain ⟨q, rfl⟩ := hr
    refine hg.continuousAt_iff.1 ?_
    rw [show Function.extend g (g ∘ φ) id ∘ g = g ∘ φ from
      funext fun q => hg.injective.extend_apply _ _ q]
    exact hg.continuous.continuousAt.comp (hx q rfl)
  · refine (continuousAt_id (x := x)).congr ?_
    filter_upwards [(hS.image hg.continuous).isClosed.isOpen_compl.mem_nhds
      fun h => hr (image_subset_range _ _ h)] with y hy
    by_cases hy' : ∃ q, g q = y
    · obtain ⟨q, rfl⟩ := hy'
      rw [hg.injective.extend_apply, Function.comp_apply,
        hφ q fun h => hy ⟨q, h, rfl⟩]
      rfl
    · rw [Function.extend_apply' _ _ _ hy']

end SegmentCollapse

open SegmentCollapse in
/-- The complement of a straight segment in an open set homeomorphic to `ℝ × ℂ` is homeomorphic to
the complement of its midpoint. -/
theorem nonempty_homeomorph_compl_segment {X : Type*} [TopologicalSpace X] [T2Space X]
    {g : ℝ × ℂ → X} (hg : IsOpenEmbedding g) :
    Nonempty (↥(g '' (Icc (-1) 1 ×ˢ {0}))ᶜ ≃ₜ ↥({g 0}ᶜ : Set X)) := by
  let φ : ℝ × ℂ → ℝ × ℂ := fun q => (press (squeeze q.2) q.1, q.2)
  let ψ : ℝ × ℂ → ℝ × ℂ := fun q => (release (squeeze q.2) q.1, q.2)
  let S : Set (ℝ × ℂ) := Icc (-2) 2 ×ˢ Metric.closedBall 0 1
  have hS : IsCompact S := isCompact_Icc.prod (isCompact_closedBall 0 1)
  have hc : ∀ w : ℂ, 0 ≤ squeeze w ∧ squeeze w ≤ 1 := fun w =>
    ⟨le_min (norm_nonneg _) zero_le_one, min_le_right _ _⟩
  have hc0 : ∀ w : ℂ, 0 < squeeze w ↔ w ≠ 0 := fun w => by simp [squeeze]
  have hout : ∀ q ∉ S, φ q = q ∧ ψ q = q := fun ⟨x, w⟩ hq => by
    simp only [S, mem_prod, mem_Icc, mem_closedBall_zero_iff, not_and_or, not_le] at hq
    have key : ∀ x, press (squeeze w) x = x → φ (x, w) = (x, w) := fun x h => by simp [φ, h]
    rcases hq with (h | h) | h
    · refine ⟨?_, ?_⟩
      · refine key x ?_
        have := press_of_two_le (c := squeeze w) (by linarith : (2 : ℝ) ≤ -x)
        rw [press_neg] at this; linarith
      · show (release (squeeze w) x, w) = (x, w)
        have := release_of_two_le (hc w).1 (hc w).2 (by linarith : (2 : ℝ) ≤ -x)
        rw [release_neg (hc w).1] at this
        exact Prod.ext (by simp only; linarith) rfl
    · exact ⟨key x (press_of_two_le h.le),
        Prod.ext (release_of_two_le (hc w).1 (hc w).2 h.le) rfl⟩
    · have hw : squeeze w = 1 := min_eq_right h.le
      refine ⟨key x ?_, ?_⟩
      · rw [hw, press]; ring
      · show (release (squeeze w) x, w) = (x, w)
        refine Prod.ext ?_ rfl
        simp only [hw, release]
        rcases le_total |x| 1 with hx | hx
        · rw [max_eq_left hx, clamp_of_abs_le hx]; ring
        · rcases abs_cases x with ⟨ha, -⟩ | ⟨ha, hx0⟩
          · rw [max_eq_right hx, ha, div_self (by linarith), clamp_of_le zero_le_one (ha ▸ hx)]
            ring
          · rw [max_eq_right hx, ha, div_neg, div_self hx0.ne, show x = -(-x) by ring,
              clamp_neg zero_le_one, clamp_of_le zero_le_one (ha ▸ hx)]
            ring
  have hφc : ∀ q, ContinuousAt φ q := fun q => by
    refine Continuous.continuousAt ?_
    simp only [φ, press, clamp, squeeze]
    fun_prop
  have hψc : ∀ q : ℝ × ℂ, q ≠ 0 → ContinuousAt ψ q := fun q hq => by
    have h1 : max (squeeze q.2) |q.1| ≠ 0 := fun h0 => hq (by
      have h2 := max_le_iff.1 h0.le
      exact Prod.ext (abs_nonpos_iff.1 h2.2)
        (by by_contra hw; exact (((hc0 q.2).2 hw).trans_le h2.1).false))
    have h2 : (2 : ℝ) - squeeze q.2 ≠ 0 := by linarith [(hc q.2).2]
    simp only [squeeze] at h1 h2
    simp only [ψ, release, clamp, squeeze]
    fun_prop (disch := assumption)
  let e : X → X := Function.extend g (g ∘ φ) id
  let e' : X → X := Function.extend g (g ∘ ψ) id
  have he : ∀ q, e (g q) = g (φ q) := fun q => hg.injective.extend_apply _ _ q
  have he' : ∀ q, e' (g q) = g (ψ q) := fun q => hg.injective.extend_apply _ _ q
  have hid : ∀ x, x ∉ range g → e x = x ∧ e' x = x := fun x hx =>
    ⟨Function.extend_apply' _ _ _ hx, Function.extend_apply' _ _ _ hx⟩
  have hm : ∀ x ∈ (g '' (Icc (-1) 1 ×ˢ {0}))ᶜ, e x ∈ ({g 0}ᶜ : Set X) ∧ e' (e x) = x := by
    intro x hx
    by_cases hxf : x ∈ range g
    · obtain ⟨⟨a, w⟩, rfl⟩ := hxf
      have h : 0 < squeeze w ∨ 1 < |a| := by
        by_contra h
        rw [hc0, not_or, not_not, not_lt] at h
        exact hx ⟨(a, w), ⟨abs_le.1 h.2, h.1⟩, rfl⟩
      obtain ⟨h1, h2⟩ := release_press (hc w).1 (hc w).2 h
      rw [he, he']
      refine ⟨fun h0 => ?_, congrArg g (Prod.ext h1 rfl)⟩
      obtain ⟨p, rfl⟩ := Prod.ext_iff.1 (hg.injective h0)
      exact h2.elim (fun h3 => (hc0 0).1 h3 rfl) fun h3 => h3 p
    · rw [(hid x hxf).1, (hid x hxf).2]
      exact ⟨fun h => hxf ⟨0, h.symm⟩, rfl⟩
  have hm' : ∀ x ∈ ({g 0}ᶜ : Set X), e' x ∈ (g '' (Icc (-1) 1 ×ˢ {0}))ᶜ ∧ e (e' x) = x := by
    intro x hx
    by_cases hxf : x ∈ range g
    · obtain ⟨⟨a, w⟩, rfl⟩ := hxf
      have h : 0 < squeeze w ∨ a ≠ 0 := by
        by_contra h
        rw [hc0, not_or, not_not, not_not] at h
        exact hx (congrArg g (Prod.ext h.2 h.1))
      obtain ⟨h1, h2⟩ := press_release (hc w).1 (hc w).2 h
      rw [he', he]
      refine ⟨fun ⟨p, ⟨hp, hp0⟩, hp'⟩ => ?_, congrArg g (Prod.ext h1 rfl)⟩
      obtain rfl := hg.injective hp'
      obtain rfl : w = 0 := hp0
      exact h2.elim (fun h3 => (hc0 0).1 h3 rfl) fun h3 => (abs_le.2 hp).not_gt h3
    · rw [(hid x hxf).2, (hid x hxf).1]
      exact ⟨fun ⟨p, _, hp⟩ => hxf ⟨p, hp⟩, rfl⟩
  exact ⟨{
    toFun := fun x => ⟨e x, (hm x x.2).1⟩
    invFun := fun x => ⟨e' x, (hm' x x.2).1⟩
    left_inv := fun x => Subtype.ext (hm x x.2).2
    right_inv := fun x => Subtype.ext (hm' x x.2).2
    continuous_toFun := (continuous_iff_continuousAt.2 fun x =>
      (continuousAt_extend hg hS (fun q hq => (hout q hq).1) fun q _ => hφc q).comp
        continuous_subtype_val.continuousAt).subtype_mk _
    continuous_invFun := (continuous_iff_continuousAt.2 fun x =>
      (continuousAt_extend hg hS (fun q hq => (hout q hq).2) fun q hq => hψc q fun h0 =>
        x.2 (hq ▸ h0 ▸ rfl)).comp continuous_subtype_val.continuousAt).subtype_mk _ }⟩

end Canon
