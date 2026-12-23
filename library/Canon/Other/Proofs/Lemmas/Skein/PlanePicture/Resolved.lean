import Canon.Other.Proofs.Lemmas.Skein.PlanePicture.Blend
import Canon.Other.Proofs.Lemmas.Skein.PlanePicture.Crossing
import Canon.Other.Proofs.Lemmas.Skein.PlanePicture.Snakes

/-!
# The pictures made by resolving a crossing in a state

When the crossing below a state is resolved into two arches, the lower arch stays apart and the
upper one joins the caps of the state: to a free oval if the crossing is between two strands that
the state connects, to one of the two zigzags otherwise.

## Main results

* `Canon.Skein.PlanePicture.cap_window_eq`: the oval;
* `Canon.Skein.PlanePicture.nested_window_eq`, `Canon.Skein.PlanePicture.pairs_window_eq`: the
  zigzags.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon.Skein.PlanePicture

/-- The middle of a cap. -/
def capTop (c k h : ℝ) : Set ℂ := cap c k h '' Ioo (-(1 / 2)) (1 / 2)

/-- The middle of the upper arch of a smoothed crossing. -/
def archTop (c : ℝ) : Set ℂ := archPoint c 1 true '' Ioo (-(1 / 2)) (1 / 2)

variable {c k h : ℝ} {w : ℂ}

lemma archPoint_false_eq_cap (c : ℝ) : archPoint c 1 false = cap c 1 0 := funext fun u => by
  simp [archPoint, archShape, cap]

lemma archPoint_true_apply (c u : ℝ) : archPoint c 1 true u = ⟨c + shoulder u, arch u⟩ := by
  simp [archPoint, archShape]

lemma archPair_eq (c : ℝ) :
    archPair c = range (archPoint c 1 true) ∪ range (cap c 1 0) := by
  rw [← archPoint_false_eq_cap]
  ext w
  simp [archPair, or_comm]

lemma capTop_bounds (hk : 0 < k) (hw : w ∈ capTop c k h) :
    c - k / 2 < w.re ∧ w.re < c + k / 2 ∧ h - 1 < w.im ∧ w.im < h := by
  obtain ⟨u, hu, rfl⟩ := hw
  obtain ⟨h1, h2, h3⟩ := cap_core (c := c) (h := h) hk (abs_lt.2 hu)
  obtain ⟨h4, h5⟩ := abs_lt.1 h1
  exact ⟨by linarith, by linarith, h2, h3⟩

lemma archTop_bounds (hw : w ∈ archTop c) :
    c - 1 / 2 < w.re ∧ w.re < c + 1 / 2 ∧ 0 < w.im ∧ w.im < 1 := by
  obtain ⟨u, hu, rfl⟩ := hw
  rw [archPoint_true_apply]
  have h := abs_lt.1 (abs_shoulder_lt (abs_lt.2 hu))
  exact ⟨by simp; linarith, by simp; linarith, arch_pos u, arch_lt_one (abs_lt.2 hu)⟩

lemma mem_range_archTop :
    w ∈ range (archPoint c 1 true) ↔
      w ∈ archTop c ∨ ((w.re = c + 1 / 2 ∨ w.re = c - 1 / 2) ∧ 1 / 2 ≤ w.im) := by
  constructor
  · rintro ⟨u, rfl⟩
    rcases lt_or_ge |u| (1 / 2) with hu | hu
    · exact .inl ⟨u, abs_lt.1 hu, rfl⟩
    · rw [archPoint_true_apply, arch_of_le hu]
      refine .inr ⟨?_, hu⟩
      rcases le_abs'.1 hu with h | h
      · exact .inr (by rw [shoulder_of_le h]; ring)
      · exact .inl (by rw [shoulder_of_ge h])
  · rintro (⟨u, -, rfl⟩ | ⟨hre, him⟩)
    · exact mem_range_self u
    · have ha : |w.im| = w.im := abs_of_nonneg (by linarith)
      rcases hre with hre | hre
      · refine ⟨w.im, ?_⟩
        rw [archPoint_true_apply, shoulder_of_ge him, arch_of_le (by rw [ha]; exact him), ha]
        exact Complex.ext hre.symm rfl
      · refine ⟨-w.im, ?_⟩
        rw [archPoint_true_apply, shoulder_of_le (by linarith), arch_neg,
          arch_of_le (by rw [ha]; exact him), ha]
        exact Complex.ext (by rw [hre]; ring) rfl

lemma mem_range_cap_iff (hh : 0 ≤ h) :
    w ∈ range (cap c k h) ↔
      w ∈ capTop c k h ∨ ((w.re = c + k / 2 ∨ w.re = c - k / 2) ∧ w.im ≤ h - 1 / 2) :=
  mem_range_cap hh

lemma mem_window : w ∈ window c ↔ -2 < w.im ∧ w.im < 2 ∧ c - 3 / 2 < w.re ∧ w.re < c + 3 / 2 := by
  rw [window, mem_ofPred_eq, abs_lt, abs_lt]
  constructor
  · rintro ⟨⟨a, b⟩, d, e⟩; exact ⟨a, b, by linarith, by linarith⟩
  · rintro ⟨a, b, d, e⟩; exact ⟨⟨a, b⟩, by linarith, by linarith⟩

/-- The free oval between the upper arch and the cap of the crossed pair. -/
def oval (c : ℝ) : Set ℂ :=
  archTop c ∪ capTop c 1 3 ∪
    {w | (w.re = c + 1 / 2 ∨ w.re = c - 1 / 2) ∧ 1 / 2 ≤ w.im ∧ w.im ≤ 5 / 2}

/-- A crossing smoothed into arches below a cap of the same pair makes an oval. -/
theorem cap_window_eq (c : ℝ) :
    (range (cap c 1 3) ∩ upperRegion) \ window c ∪ archPair c ∩ window c =
      range (cap c 1 0) ∩ upperRegion ∪ oval c := by
  ext w
  simp only [archPair_eq, oval, upperRegion, mem_union, mem_inter_iff, mem_sdiff,
    mem_ofPred_eq, mem_range_archTop, mem_range_cap_iff (le_refl (0 : ℝ)),
    mem_range_cap_iff (show (0 : ℝ) ≤ 3 by norm_num), mem_window]
  constructor
  · rintro (⟨⟨h1 | ⟨hre, him⟩, hV⟩, hn⟩ | ⟨(h1 | ⟨hre, him⟩) | (h1 | ⟨hre, him⟩), hw⟩)
    · exact .inr (.inl (.inr h1))
    · refine .inr (.inr ⟨hre, ?_, by linarith⟩)
      by_contra hlt
      rcases hre with e | e <;> exact hn ⟨hV, by linarith, by linarith, by linarith⟩
    · exact .inr (.inl (.inl h1))
    · exact .inr (.inr ⟨hre, him, by linarith⟩)
    · exact .inl ⟨.inl h1, hw.1⟩
    · exact .inl ⟨.inr ⟨hre, him⟩, hw.1⟩
  · rintro (⟨h1 | ⟨hre, him⟩, hV⟩ | (h1 | h1) | ⟨hre, h1, h2⟩)
    · have := capTop_bounds one_pos h1
      exact .inr ⟨.inr (.inl h1), hV, by linarith, by linarith, by linarith⟩
    · refine .inr ⟨.inr (.inr ⟨hre, him⟩), hV, by linarith, ?_⟩
      rcases hre with e | e <;> exact ⟨by linarith, by linarith⟩
    · have := archTop_bounds h1
      exact .inr ⟨.inl (.inl h1), by linarith, by linarith, by linarith, by linarith⟩
    · have := capTop_bounds one_pos h1
      exact .inl ⟨⟨.inl h1, by linarith⟩, fun hw => by linarith [hw.2.1]⟩
    · rcases lt_or_ge w.im 2 with hlt | hge
      · refine .inr ⟨.inl (.inr ⟨hre, h1⟩), by linarith, hlt, ?_⟩
        rcases hre with e | e <;> exact ⟨by linarith, by linarith⟩
      · exact .inl ⟨⟨.inr ⟨hre, by linarith⟩, by linarith⟩, fun hw => by linarith [hw.2.1]⟩

/-- A retimed zigzag contains what its turns run through. -/
lemma mem_range_retimed {N : ℝ → ℂ} {φ : ℝ → ℝ} (hφ : Continuous φ) {w a b : ℝ}
    (ha : φ (-1) = a) (hb : φ 1 = b) (hw : w ∈ Icc a b) : N w ∈ range (retimed N φ) := by
  obtain ⟨u, hu, e⟩ :=
    intermediate_value_Icc (by norm_num : (-1 : ℝ) ≤ 1) hφ.continuousOn (ha ▸ hb ▸ hw)
  exact ⟨u, by rw [retimed_of_le (abs_le.2 hu), e]⟩

lemma mem_range_nestedPath :
    w ∈ range nestedPath ↔ w ∈ capTop (1 / 2) 1 3 ∨ w ∈ archTop (-(1 / 2)) ∨
      w ∈ capTop (1 / 2) 3 5 ∨ (w.re = 1 ∧ w.im ≤ 5 / 2) ∨
      (w.re = 0 ∧ 1 / 2 ≤ w.im ∧ w.im ≤ 5 / 2) ∨ (w.re = -1 ∧ 1 / 2 ≤ w.im ∧ w.im ≤ 9 / 2) ∨
      (w.re = 2 ∧ w.im ≤ 9 / 2) := by
  have hpl : ∀ {t : ℝ}, |t| < 1 / 2 → plateau t = 1 := fun ht =>
    plateau_of_le (ht.le.trans (by norm_num))
  constructor
  · rintro ⟨u, rfl⟩
    rcases le_or_gt |u| 1 with hu | hu
    · rw [nestedPath, retimed_of_le hu]
      set w := nestedTime u
      rw [nestedSnake_re, nestedSnake_im]
      rcases snake_cases (a := 11) (by norm_num) w with
          ⟨a1, a2, a3, a4, a5⟩ | ⟨a1, a2, a3, a4⟩ | ⟨a0, a1, a2, a3, a4, a5⟩ |
          ⟨a1, a2, a3, a4⟩ | ⟨a0, a1, a2, a3, a4, a5⟩ | ⟨a1, a2, a3, a4⟩ | ⟨a1, a2, a3, a4, a5⟩
      · exact .inr (.inr (.inr (.inl ⟨by norm_num [a2, a3, a4], by rw [a5]; exact a1⟩)))
      · refine .inl ⟨-(w - 3), ⟨by linarith [(abs_lt.1 a1).2], by linarith [(abs_lt.1 a1).1]⟩,
          Complex.ext ?_ ?_⟩
        · simp only [cap, nestedSnake_re, shoulder_neg, a2, a3, step_eq]; ring
        · simp only [cap, nestedSnake_im, plateau_neg, arch_neg, hpl a1, a4]; ring
      · exact .inr (.inr (.inr (.inr (.inl ⟨by norm_num [a2, a3, a4], by rw [a5]; linarith,
          by rw [a5]; linarith⟩))))
      · refine .inr (.inl ⟨-(w - 6), ⟨by linarith [(abs_lt.1 a1).2], by linarith [(abs_lt.1 a1).1]⟩,
          Complex.ext ?_ ?_⟩)
        · simp only [archPoint_true_apply, nestedSnake_re, shoulder_neg, a2, a3, step_eq]; ring
        · simp only [archPoint_true_apply, nestedSnake_im, arch_neg, a4]
      · exact .inr (.inr (.inr (.inr (.inr (.inl ⟨by norm_num [a2, a3, a4], by rw [a5]; linarith,
          by rw [a5]; linarith⟩)))))
      · refine .inr (.inr (.inl ⟨w - 11, abs_lt.1 a1, Complex.ext ?_ ?_⟩))
        · simp only [cap, nestedSnake_re, a2, a3, step_eq]; ring
        · simp only [cap, nestedSnake_im, hpl a1, a4]; ring
      · exact .inr (.inr (.inr (.inr (.inr (.inr ⟨by norm_num [a2, a3, a4],
          by rw [a5]; linarith⟩)))))
    · rw [nestedPath_of_le (by linarith)]
      have him : (cap (3 / 2) 1 2 u).im ≤ 1 := by
        rw [(cap_side (by linarith)).2]
        linarith [show plateau u ≤ 1 from Real.smoothTransition.le_one _]
      rcases le_abs'.1 hu.le with h | h
      · exact .inr (.inr (.inr (.inl ⟨by rw [cap_re_of_le (by linarith)]; norm_num, by linarith⟩)))
      · exact .inr (.inr (.inr (.inr (.inr (.inr
          ⟨by rw [cap_re_of_ge (by linarith)]; norm_num, by linarith⟩)))))
  · have hmem : ∀ v, 1 ≤ v → v ≤ 15 → nestedSnake v ∈ range nestedPath := fun v h1 h2 =>
      mem_range_retimed contDiff_nestedTime.continuous
        (by rw [nestedTime_of_le (by norm_num)]; norm_num)
        (by rw [nestedTime_of_ge (by norm_num)]; norm_num) ⟨h1, h2⟩
    have hlow : ∀ b : Bool, w.re = cond b 2 1 → w.im ≤ 3 / 2 → w ∈ range nestedPath := by
      intro b hre him
      obtain ⟨u, hu, e⟩ := exists_cap_side_im_eq (c := 3 / 2) (k := 1) (h := 2) (by norm_num)
        (show w.im ≤ 2 - 1 / 2 by linarith)
      cases b
      · refine ⟨-u, ?_⟩
        rw [nestedPath_of_le (by rw [abs_neg]; exact hu.trans (le_abs_self u))]
        refine Complex.ext (by rw [cap_re_of_le (by linarith), hre]; norm_num) ?_
        rw [← e]; simp [cap, arch_neg, plateau_neg]
      · refine ⟨u, ?_⟩
        rw [nestedPath_of_le (hu.trans (le_abs_self u))]
        exact Complex.ext (by rw [cap_re_of_ge hu, hre]; norm_num) e
    rintro (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩ | ⟨hre, him⟩ | ⟨hre, h1, h2⟩ |
      ⟨hre, h1, h2⟩ | ⟨hre, him⟩)
    · convert hmem (3 - t) (by linarith [ht.2]) (by linarith [ht.1]) using 1
      apply Complex.ext
      · rw [nestedSnake_re, step_of_le (show 3 - t - 6 ≤ -(1 / 2) by linarith [ht.1]),
          step_of_le (show 3 - t - 11 ≤ -(1 / 2) by linarith [ht.1])]
        simp only [cap, show 3 - t - 3 = -t by ring, step_eq, shoulder_neg]
        ring
      · simp only [cap, nestedSnake_im, turn, show 3 - t - 3 = -t by ring, arch_neg,
          arch_of_le (show 1 / 2 ≤ |3 - t - 6| by rw [abs_of_neg] <;> linarith [ht.1]),
          arch_of_le (show 1 / 2 ≤ |3 - t - 11| by rw [abs_of_neg] <;> linarith [ht.1]),
          abs_of_neg (show 3 - t - 6 < 0 by linarith [ht.1]),
          abs_of_neg (show 3 - t - 11 < 0 by linarith [ht.1]), hpl (abs_lt.2 ht)]
        ring
    · convert hmem (6 - t) (by linarith [ht.2]) (by linarith [ht.1]) using 1
      apply Complex.ext
      · rw [nestedSnake_re, step_of_ge (show 1 / 2 ≤ 6 - t - 3 by linarith [ht.2]),
          step_of_le (show 6 - t - 11 ≤ -(1 / 2) by linarith [ht.1])]
        simp only [archPoint_true_apply, show 6 - t - 6 = -t by ring, step_eq, shoulder_neg]
        ring
      · rw [nestedSnake_im, turn_of_ge (show 1 / 2 ≤ 6 - t - 3 by linarith [ht.2]),
          turn_of_le (show 6 - t - 11 ≤ -(1 / 2) by linarith [ht.1])]
        simp only [archPoint_true_apply, turn, show 6 - t - 6 = -t by ring, arch_neg]
        ring
    · convert hmem (11 + t) (by linarith [ht.1]) (by linarith [ht.2]) using 1
      apply Complex.ext
      · simp only [cap, nestedSnake_re, show 11 + t - 11 = t by ring, step_eq,
          shoulder_of_ge (show 1 / 2 ≤ 11 + t - 3 by linarith [ht.1]),
          shoulder_of_ge (show 1 / 2 ≤ 11 + t - 6 by linarith [ht.1])]
        ring
      · rw [nestedSnake_im, turn_of_ge (show 1 / 2 ≤ 11 + t - 3 by linarith [ht.1]),
          turn_of_ge (show 1 / 2 ≤ 11 + t - 6 by linarith [ht.1])]
        simp only [cap, turn, show 11 + t - 11 = t by ring, hpl (abs_lt.2 ht)]
        ring
    · rcases le_or_gt w.im (3 / 2) with h | h
      · exact hlow false hre h
      · convert hmem w.im (by linarith) (by linarith) using 1
        apply Complex.ext
        · rw [nestedSnake_re, step_of_le (by linarith), step_of_le (by linarith),
            step_of_le (by linarith), hre]
          ring
        · rw [nestedSnake_im, turn_of_le (by linarith), turn_of_le (by linarith),
            turn_of_le (by linarith)]
          ring
    · convert hmem (6 - w.im) (by linarith) (by linarith) using 1
      apply Complex.ext
      · rw [nestedSnake_re, step_of_ge (by linarith), step_of_le (by linarith),
          step_of_le (by linarith), hre]
        ring
      · rw [nestedSnake_im, turn_of_ge (by linarith), turn_of_le (by linarith),
          turn_of_le (by linarith)]
        ring
    · convert hmem (6 + w.im) (by linarith) (by linarith) using 1
      apply Complex.ext
      · rw [nestedSnake_re, step_of_ge (by linarith), step_of_ge (by linarith),
          step_of_le (by linarith), hre]
        ring
      · rw [nestedSnake_im, turn_of_ge (by linarith), turn_of_ge (by linarith),
          turn_of_le (by linarith)]
        ring
    · rcases le_or_gt w.im (3 / 2) with h | h
      · exact hlow true hre h
      · convert hmem (16 - w.im) (by linarith) (by linarith) using 1
        apply Complex.ext
        · rw [nestedSnake_re, step_of_ge (by linarith), step_of_ge (by linarith),
            step_of_ge (by linarith), hre]
          ring
        · rw [nestedSnake_im, turn_of_ge (by linarith), turn_of_ge (by linarith),
            turn_of_ge (by linarith)]
          ring

lemma mem_range_pairsPath :
    w ∈ range pairsPath ↔ w ∈ capTop (-(1 / 2)) 1 3 ∨ w ∈ archTop (1 / 2) ∨
      w ∈ capTop (3 / 2) 1 3 ∨ (w.re = -1 ∧ w.im ≤ 5 / 2) ∨
      (w.re = 0 ∧ 1 / 2 ≤ w.im ∧ w.im ≤ 5 / 2) ∨ (w.re = 1 ∧ 1 / 2 ≤ w.im ∧ w.im ≤ 5 / 2) ∨
      (w.re = 2 ∧ w.im ≤ 5 / 2) := by
  have hpl : ∀ {t : ℝ}, |t| < 1 / 2 → plateau t = 1 := fun ht =>
    plateau_of_le (ht.le.trans (by norm_num))
  constructor
  · rintro ⟨u, rfl⟩
    rcases le_or_gt |u| 1 with hu | hu
    · rw [pairsPath, retimed_of_le hu]
      set w := pairsTime u
      rw [pairsSnake_re, pairsSnake_im]
      rcases snake_cases (a := 9) (by norm_num) w with
          ⟨a1, a2, a3, a4, a5⟩ | ⟨a1, a2, a3, a4⟩ | ⟨a0, a1, a2, a3, a4, a5⟩ |
          ⟨a1, a2, a3, a4⟩ | ⟨a0, a1, a2, a3, a4, a5⟩ | ⟨a1, a2, a3, a4⟩ | ⟨a1, a2, a3, a4, a5⟩
      · exact .inr (.inr (.inr (.inl ⟨by norm_num [a2, a3, a4], by rw [a5]; exact a1⟩)))
      · refine .inl ⟨w - 3, abs_lt.1 a1, Complex.ext ?_ ?_⟩
        · simp only [cap, pairsSnake_re, a2, a3, step_eq]; ring
        · simp only [cap, pairsSnake_im, hpl a1, a4]; ring
      · exact .inr (.inr (.inr (.inr (.inl ⟨by norm_num [a2, a3, a4], by rw [a5]; linarith,
          by rw [a5]; linarith⟩))))
      · refine .inr (.inl ⟨w - 6, abs_lt.1 a1, Complex.ext ?_ ?_⟩)
        · simp only [archPoint_true_apply, pairsSnake_re, a2, a3, step_eq]; ring
        · simp only [archPoint_true_apply, pairsSnake_im, a4]
      · exact .inr (.inr (.inr (.inr (.inr (.inl ⟨by norm_num [a2, a3, a4], by rw [a5]; linarith,
          by rw [a5]; linarith⟩)))))
      · refine .inr (.inr (.inl ⟨w - 9, abs_lt.1 a1, Complex.ext ?_ ?_⟩))
        · simp only [cap, pairsSnake_re, a2, a3, step_eq]; ring
        · simp only [cap, pairsSnake_im, hpl a1, a4]; ring
      · exact .inr (.inr (.inr (.inr (.inr (.inr ⟨by norm_num [a2, a3, a4],
          by rw [a5]; linarith⟩)))))
    · rw [pairsPath_of_le (by linarith)]
      have him : (cap (1 / 2) 3 2 u).im ≤ 1 := by
        rw [(cap_side (by linarith)).2]
        linarith [show plateau u ≤ 1 from Real.smoothTransition.le_one _]
      rcases le_abs'.1 hu.le with h | h
      · exact .inr (.inr (.inr (.inl ⟨by rw [cap_re_of_le (by linarith)]; norm_num, by linarith⟩)))
      · exact .inr (.inr (.inr (.inr (.inr (.inr
          ⟨by rw [cap_re_of_ge (by linarith)]; norm_num, by linarith⟩)))))
  · have hmem : ∀ v, 1 ≤ v → v ≤ 11 → pairsSnake v ∈ range pairsPath := fun v h1 h2 =>
      mem_range_retimed contDiff_pairsTime.continuous
        (by rw [pairsTime, step_of_le (by norm_num)]; norm_num)
        (by rw [pairsTime, step_of_ge (by norm_num)]; norm_num) ⟨h1, h2⟩
    have hlow : ∀ b : Bool, w.re = cond b 2 (-1) → w.im ≤ 3 / 2 → w ∈ range pairsPath := by
      intro b hre him
      obtain ⟨u, hu, e⟩ := exists_cap_side_im_eq (c := 1 / 2) (k := 3) (h := 2) (by norm_num)
        (show w.im ≤ 2 - 1 / 2 by linarith)
      cases b
      · refine ⟨-u, ?_⟩
        rw [pairsPath_of_le (by rw [abs_neg]; exact hu.trans (le_abs_self u))]
        refine Complex.ext (by rw [cap_re_of_le (by linarith), hre]; norm_num) ?_
        rw [← e]; simp [cap, arch_neg, plateau_neg]
      · refine ⟨u, ?_⟩
        rw [pairsPath_of_le (hu.trans (le_abs_self u))]
        exact Complex.ext (by rw [cap_re_of_ge hu, hre]; norm_num) e
    rintro (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩ | ⟨hre, him⟩ | ⟨hre, h1, h2⟩ |
      ⟨hre, h1, h2⟩ | ⟨hre, him⟩)
    · convert hmem (3 + t) (by linarith [ht.1]) (by linarith [ht.2]) using 1
      apply Complex.ext
      · rw [pairsSnake_re, step_of_le (show 3 + t - 6 ≤ -(1 / 2) by linarith [ht.2]),
          step_of_le (show 3 + t - 9 ≤ -(1 / 2) by linarith [ht.2])]
        simp only [cap, show 3 + t - 3 = t by ring, step_eq]
        ring
      · rw [pairsSnake_im, turn_of_le (show 3 + t - 6 ≤ -(1 / 2) by linarith [ht.2]),
          turn_of_le (show 3 + t - 9 ≤ -(1 / 2) by linarith [ht.2])]
        simp only [cap, turn, show 3 + t - 3 = t by ring, hpl (abs_lt.2 ht)]
        ring
    · convert hmem (6 + t) (by linarith [ht.1]) (by linarith [ht.2]) using 1
      apply Complex.ext
      · rw [pairsSnake_re, step_of_ge (show 1 / 2 ≤ 6 + t - 3 by linarith [ht.1]),
          step_of_le (show 6 + t - 9 ≤ -(1 / 2) by linarith [ht.2])]
        simp only [archPoint_true_apply, show 6 + t - 6 = t by ring, step_eq]
        ring
      · rw [pairsSnake_im, turn_of_ge (show 1 / 2 ≤ 6 + t - 3 by linarith [ht.1]),
          turn_of_le (show 6 + t - 9 ≤ -(1 / 2) by linarith [ht.2])]
        simp only [archPoint_true_apply, turn, show 6 + t - 6 = t by ring]
        ring
    · convert hmem (9 + t) (by linarith [ht.1]) (by linarith [ht.2]) using 1
      apply Complex.ext
      · rw [pairsSnake_re, step_of_ge (show 1 / 2 ≤ 9 + t - 3 by linarith [ht.1]),
          step_of_ge (show 1 / 2 ≤ 9 + t - 6 by linarith [ht.1])]
        simp only [cap, show 9 + t - 9 = t by ring, step_eq]
        ring
      · rw [pairsSnake_im, turn_of_ge (show 1 / 2 ≤ 9 + t - 3 by linarith [ht.1]),
          turn_of_ge (show 1 / 2 ≤ 9 + t - 6 by linarith [ht.1])]
        simp only [cap, turn, show 9 + t - 9 = t by ring, hpl (abs_lt.2 ht)]
        ring
    · rcases le_or_gt w.im (3 / 2) with h | h
      · exact hlow false hre h
      · convert hmem w.im (by linarith) (by linarith) using 1
        apply Complex.ext
        · rw [pairsSnake_re, step_of_le (by linarith), step_of_le (by linarith),
            step_of_le (by linarith), hre]
          ring
        · rw [pairsSnake_im, turn_of_le (by linarith), turn_of_le (by linarith),
            turn_of_le (by linarith)]
          ring
    · convert hmem (6 - w.im) (by linarith) (by linarith) using 1
      apply Complex.ext
      · rw [pairsSnake_re, step_of_ge (by linarith), step_of_le (by linarith),
          step_of_le (by linarith), hre]
        ring
      · rw [pairsSnake_im, turn_of_ge (by linarith), turn_of_le (by linarith),
          turn_of_le (by linarith)]
        ring
    · convert hmem (6 + w.im) (by linarith) (by linarith) using 1
      apply Complex.ext
      · rw [pairsSnake_re, step_of_ge (by linarith), step_of_ge (by linarith),
          step_of_le (by linarith), hre]
        ring
      · rw [pairsSnake_im, turn_of_ge (by linarith), turn_of_ge (by linarith),
          turn_of_le (by linarith)]
        ring
    · rcases le_or_gt w.im (3 / 2) with h | h
      · exact hlow true hre h
      · convert hmem (12 - w.im) (by linarith) (by linarith) using 1
        apply Complex.ext
        · rw [pairsSnake_re, step_of_ge (by linarith), step_of_ge (by linarith),
            step_of_ge (by linarith), hre]
          ring
        · rw [pairsSnake_im, turn_of_ge (by linarith), turn_of_ge (by linarith),
            turn_of_ge (by linarith)]
          ring

/-- The left crossing smoothed into arches in the nested state makes the nested zigzag. -/
theorem nested_window_eq :
    ((range (cap (1 / 2) 1 3) ∪ range (cap (1 / 2) 3 5)) ∩ upperRegion) \ window (-(1 / 2)) ∪
        archPair (-(1 / 2)) ∩ window (-(1 / 2)) =
      (range (cap (-(1 / 2)) 1 0) ∪ range nestedPath) ∩ upperRegion := by
  ext w
  simp only [archPair_eq, upperRegion, mem_union, mem_inter_iff, mem_sdiff, mem_ofPred_eq,
    mem_range_archTop, mem_range_cap_iff (le_refl (0 : ℝ)), mem_range_nestedPath,
    mem_range_cap_iff (show (0 : ℝ) ≤ 3 by norm_num), mem_window,
    mem_range_cap_iff (show (0 : ℝ) ≤ 5 by norm_num)]
  norm_num
  constructor
  · rintro (⟨⟨(h | ⟨hre | hre, him⟩) | (h | ⟨hre | hre, him⟩), hV⟩, hn⟩ |
      ⟨(h | ⟨hre | hre, him⟩) | (h | ⟨hre | hre, him⟩), hV, hw⟩)
    · exact ⟨.inr (.inl h), hV⟩
    · exact ⟨.inr (.inr (.inr (.inr (.inl ⟨hre, him⟩)))), hV⟩
    · exact ⟨.inr (.inr (.inr (.inr (.inr (.inl ⟨hre, by
        by_contra; linarith [hn hV (by linarith) (by linarith)], him⟩))))), hV⟩
    · exact ⟨.inr (.inr (.inr (.inl h))), hV⟩
    · exact ⟨.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨hre, him⟩)))))), hV⟩
    · exact ⟨.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨hre, by
        by_contra; linarith [hn hV (by linarith) (by linarith)], him⟩)))))), hV⟩
    · exact ⟨.inr (.inr (.inl h)), hV⟩
    · exact ⟨.inr (.inr (.inr (.inr (.inr (.inl ⟨hre, him, by linarith⟩))))), hV⟩
    · exact ⟨.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨hre, him, by linarith⟩)))))), hV⟩
    · exact ⟨.inl (.inl h), hV⟩
    · exact ⟨.inl (.inr ⟨.inl hre, him⟩), hV⟩
    · exact ⟨.inl (.inr ⟨.inr hre, him⟩), hV⟩
  · rintro ⟨(h | ⟨hre | hre, him⟩) | h | h | h | ⟨hre, him⟩ | ⟨hre, h1, h2⟩ | ⟨hre, h1, h2⟩ |
      ⟨hre, him⟩, hV⟩
    · obtain ⟨a, b, c, d⟩ := capTop_bounds one_pos h
      exact .inr ⟨.inr (.inl h), hV, by linarith, by linarith, by linarith⟩
    · exact .inr ⟨.inr (.inr ⟨.inl hre, him⟩), hV, by linarith, by linarith, by linarith⟩
    · exact .inr ⟨.inr (.inr ⟨.inr hre, him⟩), hV, by linarith, by linarith, by linarith⟩
    · obtain ⟨a, b, c, d⟩ := capTop_bounds one_pos h
      exact .inl ⟨⟨.inl (.inl h), hV⟩, fun _ _ => by linarith⟩
    · obtain ⟨a, b, c, d⟩ := archTop_bounds h
      exact .inr ⟨.inl (.inl h), hV, by linarith, by linarith, by linarith⟩
    · obtain ⟨a, b, c, d⟩ := capTop_bounds (by norm_num) h
      exact .inl ⟨⟨.inr (.inl h), hV⟩, fun _ _ => by linarith⟩
    · exact .inl ⟨⟨.inl (.inr ⟨.inl hre, him⟩), hV⟩, fun _ _ _ => by linarith⟩
    · rcases lt_or_ge w.im 2 with hlt | hge
      · exact .inr ⟨.inl (.inr ⟨.inl hre, h1⟩), hV, hlt, by linarith, by linarith⟩
      · exact .inl ⟨⟨.inl (.inr ⟨.inr hre, h2⟩), hV⟩, fun _ _ => by linarith⟩
    · rcases lt_or_ge w.im 2 with hlt | hge
      · exact .inr ⟨.inl (.inr ⟨.inr hre, h1⟩), hV, hlt, by linarith, by linarith⟩
      · exact .inl ⟨⟨.inr (.inr ⟨.inr hre, h2⟩), hV⟩, fun _ _ => by linarith⟩
    · exact .inl ⟨⟨.inr (.inr ⟨.inl hre, him⟩), hV⟩, fun _ _ _ => by linarith⟩

/-- The middle crossing smoothed into arches in the state of two pairs makes the middle zigzag. -/
theorem pairs_window_eq :
    ((range (cap (-(1 / 2)) 1 3) ∪ range (cap (3 / 2) 1 3)) ∩ upperRegion) \ window (1 / 2) ∪
        archPair (1 / 2) ∩ window (1 / 2) =
      (range (cap (1 / 2) 1 0) ∪ range pairsPath) ∩ upperRegion := by
  ext w
  simp only [archPair_eq, upperRegion, mem_union, mem_inter_iff, mem_sdiff, mem_ofPred_eq,
    mem_range_archTop, mem_range_cap_iff (le_refl (0 : ℝ)), mem_range_pairsPath,
    mem_range_cap_iff (show (0 : ℝ) ≤ 3 by norm_num), mem_window]
  norm_num
  constructor
  · rintro (⟨⟨(h | ⟨hre | hre, him⟩) | (h | ⟨hre | hre, him⟩), hV⟩, hn⟩ |
      ⟨(h | ⟨hre | hre, him⟩) | (h | ⟨hre | hre, him⟩), hV, hw⟩)
    · exact ⟨.inr (.inl h), hV⟩
    · exact ⟨.inr (.inr (.inr (.inr (.inr (.inl ⟨hre, by
        by_contra; linarith [hn hV (by linarith) (by linarith)], him⟩))))), hV⟩
    · exact ⟨.inr (.inr (.inr (.inr (.inl ⟨hre, him⟩)))), hV⟩
    · exact ⟨.inr (.inr (.inr (.inl h))), hV⟩
    · exact ⟨.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨hre, him⟩)))))), hV⟩
    · exact ⟨.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨hre, by
        by_contra; linarith [hn hV (by linarith) (by linarith)], him⟩)))))), hV⟩
    · exact ⟨.inr (.inr (.inl h)), hV⟩
    · exact ⟨.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨hre, him, by linarith⟩)))))), hV⟩
    · exact ⟨.inr (.inr (.inr (.inr (.inr (.inl ⟨hre, him, by linarith⟩))))), hV⟩
    · exact ⟨.inl (.inl h), hV⟩
    · exact ⟨.inl (.inr ⟨.inl hre, him⟩), hV⟩
    · exact ⟨.inl (.inr ⟨.inr hre, him⟩), hV⟩
  · rintro ⟨(h | ⟨hre | hre, him⟩) | h | h | h | ⟨hre, him⟩ | ⟨hre, h1, h2⟩ | ⟨hre, h1, h2⟩ |
      ⟨hre, him⟩, hV⟩
    · obtain ⟨a, b, c, d⟩ := capTop_bounds one_pos h
      exact .inr ⟨.inr (.inl h), hV, by linarith, by linarith, by linarith⟩
    · exact .inr ⟨.inr (.inr ⟨.inl hre, him⟩), hV, by linarith, by linarith, by linarith⟩
    · exact .inr ⟨.inr (.inr ⟨.inr hre, him⟩), hV, by linarith, by linarith, by linarith⟩
    · obtain ⟨a, b, c, d⟩ := capTop_bounds one_pos h
      exact .inl ⟨⟨.inl (.inl h), hV⟩, fun _ _ => by linarith⟩
    · obtain ⟨a, b, c, d⟩ := archTop_bounds h
      exact .inr ⟨.inl (.inl h), hV, by linarith, by linarith, by linarith⟩
    · obtain ⟨a, b, c, d⟩ := capTop_bounds one_pos h
      exact .inl ⟨⟨.inr (.inl h), hV⟩, fun _ _ => by linarith⟩
    · exact .inl ⟨⟨.inl (.inr ⟨.inr hre, him⟩), hV⟩, fun _ _ _ => by linarith⟩
    · rcases lt_or_ge w.im 2 with hlt | hge
      · exact .inr ⟨.inl (.inr ⟨.inr hre, h1⟩), hV, hlt, by linarith, by linarith⟩
      · exact .inl ⟨⟨.inl (.inr ⟨.inl hre, h2⟩), hV⟩, fun _ _ => by linarith⟩
    · rcases lt_or_ge w.im 2 with hlt | hge
      · exact .inr ⟨.inl (.inr ⟨.inl hre, h1⟩), hV, hlt, by linarith, by linarith⟩
      · exact .inl ⟨⟨.inr (.inr ⟨.inr hre, h2⟩), hV⟩, fun _ _ => by linarith⟩
    · exact .inl ⟨⟨.inr (.inr ⟨.inl hre, him⟩), hV⟩, fun _ _ _ => by linarith⟩

end Canon.Skein.PlanePicture

end
