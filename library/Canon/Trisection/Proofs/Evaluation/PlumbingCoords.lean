/-
Plumbed links in the coordinates of their charts.
-/
import Canon.Trisection.Proofs.Evaluation.PlumbedLink

/-!
# Plumbed links in coordinates

Over the square of a handle the curves of a plumbed link have smooth coordinates.  A double point
of the squeezed link is one of a strand below and a strand above of one handle, with coordinates
which the squeeze relates linearly, or one of a strand below and a circle of a dot.

## Main results

* `HandleCalculus.IsPlumbed.double_squeeze`: the two kinds of strands at a double point.
* `HandleCalculus.IsPlumbed.shadow_squeeze_eq_iff`: a strand below against one above.
* `HandleCalculus.IsPlumbed.shadow_squeeze_eq_dot_iff`: a strand below against a circle.
* `HandleCalculus.IsPlumbed.shadow_squeeze_ne_dot`: none above against a circle.
-/

noncomputable section

open Set Function Filter
open scoped ContDiff Topology

namespace HandleCalculus

/-- The shadow of a point of space. -/
def shadowPoint (x : EuclideanSpace ℝ (Fin 3)) : ℝ × ℝ := (x 0, x 1)

namespace PlumbingCharts

variable {n : ℕ} (P : PlumbingCharts n)

/-- A squeezed point over a square was over it. -/
theorem over_of_squeeze_mem_over {u : ℝ} (hu : u ∈ Ico (0 : ℝ) 1) {i : Fin n}
    {x : EuclideanSpace ℝ (Fin 3)} (hx : P.squeeze u x ∈ P.over i 2) : x ∈ P.over i 2 := by
  by_cases h : ∃ i', x ∈ P.over i' 2
  · obtain ⟨i', h'⟩ := h
    by_contra hc
    exact disjoint_left.1 (P.disjoint fun e : i = i' => hc (e ▸ h')) hx (P.squeeze_mem_over hu h')
  · rwa [P.squeeze_of_notMem u (not_exists.1 h)] at hx

/-- Equal shadows of two squeezed points over one square have equal squeezed coordinates. -/
theorem squareSqueeze_coord_eq_iff {u : ℝ} (hu : u ∈ Ico (0 : ℝ) 1) {i : Fin n}
    {x y : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ P.over i 2) (hy : y ∈ P.over i 2) :
    shadowPoint (P.squeeze u x) = shadowPoint (P.squeeze u y) ↔
      squareSqueeze u (decide (P.level i < x 2)) (P.coord i x) =
        squareSqueeze u (decide (P.level i < y 2)) (P.coord i y) := by
  rw [shadowPoint, shadowPoint, P.squeeze_of_over u hx, P.squeeze_of_over u hy]
  exact ⟨fun h => P.injOn_map i (closedSquare_subset (by norm_num)
      (squareSqueeze_mem hu _ (P.coord_mem (by norm_num) hx).1)) (closedSquare_subset (by norm_num)
      (squareSqueeze_mem hu _ (P.coord_mem (by norm_num) hy).1)) h, congrArg _⟩

/-- The coordinates of the circle of a dot. -/
theorem coord_dot {u : ℝ} (hu : u ∈ Ico (0 : ℝ) 1) (i : Fin n) (t : ℝ) :
    P.coord i (P.dot u i t) = dotShape u t ∧
      shadowPoint (P.dot u i t) = P.map i (dotShape u t) := by
  refine ⟨?_, by simp [shadowPoint, dot]⟩
  have : ((P.dot u i t) 0, (P.dot u i t) 1) = P.map i (dotShape u t) := by simp [dot]
  rw [coord, this, P.inv_map i _ (closedSquare_subset (r := 2) (by norm_num) (mem_closedSquare_iff.2
    ⟨(dotShape_mem hu t).1.trans (by norm_num), (dotShape_mem hu t).2.trans (by norm_num)⟩))]

/-- The shadows of two circles meet only where the circles do. -/
theorem shadow_dot_eq_imp {u : ℝ} (hu : u ∈ Ico (0 : ℝ) 1) {i j : Fin n} {s t : ℝ}
    (he : shadowPoint (P.dot u i s) = shadowPoint (P.dot u j t)) :
    i = j ∧ ∃ k : ℤ, t = s + k := by
  obtain rfl : i = j := by
    by_contra hne
    refine disjoint_left.1 (P.disjoint hne) (P.dot_mem_over hu i s) ?_
    obtain ⟨z, hz, hzx⟩ := P.dot_mem_over hu j t
    exact ⟨z, hz, hzx.trans he.symm⟩
  rw [(P.coord_dot hu i s).2, (P.coord_dot hu i t).2] at he
  have hm : ∀ v, dotShape u v ∈ openSquare 3 := fun v =>
    closedSquare_subset (r := 2) (by norm_num) (mem_closedSquare_iff.2
      ⟨(dotShape_mem hu v).1.trans (by norm_num), (dotShape_mem hu v).2.trans (by norm_num)⟩)
  exact ⟨rfl, dotShape_eq_imp hu.2.ne (P.injOn_map _ (hm s) (hm t) he)⟩

end PlumbingCharts

namespace IsPlumbed

variable {n : ℕ} {P : PlumbingCharts n} {M : Canon.Link} (h : IsPlumbed P M)

/-- Over a square the coordinates of a curve are smooth. -/
theorem contDiffAt_coord {j : Fin M.numComponents} {t : ℝ} {i : Fin n}
    (hi : M.curve j t ∈ P.over i 2) :
    ContDiffAt ℝ ∞ (fun s => P.coord i (M.curve j s)) t := by
  have hsh : ContDiff ℝ ∞ (M.shadow j) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.comp (M.smooth j)).prodMk
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.comp (M.smooth j))
  have hmem : M.shadow j t ∈ P.map i '' openSquare 3 :=
    image_mono (PlumbingCharts.closedSquare_subset (by norm_num)) hi
  exact ((P.contDiffOn_inv i).contDiffAt ((P.isOpen_image i).mem_nhds hmem)).comp t
    hsh.contDiffAt

include h

/-- At a double point of the squeezed shadow a strand below meets one above over one square. -/
theorem double_squeeze {u : ℝ} (hu : u ∈ Ico (0 : ℝ) 1) {j j' : Fin M.numComponents} {t t' : ℝ}
    (he : shadowPoint (P.squeeze u (M.curve j t)) = shadowPoint (P.squeeze u (M.curve j' t')))
    (hne : ¬(j = j' ∧ ∃ z : ℤ, t' = t + z)) :
    ∃ i, M.curve j t ∈ P.over i 2 ∧ M.curve j' t' ∈ P.over i 2 ∧
      (M.curve j t 2 < P.level i ↔ P.level i < M.curve j' t' 2) := by
  have hmem : ∀ i {x y : EuclideanSpace ℝ (Fin 3)},
      shadowPoint (P.squeeze u x) = shadowPoint (P.squeeze u y) → x ∈ P.over i 2 →
        y ∈ P.over i 2 := fun i x y hxy hx => P.over_of_squeeze_mem_over hu (by
    obtain ⟨z, hz, hzx⟩ := P.squeeze_mem_over hu hx
    exact ⟨z, hz, hzx.trans hxy⟩)
  have hdouble : M.shadow j t = M.shadow j' t' →
      ∃ i, M.curve j t ∈ P.over i 1 ∧ (M.curve j t 2 < P.level i ↔ P.level i < M.curve j' t' 2) :=
    fun e => h.double j j' t t' e hne
  by_cases hx : ∃ i, M.curve j t ∈ P.over i 2
  · obtain ⟨i, hi⟩ := hx
    have hi' := hmem i he hi
    refine ⟨i, hi, hi', ?_⟩
    rcases (h.level_ne i j t hi).lt_or_gt with hl | hl <;>
      rcases (h.level_ne i j' t' hi').lt_or_gt with hl' | hl'
    rotate_left
    · exact iff_of_true hl hl'
    · exact iff_of_false hl.asymm hl'.asymm
    rotate_left
    all_goals
      have e := (P.squareSqueeze_coord_eq_iff hu hi hi').1 he
      rw [decide_eq_decide.2 (show P.level i < M.curve j t 2 ↔ P.level i < M.curve j' t' 2 from
        by constructor <;> intro _ <;> linarith)] at e
      have e' := injective_squareSqueeze hu _ e
      have hM : M.shadow j t = M.shadow j' t' :=
        (P.coord_mem (by norm_num) hi).2.symm.trans
          ((congrArg (P.map i) e').trans (P.coord_mem (by norm_num) hi').2)
      obtain ⟨i₁, hi₁, hiff⟩ := hdouble hM
      have : i₁ = i := by
        by_contra hne'
        exact disjoint_left.1 (P.disjoint hne')
          (image_mono (fun z hz => PlumbingCharts.mem_closedSquare_iff.2
            ⟨(PlumbingCharts.mem_closedSquare_iff.1 hz).1.trans one_le_two,
              (PlumbingCharts.mem_closedSquare_iff.1 hz).2.trans one_le_two⟩) hi₁) hi
      subst this
      exact hiff
  · have hy : ∀ i, M.curve j' t' ∉ P.over i 2 := fun i hi =>
      not_exists.1 hx i (hmem i he.symm hi)
    rw [P.squeeze_of_notMem u (not_exists.1 hx), P.squeeze_of_notMem u hy] at he
    obtain ⟨i, hi, -⟩ := hdouble he
    exact absurd ⟨i, image_mono (fun z hz => PlumbingCharts.mem_closedSquare_iff.2
      ⟨(PlumbingCharts.mem_closedSquare_iff.1 hz).1.trans one_le_two,
        (PlumbingCharts.mem_closedSquare_iff.1 hz).2.trans one_le_two⟩) hi⟩ hx

/-- The squeezed coordinates of a strand below in the middle strip. -/
theorem squareSqueeze_below {u : ℝ} {j : Fin M.numComponents} {t : ℝ} {i : Fin n}
    (hi : M.curve j t ∈ P.over i 2) (hl : M.curve j t 2 < P.level i)
    (hv : |(P.coord i (M.curve j t)).2| ≤ 1) :
    squareSqueeze u (decide (P.level i < M.curve j t 2)) (P.coord i (M.curve j t)) =
      ((1 - u) * (P.coord i (M.curve j t)).1, (P.coord i (M.curve j t)).2) := by
  rw [decide_eq_false hl.asymm, squareSqueeze_of_abs_le u false
    ((h.below_strip i j t hi hl hv).le.trans (by norm_num)) (hv.trans (by norm_num))]
  rfl

/-- The squeezed coordinates of a strand above in the middle strip. -/
theorem squareSqueeze_above {u : ℝ} {j : Fin M.numComponents} {t : ℝ} {i : Fin n}
    (hi : M.curve j t ∈ P.over i 2) (hl : P.level i < M.curve j t 2)
    (hv : |(P.coord i (M.curve j t)).1| ≤ 1) :
    squareSqueeze u (decide (P.level i < M.curve j t 2)) (P.coord i (M.curve j t)) =
      ((P.coord i (M.curve j t)).1, (1 - u) * (P.coord i (M.curve j t)).2) := by
  rw [decide_eq_true hl, squareSqueeze_of_abs_le u true (hv.trans (by norm_num))
    ((h.above_strip i j t hi hl hv).le.trans (by norm_num))]
  rfl

/-- A strand below and a strand above have one squeezed shadow exactly when their coordinates in
the middle strips are related by the contraction. -/
theorem shadow_squeeze_eq_iff {u : ℝ} (hu : u ∈ Ico (0 : ℝ) 1) {j j' : Fin M.numComponents}
    {t s : ℝ} {i : Fin n} (hi : M.curve j t ∈ P.over i 2) (hi' : M.curve j' s ∈ P.over i 2)
    (hl : M.curve j t 2 < P.level i) (hl' : P.level i < M.curve j' s 2) :
    shadowPoint (P.squeeze u (M.curve j t)) = shadowPoint (P.squeeze u (M.curve j' s)) ↔
      |(P.coord i (M.curve j t)).2| ≤ 1 ∧ |(P.coord i (M.curve j' s)).1| ≤ 1 ∧
        (P.coord i (M.curve j t)).2 = (1 - u) * (P.coord i (M.curve j' s)).2 ∧
        (P.coord i (M.curve j' s)).1 = (1 - u) * (P.coord i (M.curve j t)).1 := by
  set a := P.coord i (M.curve j t) with ha
  set b := P.coord i (M.curve j' s) with hb
  rw [P.squareSqueeze_coord_eq_iff hu hi hi']
  constructor
  · intro e
    have hε : 0 < 1 - u ∧ 1 - u ≤ 1 := ⟨sub_pos.2 hu.2, sub_le_self _ hu.1⟩
    have hax : (squareSqueeze u (decide (P.level i < M.curve j t 2)) a).2 = a.2 := by
      rw [decide_eq_false hl.asymm]; rfl
    have hby : (squareSqueeze u (decide (P.level i < M.curve j' s 2)) b).1 = b.1 := by
      rw [decide_eq_true hl']; rfl
    by_cases hv : |a.2| ≤ 1
    · have e' := h.squareSqueeze_below (u := u) hi hl hv
      rw [← ha] at e'
      have hb1 : b.1 = (1 - u) * a.1 := by rw [← hby, ← e, e']
      have hb1' : |b.1| ≤ 1 := by
        rw [hb1, abs_mul, abs_of_pos hε.1]
        exact mul_le_one₀ hε.2 (abs_nonneg _) (h.below_strip i j t hi hl hv).le
      have e'' := h.squareSqueeze_above (u := u) hi' hl' hb1'
      rw [← hb] at e''
      exact ⟨hv, hb1', by rw [← hax, e, e''], hb1⟩
    · exfalso
      by_cases hw : |b.1| ≤ 1
      · have e'' := h.squareSqueeze_above (u := u) hi' hl' hw
        rw [← hb] at e''
        refine hv ?_
        rw [← hax, e, e'', abs_mul, abs_of_pos hε.1]
        exact mul_le_one₀ hε.2 (abs_nonneg _) (h.above_strip i j' s hi' hl' hw).le
      · obtain ⟨below, hc⟩ := h.corner i
        have ha1 : 1 < |a.1| := lt_of_lt_of_le (not_le.1 hw) (by
          rw [← hby, ← e]; exact (abs_squareSqueeze_le hu _ a).1)
        have hb2 : 1 < |b.2| := lt_of_lt_of_le (not_le.1 hv) (by
          rw [← hax, e]; exact (abs_squareSqueeze_le hu _ b).2)
        have h1 := (hc j t hi ha1 (not_le.1 hv)).1 hl
        exact hl'.asymm ((hc j' s hi' (not_le.1 hw) hb2).2 h1)
  · rintro ⟨hv, hw, e1, e2⟩
    rw [h.squareSqueeze_below hi hl hv, h.squareSqueeze_above hi' hl' hw, ← ha, ← hb, e1, e2]

/-- A strand below has the shadow of a circle of a dot exactly when it is in its middle strip at
the place of the circle. -/
theorem shadow_squeeze_eq_dot_iff {u : ℝ} (hu : u ∈ Ico (0 : ℝ) 1) {j : Fin M.numComponents}
    {t θ : ℝ} {i : Fin n} (hi : M.curve j t ∈ P.over i 2) (hl : M.curve j t 2 < P.level i) :
    shadowPoint (P.squeeze u (M.curve j t)) = shadowPoint (P.dot u i θ) ↔
      |(P.coord i (M.curve j t)).2| ≤ 1 ∧
        (P.coord i (M.curve j t)).2 = (dotShape u θ).2 ∧
        (P.coord i (M.curve j t)).1 = dotOffset (2 * Real.pi * θ) := by
  have hdot : dotShape u θ ∈ closedSquare 2 := PlumbingCharts.mem_closedSquare_iff.2
    ⟨(dotShape_mem hu θ).1.trans (by norm_num), (dotShape_mem hu θ).2.trans (by norm_num)⟩
  rw [(P.coord_dot hu i θ).2, shadowPoint, P.squeeze_of_over u hi]
  constructor
  · intro e
    have e' := P.injOn_map i (PlumbingCharts.closedSquare_subset (by norm_num)
      (PlumbingCharts.squareSqueeze_mem hu _ (P.coord_mem (by norm_num) hi).1))
      (PlumbingCharts.closedSquare_subset (by norm_num) hdot) e
    have hv : |(P.coord i (M.curve j t)).2| ≤ 1 := by
      have := (dotShape_mem hu θ).2
      rw [← e', decide_eq_false hl.asymm] at this
      exact this
    rw [h.squareSqueeze_below hi hl hv] at e'
    exact ⟨hv, (Prod.ext_iff.1 e').2,
      mul_left_cancel₀ (sub_pos.2 hu.2).ne' (Prod.ext_iff.1 e').1⟩
  · rintro ⟨hv, e1, e2⟩
    rw [h.squareSqueeze_below hi hl hv, e1, e2]
    rfl

/-- Close to the end of the squeeze no strand above has the shadow of a circle. -/
theorem shadow_squeeze_ne_dot {u : ℝ} (hu : u ∈ Ioo (3 / 4 : ℝ) 1) {j : Fin M.numComponents}
    {t θ : ℝ} {i : Fin n} (hi : M.curve j t ∈ P.over i 2) (hl : P.level i < M.curve j t 2) :
    shadowPoint (P.squeeze u (M.curve j t)) ≠ shadowPoint (P.dot u i θ) := by
  have hu' : u ∈ Ico (0 : ℝ) 1 := ⟨by linarith [hu.1], hu.2⟩
  intro e
  rw [(P.coord_dot hu' i θ).2, shadowPoint, P.squeeze_of_over u hi] at e
  have e' := P.injOn_map i (PlumbingCharts.closedSquare_subset (by norm_num)
    (PlumbingCharts.squareSqueeze_mem hu' _ (P.coord_mem (by norm_num) hi).1))
    (PlumbingCharts.closedSquare_subset (r := 2) (by norm_num)
      (PlumbingCharts.mem_closedSquare_iff.2 ⟨(dotShape_mem hu' θ).1.trans (by norm_num),
        (dotShape_mem hu' θ).2.trans (by norm_num)⟩)) e
  have e0 : (P.coord i (M.curve j t)).1 = (dotShape u θ).1 := by
    rw [← e', decide_eq_true hl]; rfl
  have hw : |(P.coord i (M.curve j t)).1| ≤ 1 := by
    rw [e0, dotShape, abs_mul, abs_of_pos (sub_pos.2 hu.2)]
    nlinarith [abs_dotOffset_le (2 * Real.pi * θ), abs_nonneg (dotOffset (2 * Real.pi * θ)), hu.1,
      hu.2]
  rw [h.squareSqueeze_above hi hl hw] at e'
  have e2 : (P.coord i (M.curve j t)).2 = 3 / 2 * u + Real.cos (2 * Real.pi * θ) / 8 :=
    mul_left_cancel₀ (sub_pos.2 hu.2).ne' (congrArg Prod.snd e')
  have := abs_lt.1 (h.above_strip i j t hi hl hw)
  linarith [Real.neg_one_le_cos (2 * Real.pi * θ), this.2, hu.1]

end IsPlumbed

end HandleCalculus
