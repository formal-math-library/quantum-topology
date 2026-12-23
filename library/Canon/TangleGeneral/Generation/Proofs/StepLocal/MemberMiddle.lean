import Canon.TangleGeneral.Generation.Proofs.StepLocal.MemberCurve
import Canon.TangleGeneral.Generation.Proofs.StepLocal.MemberFamily

/-!
# Members of families between their outer intervals

The points of a family of members between the outer intervals in all directions behave as a
compact set over the parameters.  As the later times move freely over an interval, for each point
of a member there is one between the intervals, with the height between them nearest to its own.

## Main results

* `TangleGeneral.Generation.eventually_forall_middle`: compactness between the outer intervals.
* `TangleGeneral.Generation.exists_middle_part`: points between the outer intervals.
-/

open Set Filter Canon.Bordism HigherBord
open scoped Topology

noncomputable section

namespace TangleGeneral.Generation

variable {k : ℕ} {K : Fin (k + 1) → ℕ} {P : Type} [TopologicalSpace P]
  {n : ℕ} {v : P → FamilyMember (k + 1) 1 K}

/-- The times between the outer intervals of a member. -/
def middleTimes (μ : FamilyMember (k + 1) 1 K) : Set (Fin (k + 1) → ℝ) :=
  {t | ∀ i, t i ∈ Icc (μ.hi i 0) (μ.lo i (Fin.last _))}

/-- A point of a member lies inside its box. -/
theorem mem_box_member (hv : IsMemberFamily n v) {x : P} {e : Canon.Bordism.Ambient (k + 1)}
    (he : e ∈ (v x).part 0) (i : Fin (k + 1)) :
    e.2 i ∈ Ioo ((v x).lo i 0) ((v x).hi i (Fin.last _)) := by
  obtain ⟨F, rfl⟩ := hv
  obtain ⟨N, hN⟩ := F.isFamily 0
  exact hN.mem_box (e, x) he i

/-- The positions of a family in times within given bounds lie in one compact set. -/
theorem exists_isCompact_times (hv : IsMemberFamily n v) (l u : Fin (k + 1) → ℝ) :
    ∃ C : Set (Canon.Bordism.Ambient (k + 1)), IsCompact C ∧ (∀ e ∈ C, e.2 ∈ Icc l u) ∧
      ∀ q, ∀ e ∈ (v q).part 0, e.2 ∈ Icc l u → e ∈ C := by
  obtain ⟨F, rfl⟩ := hv
  obtain ⟨N, hN⟩ := F.isFamily 0
  choose b hb using fun j : ℕ ↦
    isBounded_iff_forall_norm_le.1 (Bornology.forall_isBounded_image_eval_iff.2 hN.bounded j)
  refine ⟨Set.pi univ (fun j ↦ Metric.closedBall (0 : ℝ) (b j)) ×ˢ Icc l u,
    (isCompact_univ_pi fun j ↦ isCompact_closedBall _ _).prod isCompact_Icc, fun e he ↦ he.2,
    fun q e he ht ↦ ⟨fun j _ ↦ mem_closedBall_zero_iff.2
      (hb j _ ⟨e.1, ⟨(e, q), he, rfl⟩, rfl⟩), ht⟩⟩

/-- A point inside the box which is not in a member is not in the nearby ones. -/
theorem eventually_notMem_part (hv : IsMemberFamily n v) {x : P}
    {e : Canon.Bordism.Ambient (k + 1)} (he : e ∉ (v x).part 0)
    (hbox : ∀ i, e.2 i ∈ Ioo ((v x).lo i 0) ((v x).hi i (Fin.last _))) :
    ∀ᶠ p in 𝓝 (e, x), p.1 ∉ (v p.2).part 0 := by
  obtain ⟨F, rfl⟩ := hv
  obtain ⟨N, hN⟩ := F.isFamily 0
  have h : (e, x) ∉ closure (F.part 0) := fun h ↦ he (hN.isClosed (e, x) h hbox)
  exact Filter.mem_of_superset (isClosed_closure.isOpen_compl.mem_nhds h)
    fun p hp hpM ↦ hp (subset_closure hpM)

/-- The ends of the intervals of a family are continuous. -/
theorem continuous_lo_hi (hv : IsMemberFamily n v) (i : Fin (k + 1)) (j : Fin (K i + 1)) :
    Continuous (fun q ↦ (v q).lo i j) ∧ Continuous fun q ↦ (v q).hi i j := by
  obtain ⟨F, rfl⟩ := hv
  exact ⟨(F.grid.lo i j).continuous, (F.grid.hi i j).continuous⟩

/-- The intervals of a member have positive length, and the outer ones bound the others. -/
theorem lo_lt_hi_member (hv : IsMemberFamily n v) (q : P) (i : Fin (k + 1)) (j : Fin (K i + 1)) :
    (v q).lo i j < (v q).hi i j ∧ (v q).lo i 0 ≤ (v q).lo i j ∧
      (v q).hi i j ≤ (v q).hi i (Fin.last _) := by
  obtain ⟨F, rfl⟩ := hv
  exact ⟨F.grid.lo_lt_hi i j q, F.grid.monotone_lo i q (Fin.zero_le _),
    F.grid.monotone_hi i q (Fin.le_last _)⟩

/-- **Compactness between the intervals**: a property of the points near those of one member
between its outer intervals holds at all such points of the nearby members. -/
theorem eventually_forall_middle (hv : IsMemberFamily n v) {x : P}
    {R : Canon.Bordism.Ambient (k + 1) → P → Prop}
    (h : ∀ e ∈ (v x).part 0, e.2 ∈ middleTimes (v x) →
      ∀ᶠ p in 𝓝 (e, x), p.1 ∈ (v p.2).part 0 → R p.1 p.2) :
    ∀ᶠ q in 𝓝 x, ∀ e ∈ (v q).part 0, e.2 ∈ middleTimes (v q) → R e q := by
  let l : Fin (k + 1) → ℝ := fun i ↦ ((v x).lo i 0 + (v x).hi i 0) / 2
  let u : Fin (k + 1) → ℝ := fun i ↦ ((v x).lo i (Fin.last _) + (v x).hi i (Fin.last _)) / 2
  have hl : ∀ i, (v x).lo i 0 < l i ∧ l i < (v x).hi i 0 := fun i ↦
    ⟨by have := (lo_lt_hi_member hv x i 0).1; simp only [l]; linarith,
      by have := (lo_lt_hi_member hv x i 0).1; simp only [l]; linarith⟩
  have hu : ∀ i, (v x).lo i (Fin.last _) < u i ∧ u i < (v x).hi i (Fin.last _) := fun i ↦
    ⟨by have := (lo_lt_hi_member hv x i (Fin.last _)).1; simp only [u]; linarith,
      by have := (lo_lt_hi_member hv x i (Fin.last _)).1; simp only [u]; linarith⟩
  obtain ⟨C, hC, hCt, hCmem⟩ := exists_isCompact_times hv l u
  have hins : ∀ᶠ q in 𝓝 x, ∀ i, l i ≤ (v q).hi i 0 ∧ (v q).lo i (Fin.last _) ≤ u i :=
    eventually_all.2 fun i ↦
      ((continuous_lo_hi hv i 0).2.continuousAt.eventually (le_mem_nhds (hl i).2)).and
        ((continuous_lo_hi hv i _).1.continuousAt.eventually (ge_mem_nhds (hu i).1))
  have hall : ∀ e ∈ C, ∀ᶠ p in 𝓝 (e, x),
      p.1 ∈ (v p.2).part 0 → p.1.2 ∈ middleTimes (v p.2) → R p.1 p.2 := by
    intro e he
    by_cases hmid : e.2 ∈ middleTimes (v x)
    · by_cases hm : e ∈ (v x).part 0
      · exact (h e hm hmid).mono fun p hp hpm _ ↦ hp hpm
      · refine (eventually_notMem_part hv hm fun i ↦ ?_).mono fun p hp hpm ↦ absurd hpm hp
        exact ⟨((hl i).1.trans (hl i).2).trans_le (hmid i).1,
          ((hmid i).2).trans_lt ((hu i).1.trans (hu i).2)⟩
    · obtain ⟨i, hi⟩ := not_forall.1 hmid
      have hci : ContinuousAt (fun p : Canon.Bordism.Ambient (k + 1) × P ↦ p.1.2 i) (e, x) :=
        ((continuous_apply i).comp (continuous_snd.comp continuous_fst)).continuousAt
      rcases not_and_or.1 hi with hi | hi
      · refine ((hci.prodMk ((continuous_lo_hi hv i 0).2.comp continuous_snd).continuousAt)
          |>.eventually ((isOpen_lt continuous_fst continuous_snd).mem_nhds
            (not_le.1 hi))).mono fun p hp _ hpm ↦ absurd (hpm i).1 (not_le.2 hp)
      · refine ((hci.prodMk ((continuous_lo_hi hv i _).1.comp continuous_snd).continuousAt)
          |>.eventually ((isOpen_lt continuous_snd continuous_fst).mem_nhds
            (not_le.1 hi))).mono fun p hp _ hpm ↦ absurd (hpm i).2 (not_le.2 hp)
  filter_upwards [hC.eventually_forall_of_forall_eventually
    (P := fun q e ↦ e ∈ (v q).part 0 → e.2 ∈ middleTimes (v q) → R e q)
    (fun e he ↦ (continuous_swap.tendsto (x, e)).eventually (hall e he)), hins]
      with q hq hi e hem hmid
  exact hq e (hCmem q e hem ⟨fun i ↦ (hi i).1.trans (hmid i).1,
    fun i ↦ (hmid i).2.trans (hi i).2⟩) hem hmid

/-- The part of a member within bounds inside its box is compact. -/
theorem isCompact_part_inter_pi_Icc (hv : IsMemberFamily n v) (x : P) {l u : Fin (k + 1) → ℝ}
    (h : ∀ i, (v x).lo i 0 < l i ∧ u i < (v x).hi i (Fin.last _)) :
    IsCompact ((v x).part 0 ∩ {y | y.2 ∈ univ.pi fun i ↦ Icc (l i) (u i)}) := by
  obtain ⟨F, rfl⟩ := hv
  obtain ⟨N, hN⟩ := F.isFamily 0
  have h' := ((hN.pull (.const Unit x)).proper
    ((isCompact_univ_pi fun i ↦ isCompact_Icc (a := l i) (b := u i)).prod isCompact_univ)
    fun p hp i ↦ ⟨(h i).1.trans_le (hp.1 i trivial).1,
      (hp.1 i trivial).2.trans_lt (h i).2⟩).image continuous_fst
  convert h' using 1
  ext y
  refine ⟨fun hy ↦ ⟨(y, ()), ⟨hy.1, hy.2, trivial⟩, rfl⟩, ?_⟩
  rintro ⟨⟨y, _⟩, ⟨hy, hyC, -⟩, rfl⟩
  exact ⟨hy, hyC⟩

/-- Moving a share `r` of the way to the nearest point of an interval leaves the share `1 - r` of
the distance to the interval. -/
private theorem abs_sub_clamp_add_mul {a b y r : ℝ} (hab : a ≤ b) (h₁ : r ≤ 1) :
    |y + r * (max a (min b y) - y) - max a (min b (y + r * (max a (min b y) - y)))| =
      (1 - r) * |y - max a (min b y)| := by
  have hc : max a (min b (y + r * (max a (min b y) - y))) = max a (min b y) := by
    rcases le_total y a with h | h
    · have e : max a (min b y) = a := max_eq_left ((min_le_right _ _).trans h)
      have h₂ : y + r * (a - y) ≤ a := by nlinarith
      rw [e, max_eq_left ((min_le_right _ _).trans h₂)]
    rcases le_total y b with h' | h'
    · rw [min_eq_right h', max_eq_right h, sub_self, mul_zero, add_zero, min_eq_right h',
        max_eq_right h]
    · have h₂ : b ≤ y + r * (b - y) := by nlinarith
      rw [min_eq_left h', max_eq_right hab, min_eq_left h₂, max_eq_right hab]
  rw [hc, show y + r * (max a (min b y) - y) - max a (min b y) =
    (1 - r) * (y - max a (min b y)) by ring, abs_mul, abs_of_nonneg (sub_nonneg.2 h₁)]

/-- A point of a member within bounds which contain the middle in the earlier directions, and are
kept by moving to it, but not between the intervals, is not the one nearest to the middle: a point
of the member in the bounds is nearer. -/
private theorem exists_part_dist_lt (hv : IsMemberFamily n v) {x : P}
    (hm : ∀ i, (v x).hi i 0 ≤ (v x).lo i (Fin.last _)) {l u : Fin (k + 1) → ℝ}
    (hlu : ∀ i : Fin k, l i.castSucc ≤ (v x).hi i.castSucc 0 ∧
      (v x).lo i.castSucc (Fin.last _) ≤ u i.castSucc)
    (hcu : ∀ i, ∀ t ∈ Icc (l i) (u i),
      max ((v x).hi i 0) (min ((v x).lo i (Fin.last _)) t) ∈ Icc (l i) (u i))
    {y : Canon.Bordism.Ambient (k + 1)} (hy : y ∈ (v x).part 0)
    (hyC : y.2 ∈ univ.pi fun i ↦ Icc (l i) (u i))
    (hmid : ¬ ∀ i, y.2 i ∈ Icc ((v x).hi i 0) ((v x).lo i (Fin.last _))) :
    ∃ z ∈ (v x).part 0, z.2 ∈ univ.pi (fun i ↦ Icc (l i) (u i)) ∧
      ∑ i, |z.2 i - max ((v x).hi i 0) (min ((v x).lo i (Fin.last _)) (z.2 i))| <
        ∑ i, |y.2 i - max ((v x).hi i 0) (min ((v x).lo i (Fin.last _)) (y.2 i))| := by
  set a : Fin (k + 1) → ℝ := fun i ↦ (v x).hi i 0
  set b : Fin (k + 1) → ℝ := fun i ↦ (v x).lo i (Fin.last _)
  let c : Fin (k + 1) → ℝ → ℝ := fun i t ↦ max (a i) (min (b i) t)
  obtain ⟨i₀, hi₀⟩ := not_forall.1 hmid
  -- the first direction in which the point is not strictly between the intervals
  have hex : ∃ i, y.2 i ∉ Ioo (a i) (b i) := ⟨i₀, fun h ↦ hi₀ (Ioo_subset_Icc_self h)⟩
  obtain ⟨i, hi, hfirst⟩ :=
    (wellFounded_lt (α := Fin (k + 1))).has_min {i | y.2 i ∉ Ioo (a i) (b i)} hex
  obtain ⟨j, hj⟩ : ∃ j, y.2 i ∈ Icc ((v x).lo i j) ((v x).hi i j) := by
    have hyb := mem_box_member hv hy i
    rcases not_and_or.1 hi with h | h
    · exact ⟨0, hyb.1.le, not_lt.1 h⟩
    · exact ⟨Fin.last _, not_lt.1 h, hyb.2.le⟩
  -- moving the later times towards the middle keeps the point in the bounds
  let U : Set (Canon.Bordism.Ambient (k + 1)) := {z | ∀ a', a' < i → z.2 a' ∈ Ioo (a a') (b a')}
  have hU : U ∈ 𝓝 y := eventually_all.2 fun a' ↦ eventually_imp_distrib_left.2 fun ha' ↦
    ((continuous_apply a').comp continuous_snd).continuousAt.eventually
      (isOpen_Ioo.mem_nhds (by_contra fun h ↦ hfirst a' h ha'))
  obtain ⟨r, ⟨z, hzU, hz, hzt⟩, hr0 : 0 < r, hr1 : r ≤ 1⟩ :=
    (((eventually_exists_times_eq hv hy hj hU fun i ↦ c i (y.2 i) - y.2 i).filter_mono
      nhdsWithin_le_nhds).and ((eventually_nhdsWithin_of_forall fun r hr ↦ hr).and
        (eventually_nhdsWithin_of_eventually_nhds (eventually_le_nhds one_pos)))).exists
      (f := 𝓝[>] (0 : ℝ))
  have hzC : z.2 ∈ univ.pi fun i ↦ Icc (l i) (u i) := fun a' _ ↦ by
    rcases lt_or_ge a' i with ha' | ha'
    · have h := hzU a' ha'
      induction a' using Fin.lastCases with
      | cast a' => exact ⟨(hlu a').1.trans h.1.le, h.2.le.trans (hlu a').2⟩
      | last => exact absurd ha' (Fin.le_last i).not_gt
    · rw [hzt a' ha']
      have h₁ := hyC a' trivial
      have h₂ := hcu a' _ h₁
      exact ⟨by nlinarith [h₁.1, h₂.1], by nlinarith [h₁.2, h₂.2]⟩
  have hd : ∀ a', |z.2 a' - c a' (z.2 a')| ≤ (1 - r) * |y.2 a' - c a' (y.2 a')| := fun a' ↦ by
    rcases lt_or_ge a' i with ha' | ha'
    · have h := hzU a' ha'
      rw [show c a' (z.2 a') = z.2 a' by
        simp only [c]; rw [min_eq_right h.2.le, max_eq_right h.1.le], sub_self, abs_zero]
      exact mul_nonneg (sub_nonneg.2 hr1) (abs_nonneg _)
    · rw [hzt a' ha']
      exact (abs_sub_clamp_add_mul (hm a') hr1).le
  have hpos : 0 < ∑ a', |y.2 a' - c a' (y.2 a')| :=
    Finset.sum_pos' (fun _ _ ↦ abs_nonneg _) ⟨i₀, Finset.mem_univ _, abs_pos.2 fun h ↦ hi₀ (by
      rw [sub_eq_zero.1 h]
      exact ⟨le_max_left _ _, max_le (hm i₀) (min_le_left _ _)⟩)⟩
  have h₂ := Finset.sum_le_sum fun a' (_ : a' ∈ Finset.univ) ↦ hd a'
  rw [← Finset.mul_sum] at h₂
  exact ⟨z, hz, hzC, by nlinarith⟩

/-- **Every point has a point between the intervals**, whose height is the one between the outer
intervals nearest to its own. -/
theorem exists_middle_part (hv : IsMemberFamily n v) {x : P}
    (hm : ∀ i, (v x).hi i 0 ≤ (v x).lo i (Fin.last _)) {e : Canon.Bordism.Ambient (k + 1)}
    (he : e ∈ (v x).part 0) :
    ∃ y ∈ (v x).part 0, y.2 ∈ middleTimes (v x) ∧ timeHeight y =
      max ((v x).hi (Fin.last k) 0) (min ((v x).lo (Fin.last k) (Fin.last _)) (timeHeight e)) := by
  set a : Fin (k + 1) → ℝ := fun i ↦ (v x).hi i 0
  set b : Fin (k + 1) → ℝ := fun i ↦ (v x).lo i (Fin.last _)
  let c : Fin (k + 1) → ℝ → ℝ := fun i t ↦ max (a i) (min (b i) t)
  let l : Fin (k + 1) → ℝ := Fin.lastCases (min (timeHeight e) (c (Fin.last k) (timeHeight e)))
    fun i ↦ min (e.2 i.castSucc) (a i.castSucc)
  let u : Fin (k + 1) → ℝ := Fin.lastCases (max (timeHeight e) (c (Fin.last k) (timeHeight e)))
    fun i ↦ max (e.2 i.castSucc) (b i.castSucc)
  have hlt := fun i j ↦ (lo_lt_hi_member hv x i j).1
  have hbox := mem_box_member hv he
  have hl : ∀ i, (v x).lo i 0 < l i ∧ u i < (v x).hi i (Fin.last _) := fun i ↦ by
    have h₁ := hbox i
    have h₂ : (v x).lo i 0 < a i := hlt i 0
    have h₃ : b i < (v x).hi i (Fin.last _) := hlt i _
    have h₄ : a i ≤ b i := hm i
    induction i using Fin.lastCases with
    | cast i =>
      simp only [l, u, Fin.lastCases_castSucc]
      exact ⟨lt_min h₁.1 h₂, max_lt h₁.2 h₃⟩
    | last =>
      simp only [l, u, Fin.lastCases_last, c]
      exact ⟨lt_min h₁.1 (h₂.trans_le (le_max_left _ _)),
        max_lt h₁.2 (max_lt (h₄.trans_lt h₃) ((min_le_left _ _).trans_lt h₃))⟩
  have hC := isCompact_part_inter_pi_Icc hv x hl
  have hcu : ∀ i t, t ∈ Icc (l i) (u i) → c i t ∈ Icc (l i) (u i) := fun i t ht ↦ by
    have h₄ : a i ≤ b i := hm i
    induction i using Fin.lastCases with
    | cast i =>
      simp only [l, u, Fin.lastCases_castSucc] at ht ⊢
      exact ⟨(min_le_right _ _).trans (le_max_left _ _),
        max_le (h₄.trans (le_max_right _ _)) ((min_le_left _ _).trans (le_max_right _ _))⟩
    | last =>
      simp only [l, u, Fin.lastCases_last, c, mem_Icc] at ht ⊢
      grind
  obtain ⟨y, ⟨hy, hyC⟩, hmin⟩ := hC.exists_isMinOn
    ⟨e, he, fun i _ ↦ by
      induction i using Fin.lastCases <;> simp [l, u, Fin.lastCases_castSucc, Fin.lastCases_last]⟩
    (f := fun y : Canon.Bordism.Ambient (k + 1) ↦ ∑ i, |y.2 i - c i (y.2 i)|)
    (by fun_prop)
  by_cases hmid : ∀ i, y.2 i ∈ Icc (a i) (b i)
  · refine ⟨y, hy, hmid, ?_⟩
    have h := hyC (Fin.last k) trivial
    have h' := hmid (Fin.last k)
    simp only [l, u, Fin.lastCases_last, c, mem_Icc] at h h'
    change y.2 (Fin.last k) = max (a _) (min (b _) _)
    grind
  obtain ⟨z, hz, hzC, hlt'⟩ := exists_part_dist_lt hv hm (l := l) (u := u)
    (fun i ↦ by simp [l, u, a, b, Fin.lastCases_castSucc]) hcu hy hyC hmid
  exact absurd hlt' (not_lt.2 (hmin ⟨hz, hzC⟩))

end TangleGeneral.Generation
