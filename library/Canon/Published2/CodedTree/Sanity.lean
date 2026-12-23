/-
Tests for trees coded by functions.
-/
import Canon.Published2.CodedTree
import Canon.Lemmas.Links2.CodedTree.CircleNorm

/-!
# Tests for trees coded by functions

The pseudo-distance of a continuous function is that of a real tree: any two points are joined by a
segment, and four points satisfy the four-point inequality.  The distance from a point of the circle
is a contour function, but not its double, nor a constant.
-/

namespace Published2.CodedTree.Sanity

open Filter Set
open scoped Topology

variable {f : ℝ → ℝ}

/-- The pseudo-distance is given by a lowest point between the two times. -/
theorem treeDist_eq {s t q : ℝ} (hq : q ∈ uIcc s t) (hmin : ∀ r ∈ uIcc s t, f q ≤ f r) :
    treeDist f s t = f s + f t - 2 * f q := by
  rw [treeDist, (show IsLeast (f '' uIcc s t) (f q) from
    ⟨mem_image_of_mem f hq, forall_mem_image.2 hmin⟩).csInf_eq]

/-- Between two times there is a lowest point. -/
theorem exists_lowest (hf : Continuous f) (s t : ℝ) : ∃ q ∈ uIcc s t,
    (∀ r ∈ uIcc s t, f q ≤ f r) ∧ treeDist f s t = f s + f t - 2 * f q := by
  obtain ⟨q, hq, hmin⟩ := (isCompact_uIcc (a := s) (b := t)).exists_isMinOn nonempty_uIcc
    hf.continuousOn
  exact ⟨q, hq, hmin, treeDist_eq hq hmin⟩

/-- The pseudo-distance vanishes for the pairs of times that give one point of the tree. -/
theorem treeDist_eq_zero_iff (hf : Continuous f) {s t : ℝ} :
    treeDist f s t = 0 ↔ treeSetoid f s t := by
  obtain ⟨q, hq, hmin, h⟩ := exists_lowest hf s t
  have hs := hmin s left_mem_uIcc
  have ht := hmin t right_mem_uIcc
  rw [h]
  constructor
  · intro h0
    refine ⟨by linarith, fun r hr => ?_⟩
    have := hmin r hr
    linarith
  · rintro ⟨h1, h2⟩
    have := h2 q hq
    linarith

theorem treeDist_comm (f : ℝ → ℝ) (s t : ℝ) : treeDist f s t = treeDist f t s := by
  rw [treeDist, treeDist, uIcc_comm, add_comm (f s)]

theorem treeDist_nonneg (hf : Continuous f) (s t : ℝ) : 0 ≤ treeDist f s t := by
  obtain ⟨q, hq, hmin, h⟩ := exists_lowest hf s t
  have hs := hmin s left_mem_uIcc
  have ht := hmin t right_mem_uIcc
  linarith

/-- The lowest height between two times is at least one of those on the way through a third. -/
theorem min_le_sInf (hf : Continuous f) (s t u : ℝ) :
    min (sInf (f '' uIcc s u)) (sInf (f '' uIcc u t)) ≤ sInf (f '' uIcc s t) := by
  have hb : ∀ a b : ℝ, BddBelow (f '' uIcc a b) := fun a b =>
    (isCompact_uIcc.image hf).bddBelow
  refine le_csInf (nonempty_uIcc.image f) (forall_mem_image.2 fun r hr => ?_)
  rcases uIcc_subset_uIcc_union_uIcc (b := u) hr with hr | hr
  · exact (min_le_left _ _).trans (csInf_le (hb s u) (mem_image_of_mem f hr))
  · exact (min_le_right _ _).trans (csInf_le (hb u t) (mem_image_of_mem f hr))

/-- The triangle inequality. -/
theorem treeDist_triangle (hf : Continuous f) (s t u : ℝ) :
    treeDist f s u ≤ treeDist f s t + treeDist f t u := by
  have hb : ∀ a b : ℝ, BddBelow (f '' uIcc a b) := fun a b =>
    (isCompact_uIcc.image hf).bddBelow
  have h1 := csInf_le (hb s t) (mem_image_of_mem f right_mem_uIcc)
  have h2 := csInf_le (hb t u) (mem_image_of_mem f left_mem_uIcc)
  unfold treeDist
  rcases min_le_iff.1 (min_le_sInf hf s u t) with h | h <;> linarith

/-- The four-point inequality of a tree. -/
theorem treeDist_four_point (hf : Continuous f) (s t u v : ℝ) :
    treeDist f s t + treeDist f u v ≤
      max (treeDist f s u + treeDist f t v) (treeDist f s v + treeDist f t u) := by
  have h1 := min_le_sInf hf s t u
  have h2 := min_le_sInf hf s t v
  have h3 := min_le_sInf hf u v s
  have h4 := min_le_sInf hf u v t
  rw [uIcc_comm u t] at h1 h4
  rw [uIcc_comm v t] at h2
  rw [uIcc_comm u s] at h3
  unfold treeDist
  rw [min_le_iff] at h1 h2 h3 h4
  rw [le_max_iff]
  by_contra! h
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3 <;>
    rcases h4 with h4 | h4 <;> linarith

/-- From a time `s` the tree goes down to every height that `f` has not passed. -/
theorem exists_descent (hf : Continuous f) {s t q a : ℝ} (hq : q ∈ uIcc s t)
    (hmin : ∀ r ∈ uIcc s t, f q ≤ f r) (ha : 0 ≤ a) (haq : a ≤ f s - f q) :
    ∃ r, treeDist f s r = a ∧ treeDist f r t = treeDist f s t - a := by
  have hK : IsCompact (uIcc s q ∩ {r | f r ≤ f s - a}) :=
    isCompact_uIcc.inter_right (isClosed_le hf continuous_const)
  obtain ⟨r, ⟨hr, hra⟩, hfirst⟩ := hK.exists_isMinOn ⟨q, right_mem_uIcc, by simp; linarith⟩
    (f := fun r => |r - s|) (by fun_prop)
  have hone : ∀ r' ∈ uIcc s r, f r' ≤ f s - a → r' = r := fun r' hr' hle => by
    have h : |r - s| ≤ |r' - s| := hfirst ⟨uIcc_subset_uIcc_left hr hr', hle⟩
    rcases mem_uIcc.1 hr' with h' | h'
    · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)] at h
      linarith
    · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)] at h
      linarith
  have hra' : f r = f s - a := by
    obtain ⟨r', hr', h⟩ := intermediate_value_uIcc (hf.continuousOn (s := uIcc s r))
      (mem_uIcc.2 (Or.inr ⟨hra, by linarith⟩))
    rwa [hone r' hr' h.le] at h
  refine ⟨r, ?_, ?_⟩
  · rw [treeDist_eq right_mem_uIcc fun r' hr' => ?_]
    · linarith
    · by_contra! h
      rw [hone r' hr' (by linarith)] at h
      exact h.false
  · have hqr : q ∈ uIcc r t := by
      rw [mem_uIcc] at hq hr ⊢
      rcases hq with hq | hq <;> rcases hr with hr | hr <;>
        first
        | exact Or.inl ⟨by linarith, by linarith⟩
        | exact Or.inr ⟨by linarith, by linarith⟩
    rw [treeDist_eq hqr fun r' hr' => hmin r' (uIcc_subset_uIcc_right
      (uIcc_subset_uIcc_left hq hr) hr'), treeDist_eq hq hmin]
    linarith

/-- Any two points of the tree are joined by a segment. -/
theorem exists_between (hf : Continuous f) {s t a : ℝ} (ha : 0 ≤ a) (hat : a ≤ treeDist f s t) :
    ∃ r, treeDist f s r = a ∧ treeDist f r t = treeDist f s t - a := by
  obtain ⟨q, hq, hmin, h⟩ := exists_lowest hf s t
  rcases le_total a (f s - f q) with haq | haq
  · exact exists_descent hf hq hmin ha haq
  · obtain ⟨r, h1, h2⟩ := exists_descent hf (s := t) (t := s) (a := treeDist f s t - a)
      (uIcc_comm s t ▸ hq) (fun r hr => hmin r (uIcc_comm s t ▸ hr)) (by linarith) (by linarith)
    refine ⟨r, ?_, treeDist_comm f r t ▸ h1⟩
    rw [treeDist_comm f s r, h2, treeDist_comm f t s]
    ring

/-- The tree of an increasing function is a line. -/
theorem treeDist_id (s t : ℝ) : treeDist id s t = |s - t| := by
  rcases le_total s t with h | h
  · rw [treeDist_eq left_mem_uIcc fun r hr => (uIcc_of_le h ▸ hr).1, abs_of_nonpos (by linarith)]
    simp only [id]
    ring
  · rw [treeDist_eq right_mem_uIcc fun r hr => (uIcc_of_ge h ▸ hr).1, abs_of_nonneg (by linarith)]
    simp only [id]
    ring

/-- The two sides of a hill are glued to each other. -/
theorem treeDist_hill (t : ℝ) : treeDist (fun t => -|t|) (-t) t = 0 := by
  rw [treeDist_eq (f := fun t => -|t|) right_mem_uIcc fun r hr => neg_le_neg ?_]
  · rw [abs_neg]
    ring
  · rcases mem_uIcc.1 hr with h | h
    · exact abs_le_abs h.2 (by linarith)
    · exact (abs_neg t) ▸ abs_le_abs h.2 (by linarith)

/-- The two sides of a hill give the same points of the tree. -/
theorem treeSetoid_hill (t : ℝ) : treeSetoid (fun t : ℝ => -|t|) (-t) t :=
  (treeDist_eq_zero_iff (by fun_prop)).1 (treeDist_hill t)

/-- The two sides of a valley are different branches. -/
theorem treeDist_valley (t : ℝ) : treeDist (fun t => |t|) (-t) t = 2 * |t| := by
  rw [treeDist_eq (q := 0) (mem_uIcc.2 ?_) fun r _ => by simp]
  · rw [abs_neg, abs_zero]
    ring
  · rcases le_total 0 t with h | h
    · exact Or.inl ⟨by linarith, h⟩
    · exact Or.inr ⟨h, by linarith⟩

/-! ### Contour functions -/

/-- The distance from a point is a contour function on the circle, that of a segment with the root
at one of its ends. -/
theorem isContour_norm : IsContour fun x : UnitAddCircle => ‖x‖ :=
  ⟨continuous_norm, norm_nonneg, ⟨0, norm_zero⟩, UnitAddCircle.exists_norm_add_eq⟩

/-- With another constant added it is no contour function, as the minimum is not zero. -/
theorem isContour_norm_add_iff {c : ℝ} : IsContour (fun x : UnitAddCircle => ‖x‖ + c) ↔ c = 0 := by
  constructor
  · rintro ⟨-, h, ⟨x, hx⟩, -⟩
    have h0 := h 0
    rw [norm_zero] at h0
    linarith [norm_nonneg x]
  · rintro rfl
    simpa using isContour_norm

/-- Twice the distance from a point is no contour function, as its slopes are `2` and `-2`. -/
theorem not_isContour_two_mul_norm : ¬ IsContour fun x : UnitAddCircle => 2 * ‖x‖ := by
  rintro ⟨-, -, -, s, hs, h⟩
  obtain ⟨s', hs', h'⟩ := UnitAddCircle.exists_norm_add_eq
  obtain ⟨x, -, hx⟩ := (UnitAddCircle.infinite.sdiff (hs.union hs')).nonempty
  obtain ⟨σ, hσ⟩ := h x fun hx' => hx (.inl hx')
  obtain ⟨σ', hσ'⟩ := h' x fun hx' => hx (.inr hx')
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 (hσ.and hσ')
  have h1 := hball (y := ε / 2) (by
    rw [dist_zero_right, Real.norm_of_nonneg (by linarith)]
    linarith)
  rw [h1.2] at h1
  rcases Int.units_eq_one_or σ with rfl | rfl <;> rcases Int.units_eq_one_or σ' with rfl | rfl <;>
    norm_num at h1 <;> linarith

/-- A constant function is no contour function. -/
theorem not_isContour_zero : ¬ IsContour fun _ : UnitAddCircle => (0 : ℝ) := by
  rintro ⟨-, -, -, s, hs, h⟩
  obtain ⟨x, -, hx⟩ := (UnitAddCircle.infinite.sdiff hs).nonempty
  obtain ⟨σ, hσ⟩ := h x hx
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hσ
  have := hball (y := ε / 2) (by
    rw [dist_zero_right, Real.norm_of_nonneg (by linarith)]
    linarith)
  rcases Int.units_eq_one_or σ with rfl | rfl <;> simp at this <;> linarith

/-- The tree of the distance from a point of the circle is the circle folded to a segment. -/
theorem circleSetoid_norm_iff {x y : UnitAddCircle} :
    circleSetoid (fun x : UnitAddCircle => ‖x‖) x y ↔ x = y ∨ x = -y := by
  have hfold : ∀ r : ℝ, 0 ≤ r → r ≤ 1 / 2 →
      circleSetoid (fun x : UnitAddCircle => ‖x‖) (-r : ℝ) r := fun r h0 h1 => by
    refine ⟨1 - r, r, ?_, rfl, ?_, fun q hq => ?_⟩
    · rw [AddCircle.coe_sub, AddCircle.coe_period, zero_sub, AddCircle.coe_neg]
    · show ‖((1 - r : ℝ) : UnitAddCircle)‖ = ‖(r : UnitAddCircle)‖
      rw [AddCircle.coe_sub, AddCircle.coe_period, zero_sub, norm_neg]
    · show ‖((1 - r : ℝ) : UnitAddCircle)‖ ≤ ‖(q : UnitAddCircle)‖
      rw [uIcc_of_ge (by linarith)] at hq
      rw [AddCircle.coe_sub, AddCircle.coe_period, zero_sub, norm_neg,
        UnitAddCircle.norm_coe_of_abs_le (abs_le.2 ⟨by linarith, h1⟩), abs_of_nonneg h0]
      rcases le_total q (1 / 2) with h | h
      · rw [UnitAddCircle.norm_coe_of_abs_le (abs_le.2 ⟨by linarith [hq.1], h⟩),
          abs_of_nonneg (by linarith [hq.1])]
        exact hq.1
      · rw [← sub_zero (q : UnitAddCircle), ← AddCircle.coe_period 1, ← AddCircle.coe_sub,
          UnitAddCircle.norm_coe_of_abs_le (abs_le.2 ⟨by linarith, by linarith [hq.2]⟩),
          abs_of_nonpos (by linarith [hq.2])]
        linarith [hq.2]
  constructor
  · rintro ⟨s, t, rfl, rfl, h, -⟩
    obtain ⟨r, hr, hr'⟩ := UnitAddCircle.exists_coe_eq s
    obtain ⟨q, hq, hq'⟩ := UnitAddCircle.exists_coe_eq t
    have h : ‖(s : UnitAddCircle)‖ = ‖(t : UnitAddCircle)‖ := h
    rw [← hr, ← hq, UnitAddCircle.norm_coe_of_abs_le hr', UnitAddCircle.norm_coe_of_abs_le hq'] at h
    rw [← hr, ← hq]
    rcases abs_eq_abs.1 h with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (AddCircle.coe_neg 1)
  · rintro (rfl | rfl)
    · exact (circleSetoid _).refl x
    · obtain ⟨r, rfl, hr⟩ := UnitAddCircle.exists_coe_eq y
      rw [← AddCircle.coe_neg]
      rcases le_total 0 r with h | h
      · exact hfold r h (abs_le.1 hr).2
      · refine (circleSetoid _).symm ?_
        have := hfold (-r) (by linarith) (by linarith [(abs_le.1 hr).1])
        rwa [neg_neg] at this

/-- Points on two different hills are not identified, though they have the same height. -/
theorem not_circleSetoid_two_hills :
    ¬ circleSetoid (fun x : UnitAddCircle => ‖(2 : ℕ) • x‖) (1 / 8 : ℝ) (5 / 8 : ℝ) := by
  rintro ⟨s, t, hs, ht, -, h⟩
  obtain ⟨m, hm⟩ := AddCircle.coe_eq_zero_iff 1 |>.1 (show ((s - 1 / 8 : ℝ) : UnitAddCircle) = 0 by
    rw [AddCircle.coe_sub, hs, sub_self])
  obtain ⟨n, hn⟩ := AddCircle.coe_eq_zero_iff 1 |>.1 (show ((t - 5 / 8 : ℝ) : UnitAddCircle) = 0 by
    rw [AddCircle.coe_sub, ht, sub_self])
  rw [zsmul_one] at hm hn
  obtain ⟨k, hk⟩ : ∃ k : ℤ, (k / 2 : ℝ) ∈ uIcc s t := by
    rcases lt_or_ge n m with hmn | hmn
    · refine ⟨2 * m, mem_uIcc.2 (Or.inr ?_)⟩
      have : (n : ℝ) + 1 ≤ m := by exact_mod_cast hmn
      push_cast
      constructor <;> linarith
    · refine ⟨2 * m + 1, mem_uIcc.2 (Or.inl ?_)⟩
      have : (m : ℝ) ≤ n := by exact_mod_cast hmn
      push_cast
      constructor <;> linarith
  have h0 : ‖(2 : ℕ) • (s : UnitAddCircle)‖ ≤ ‖(2 : ℕ) • ((k / 2 : ℝ) : UnitAddCircle)‖ := h _ hk
  have hz : (2 : ℕ) • ((k / 2 : ℝ) : UnitAddCircle) = 0 := by
    rw [← AddCircle.coe_nsmul, AddCircle.coe_eq_zero_iff]
    exact ⟨k, by norm_num; ring⟩
  rw [hz, norm_zero, hs, ← AddCircle.coe_nsmul, UnitAddCircle.norm_coe_of_abs_le] at h0
  · norm_num at h0
  · norm_num [abs_of_pos]

end Published2.CodedTree.Sanity
