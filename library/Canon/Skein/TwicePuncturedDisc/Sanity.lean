/-
Tests for the twice-punctured disc.
-/
import Canon.Skein.TwicePuncturedDisc
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Tests for the twice-punctured disc

Points inside and outside, the two holes, the arcs in which the coordinate axes meet the disc,
the symmetry exchanging the holes, compactness, the interior and the three boundary circles.
The two holes are disjoint and lie inside the disc of radius `4`, and the area is `14 π`.
-/

namespace Skein.TwicePuncturedDiscSanity

open Metric

/-- Membership in the twice-punctured disc in terms of the two coordinates: the point `(a, b)`
lies in it if and only if `a² + b² ≤ 16`, `(a + 2)² + b² ≥ 1` and `(a - 2)² + b² ≥ 1`. -/
theorem mk_mem_iff {a b : ℝ} :
    !₂[a, b] ∈ twicePuncturedDisc ↔
      a ^ 2 + b ^ 2 ≤ 16 ∧ 1 ≤ (a + 2) ^ 2 + b ^ 2 ∧ 1 ≤ (a - 2) ^ 2 + b ^ 2 := by
  have hn : ‖(!₂[a, b] : EuclideanSpace ℝ (Fin 2))‖ ≤ 4 ↔ a ^ 2 + b ^ 2 ≤ 16 := by
    rw [EuclideanSpace.norm_eq, Real.sqrt_le_left (by norm_num)]
    simp [Fin.sum_univ_two]
    norm_num
  have hd : ∀ c : ℝ, 1 ≤ dist (!₂[a, b] : EuclideanSpace ℝ (Fin 2)) !₂[c, 0] ↔
      1 ≤ (a - c) ^ 2 + b ^ 2 := by
    intro c
    rw [EuclideanSpace.dist_eq, Real.one_le_sqrt]
    simp [Fin.sum_univ_two, Real.dist_eq, sq_abs]
  change ‖(!₂[a, b] : EuclideanSpace ℝ (Fin 2))‖ ≤ 4 ∧
    1 ≤ dist (!₂[a, b] : EuclideanSpace ℝ (Fin 2)) !₂[-2, 0] ∧
    1 ≤ dist (!₂[a, b] : EuclideanSpace ℝ (Fin 2)) !₂[2, 0] ↔ _
  rw [hn, hd, hd, sub_neg_eq_add]

/-- The centre of the disc is a point of the twice-punctured disc. -/
theorem zero_mem : (0 : EuclideanSpace ℝ (Fin 2)) ∈ twicePuncturedDisc := by
  have h : (0 : EuclideanSpace ℝ (Fin 2)) = !₂[0, 0] := by
    ext i; fin_cases i <;> simp
  rw [h, mk_mem_iff]
  norm_num

/-- The centre `(-2, 0)` of the left hole is removed. -/
theorem left_centre_not_mem : (!₂[-2, 0] : EuclideanSpace ℝ (Fin 2)) ∉ twicePuncturedDisc := by
  rw [mk_mem_iff]
  norm_num

/-- The centre `(2, 0)` of the right hole is removed. -/
theorem right_centre_not_mem : (!₂[2, 0] : EuclideanSpace ℝ (Fin 2)) ∉ twicePuncturedDisc := by
  rw [mk_mem_iff]
  norm_num

/-- The holes are discs and not points: the point `(2, 1 / 2)`, at distance `1 / 2` from the
centre of the right hole, is removed. -/
theorem near_centre_not_mem :
    (!₂[2, 1 / 2] : EuclideanSpace ℝ (Fin 2)) ∉ twicePuncturedDisc := by
  rw [mk_mem_iff]
  norm_num

/-- The point `(2, 1)` of the boundary circle of the right hole belongs to the twice-punctured
disc: the removed discs are open. -/
theorem hole_boundary_mem : (!₂[2, 1] : EuclideanSpace ℝ (Fin 2)) ∈ twicePuncturedDisc := by
  rw [mk_mem_iff]
  norm_num

/-- The point `(4, 0)` of the outer circle belongs to the twice-punctured disc: the disc of
radius `4` is closed. -/
theorem outer_boundary_mem : (!₂[4, 0] : EuclideanSpace ℝ (Fin 2)) ∈ twicePuncturedDisc := by
  rw [mk_mem_iff]
  norm_num

/-- A point outside the disc of radius `4` is not in the twice-punctured disc. -/
theorem outside_not_mem : (!₂[3, 3] : EuclideanSpace ℝ (Fin 2)) ∉ twicePuncturedDisc := by
  rw [mk_mem_iff]
  norm_num

/-- The horizontal axis meets the twice-punctured disc in three arcs: from `(-4, 0)` to
`(-3, 0)`, from `(-1, 0)` to `(1, 0)` and from `(3, 0)` to `(4, 0)`. -/
theorem mk_zero_mem_iff {a : ℝ} :
    !₂[a, 0] ∈ twicePuncturedDisc ↔
      (-4 ≤ a ∧ a ≤ -3) ∨ (-1 ≤ a ∧ a ≤ 1) ∨ (3 ≤ a ∧ a ≤ 4) := by
  rw [mk_mem_iff]
  constructor
  · rintro ⟨h1, h2, h3⟩
    have h4 : -4 ≤ a ∧ a ≤ 4 := by constructor <;> nlinarith
    have h5 : a ≤ -3 ∨ -1 ≤ a := by
      by_contra h
      push Not at h
      nlinarith
    have h6 : a ≤ 1 ∨ 3 ≤ a := by
      by_contra h
      push Not at h
      nlinarith
    rcases h5 with h5 | h5
    · exact Or.inl ⟨h4.1, h5⟩
    · rcases h6 with h6 | h6
      · exact Or.inr (Or.inl ⟨h5, h6⟩)
      · exact Or.inr (Or.inr ⟨h6, h4.2⟩)
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩) <;> refine ⟨?_, ?_, ?_⟩ <;> nlinarith

/-- The vertical axis meets the twice-punctured disc in one arc, from `(0, -4)` to `(0, 4)`. -/
theorem zero_mk_mem_iff {b : ℝ} : !₂[0, b] ∈ twicePuncturedDisc ↔ -4 ≤ b ∧ b ≤ 4 := by
  rw [mk_mem_iff]
  constructor
  · rintro ⟨h1, -, -⟩
    constructor <;> nlinarith
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_, ?_⟩ <;> nlinarith

/-- The half-turn about the centre, which exchanges the two holes, maps the twice-punctured disc
onto itself. -/
theorem neg_mem_iff {p : EuclideanSpace ℝ (Fin 2)} :
    -p ∈ twicePuncturedDisc ↔ p ∈ twicePuncturedDisc := by
  have h : ∀ a : ℝ, dist (-p) (!₂[a, 0] : EuclideanSpace ℝ (Fin 2)) = dist p !₂[-a, 0] := by
    intro a
    have e : (!₂[a, 0] : EuclideanSpace ℝ (Fin 2)) = -!₂[-a, 0] := by
      ext i; fin_cases i <;> simp
    rw [e, dist_neg_neg]
  change ‖-p‖ ≤ 4 ∧ 1 ≤ dist (-p) !₂[-2, 0] ∧ 1 ≤ dist (-p) !₂[2, 0] ↔
    ‖p‖ ≤ 4 ∧ 1 ≤ dist p !₂[-2, 0] ∧ 1 ≤ dist p !₂[2, 0]
  rw [norm_neg, h, h, neg_neg]
  tauto

/-- The twice-punctured disc is the closed disc of radius `4` about the origin without the open
discs of radius `1` about `(-2, 0)` and `(2, 0)`. -/
theorem eq_closedBall_diff :
    twicePuncturedDisc =
      closedBall (0 : EuclideanSpace ℝ (Fin 2)) 4 \ (ball !₂[-2, 0] 1 ∪ ball !₂[2, 0] 1) := by
  ext p
  simp only [twicePuncturedDisc, Set.mem_ofPred_eq, Set.mem_sdiff, mem_closedBall,
    dist_zero_right, Set.mem_union, mem_ball, not_or, not_lt]

/-- The twice-punctured disc is a closed subset of the plane. -/
theorem isClosed : IsClosed twicePuncturedDisc := by
  rw [eq_closedBall_diff]
  exact isClosed_closedBall.sdiff (isOpen_ball.union isOpen_ball)

/-- The twice-punctured disc is compact. -/
theorem isCompact : IsCompact twicePuncturedDisc :=
  (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 4).of_isClosed_subset isClosed
    (by rw [eq_closedBall_diff]; exact Set.sdiff_subset)

/-- The interior of the twice-punctured disc is the open disc of radius `4` without the closed
discs of radius `1` about `(-2, 0)` and `(2, 0)`. -/
theorem interior_eq :
    interior twicePuncturedDisc =
      ball (0 : EuclideanSpace ℝ (Fin 2)) 4 \
        (closedBall !₂[-2, 0] 1 ∪ closedBall !₂[2, 0] 1) := by
  have e : twicePuncturedDisc =
      closedBall (0 : EuclideanSpace ℝ (Fin 2)) 4 ∩ ((ball !₂[-2, 0] 1)ᶜ ∩ (ball !₂[2, 0] 1)ᶜ) := by
    rw [eq_closedBall_diff, Set.sdiff_eq, Set.compl_union]
  rw [e, interior_inter, interior_inter, interior_closedBall _ (by norm_num), interior_compl,
    interior_compl, closure_ball _ (by norm_num), closure_ball _ (by norm_num), Set.sdiff_eq,
    Set.compl_union]

/-- The boundary of the twice-punctured disc consists of three circles: the circle of radius `4`
about the origin and the circles of radius `1` about `(-2, 0)` and `(2, 0)`. -/
theorem frontier_eq :
    frontier twicePuncturedDisc =
      sphere (0 : EuclideanSpace ℝ (Fin 2)) 4 ∪ (sphere !₂[-2, 0] 1 ∪ sphere !₂[2, 0] 1) := by
  have hn : ∀ c : ℝ, ‖(!₂[c, 0] : EuclideanSpace ℝ (Fin 2))‖ = |c| := by
    intro c
    rw [EuclideanSpace.norm_eq]
    simp [Fin.sum_univ_two, Real.sqrt_sq_eq_abs]
  have h1 : ‖(!₂[-2, 0] : EuclideanSpace ℝ (Fin 2))‖ = 2 := by rw [hn]; norm_num
  have h2 : ‖(!₂[2, 0] : EuclideanSpace ℝ (Fin 2))‖ = 2 := by rw [hn]; norm_num
  have h12 : dist (!₂[-2, 0] : EuclideanSpace ℝ (Fin 2)) !₂[2, 0] = 4 := by
    have e : (!₂[-2, 0] : EuclideanSpace ℝ (Fin 2)) - !₂[2, 0] = !₂[-4, 0] := by
      ext i
      fin_cases i <;> simp
      norm_num
    rw [dist_eq_norm, e, hn]
    norm_num
  rw [frontier, isClosed.closure_eq, interior_eq]
  ext p
  simp only [twicePuncturedDisc, Set.mem_sdiff, Set.mem_ofPred_eq, mem_ball, dist_zero_right,
    Set.mem_union, mem_closedBall, mem_sphere, not_or, not_le]
  constructor
  · rintro ⟨⟨ha, hb, hc⟩, h⟩
    by_cases h4 : ‖p‖ < 4
    · by_cases h5 : 1 < dist p !₂[-2, 0]
      · exact Or.inr (Or.inr (le_antisymm (not_lt.1 fun h6 => h ⟨h4, h5, h6⟩) hc))
      · exact Or.inr (Or.inl (le_antisymm (not_lt.1 h5) hb))
    · exact Or.inl (le_antisymm ha (not_lt.1 h4))
  · rintro (h | h | h)
    · have ha := norm_sub_norm_le p !₂[-2, 0]
      have hb := norm_sub_norm_le p !₂[2, 0]
      rw [← dist_eq_norm, h, h1] at ha
      rw [← dist_eq_norm, h, h2] at hb
      exact ⟨⟨h.le, by linarith, by linarith⟩, fun h' => absurd h'.1 (by rw [h]; exact lt_irrefl _)⟩
    · have ha := norm_le_norm_add_norm_sub' p !₂[-2, 0]
      have hb := dist_triangle_left (!₂[-2, 0] : EuclideanSpace ℝ (Fin 2)) !₂[2, 0] p
      rw [← dist_eq_norm, h, h1] at ha
      rw [h12, h] at hb
      exact ⟨⟨by linarith, h.ge, by linarith⟩,
        fun h' => absurd h'.2.1 (by rw [h]; exact lt_irrefl _)⟩
    · have ha := norm_le_norm_add_norm_sub' p !₂[2, 0]
      have hb := dist_triangle_right (!₂[-2, 0] : EuclideanSpace ℝ (Fin 2)) !₂[2, 0] p
      rw [← dist_eq_norm, h, h2] at ha
      rw [h12, dist_comm _ p, dist_comm _ p, h] at hb
      exact ⟨⟨by linarith, by linarith, h.ge⟩,
        fun h' => absurd h'.2.2 (by rw [h]; exact lt_irrefl _)⟩

/-- The twice-punctured disc is not open: the point `(4, 0)` of the outer circle belongs to it
and not to its interior. -/
theorem outer_boundary_not_mem_interior :
    (!₂[4, 0] : EuclideanSpace ℝ (Fin 2)) ∉ interior twicePuncturedDisc := by
  rw [interior_eq]
  intro h
  have h1 : ‖(!₂[4, 0] : EuclideanSpace ℝ (Fin 2))‖ = 4 := by
    rw [EuclideanSpace.norm_eq]
    simp [Fin.sum_univ_two]
  exact absurd (mem_ball_zero_iff.1 h.1) (by rw [h1]; exact lt_irrefl _)

/-- The two holes are disjoint, even with their boundary circles, and lie inside the disc of
radius `4`: the twice-punctured disc together with the two removed open discs is the closed disc
of radius `4`. -/
theorem disjoint_holes_and_union_eq :
    Disjoint (closedBall (!₂[-2, 0] : EuclideanSpace ℝ (Fin 2)) 1) (closedBall !₂[2, 0] 1) ∧
      twicePuncturedDisc ∪ (ball !₂[-2, 0] 1 ∪ ball !₂[2, 0] 1) =
        closedBall (0 : EuclideanSpace ℝ (Fin 2)) 4 := by
  have hn : ∀ c : ℝ, ‖(!₂[c, 0] : EuclideanSpace ℝ (Fin 2))‖ = |c| := by
    intro c
    rw [EuclideanSpace.norm_eq]
    simp [Fin.sum_univ_two, Real.sqrt_sq_eq_abs]
  have h12 : dist (!₂[-2, 0] : EuclideanSpace ℝ (Fin 2)) !₂[2, 0] = 4 := by
    have e : (!₂[-2, 0] : EuclideanSpace ℝ (Fin 2)) - !₂[2, 0] = !₂[-4, 0] := by
      ext i
      fin_cases i <;> simp
      norm_num
    rw [dist_eq_norm, e, hn]
    norm_num
  have hsub : ∀ c : ℝ, |c| = 2 → ball (!₂[c, 0] : EuclideanSpace ℝ (Fin 2)) 1 ⊆
      closedBall (0 : EuclideanSpace ℝ (Fin 2)) 4 := by
    intro c hc
    refine ball_subset_closedBall.trans (closedBall_subset_closedBall' ?_)
    rw [dist_zero_right, hn, hc]
    norm_num
  refine ⟨closedBall_disjoint_closedBall (by rw [h12]; norm_num), ?_⟩
  rw [eq_closedBall_diff, Set.sdiff_union_self, Set.union_eq_left]
  exact Set.union_subset (hsub (-2) (by norm_num)) (hsub 2 (by norm_num))

/-- The area of the twice-punctured disc is `14 π`: the area `16 π` of the disc of radius `4`
less the areas `π` of the two holes. -/
theorem volume_eq :
    MeasureTheory.volume twicePuncturedDisc = ENNReal.ofReal (14 * Real.pi) := by
  obtain ⟨hdisj, hunion⟩ := disjoint_holes_and_union_eq
  have hsub : ball (!₂[-2, 0] : EuclideanSpace ℝ (Fin 2)) 1 ∪ ball !₂[2, 0] 1 ⊆
      closedBall (0 : EuclideanSpace ℝ (Fin 2)) 4 := by
    rw [← hunion]
    exact Set.subset_union_right
  have hG : Real.Gamma (2 / 2 + 1) = 1 := by
    rw [div_self (by norm_num), Real.Gamma_add_one (by norm_num), Real.Gamma_one, one_mul]
  have hb : ∀ (x : EuclideanSpace ℝ (Fin 2)) (r : ℝ), 0 ≤ r →
      MeasureTheory.volume (ball x r) = ENNReal.ofReal (Real.pi * r ^ 2) := by
    intro x r hr
    rw [EuclideanSpace.volume_ball, Fintype.card_fin, Nat.cast_ofNat, hG, div_one,
      Real.sq_sqrt Real.pi_pos.le, ← ENNReal.ofReal_pow hr, ← ENNReal.ofReal_mul (by positivity),
      mul_comm]
  have hcb : MeasureTheory.volume (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 4) =
      ENNReal.ofReal (Real.pi * 4 ^ 2) := by
    rw [EuclideanSpace.volume_closedBall, Fintype.card_fin, Nat.cast_ofNat, hG, div_one,
      Real.sq_sqrt Real.pi_pos.le, ← ENNReal.ofReal_pow (by norm_num),
      ← ENNReal.ofReal_mul (by positivity), mul_comm]
  rw [eq_closedBall_diff, MeasureTheory.measure_sdiff hsub
      (measurableSet_ball.union measurableSet_ball).nullMeasurableSet,
    MeasureTheory.measure_union (hdisj.mono ball_subset_closedBall ball_subset_closedBall)
      measurableSet_ball,
    hb _ 1 zero_le_one, hb _ 1 zero_le_one, hcb, ← ENNReal.ofReal_add (by positivity)
      (by positivity), ← ENNReal.ofReal_sub _ (by positivity)]
  · congr 1
    ring
  · rw [MeasureTheory.measure_union
      (hdisj.mono ball_subset_closedBall ball_subset_closedBall) measurableSet_ball,
      hb _ 1 zero_le_one, hb _ 1 zero_le_one]
    exact ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩

end Skein.TwicePuncturedDiscSanity
