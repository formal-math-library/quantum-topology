/-
Tests for the standard arcs of the twice-punctured disc.
-/
import Canon.Skein.TwicePuncturedDisc.StandardArcs
import Canon.Skein.TwicePuncturedDisc.Sanity

/-!
# Tests for the standard arcs of the twice-punctured disc

The tests describe the four arcs in coordinates: `α₁` is the segment from `(-4, 0)` to `(-3, 0)`,
`α₀` the segment from `(-1, 0)` to `(1, 0)`, `α₂` the segment from `(3, 0)` to `(4, 0)` and `α₃`
the segment from `(0, -4)` to `(0, 4)`.  The arcs `α₁`, `α₀`, `α₂` make up the part of the disc
on the horizontal axis and follow one another in this order, and `α₃` is the part of the disc on
the vertical axis.  Each arc is connected; the three horizontal arcs are pairwise disjoint, and
`α₃` meets `α₀` in the origin and misses the other two.  The end points of each arc are its only
points on the boundary of the disc: `α₁` and `α₂` join the outer circle to the two holes, `α₀`
joins the two holes, and `α₃` joins the outer circle to itself.  The half-turn about the origin
exchanges `α₁` and `α₂` and maps `α₀` and `α₃` to themselves.
-/

namespace Skein.TwicePuncturedDisc.StandardArcsSanity

open Set Metric TwicePuncturedDiscSanity

/-! ### The arcs in coordinates -/

/-- The arc `α₀` is the segment from `(-1, 0)` to `(1, 0)`, between the two holes. -/
theorem mk_mem_standardArc_zero_iff {a b : ℝ} :
    !₂[a, b] ∈ standardArc 0 ↔ b = 0 ∧ -1 ≤ a ∧ a ≤ 1 := by
  constructor
  · rintro ⟨-, hb, h⟩
    exact ⟨hb, h⟩
  · rintro ⟨rfl, h1, h2⟩
    exact ⟨mk_zero_mem_iff.mpr (Or.inr (Or.inl ⟨h1, h2⟩)), rfl, h1, h2⟩

/-- The arc `α₁` is the segment from `(-4, 0)` on the outer circle to `(-3, 0)` on the left
hole. -/
theorem mk_mem_standardArc_one_iff {a b : ℝ} :
    !₂[a, b] ∈ standardArc 1 ↔ b = 0 ∧ -4 ≤ a ∧ a ≤ -3 := by
  constructor
  · rintro ⟨hD, hb, h⟩
    obtain rfl : b = 0 := hb
    have h' : a ≤ -3 := h
    rcases mk_zero_mem_iff.mp hD with h1 | h1 | h1
    · exact ⟨rfl, h1⟩
    · exact absurd h1.1 (by linarith)
    · exact absurd h1.1 (by linarith)
  · rintro ⟨rfl, h1, h2⟩
    exact ⟨mk_zero_mem_iff.mpr (Or.inl ⟨h1, h2⟩), rfl, h2⟩

/-- The arc `α₂` is the segment from `(3, 0)` on the right hole to `(4, 0)` on the outer
circle. -/
theorem mk_mem_standardArc_two_iff {a b : ℝ} :
    !₂[a, b] ∈ standardArc 2 ↔ b = 0 ∧ 3 ≤ a ∧ a ≤ 4 := by
  constructor
  · rintro ⟨hD, hb, h⟩
    obtain rfl : b = 0 := hb
    have h' : 3 ≤ a := h
    rcases mk_zero_mem_iff.mp hD with h1 | h1 | h1
    · exact absurd h1.2 (by linarith)
    · exact absurd h1.2 (by linarith)
    · exact ⟨rfl, h1⟩
  · rintro ⟨rfl, h1, h2⟩
    exact ⟨mk_zero_mem_iff.mpr (Or.inr (Or.inr ⟨h1, h2⟩)), rfl, h1⟩

/-- The arc `α₃` is the segment from `(0, -4)` to `(0, 4)`, a diameter of the outer circle. -/
theorem mk_mem_standardArc_three_iff {a b : ℝ} :
    !₂[a, b] ∈ standardArc 3 ↔ a = 0 ∧ -4 ≤ b ∧ b ≤ 4 := by
  constructor
  · rintro ⟨hD, ha⟩
    obtain rfl : a = 0 := ha
    exact ⟨rfl, zero_mk_mem_iff.mp hD⟩
  · rintro ⟨rfl, h⟩
    exact ⟨zero_mk_mem_iff.mpr h, rfl⟩

/-- Every point of the plane is given by its two coordinates. -/
theorem eq_mk (p : EuclideanSpace ℝ (Fin 2)) : p = !₂[p 0, p 1] := by
  ext i
  fin_cases i <;> rfl

/-- Two points of the plane are equal exactly when their coordinates are. -/
theorem mk_eq_mk_iff {a b c d : ℝ} :
    (!₂[a, b] : EuclideanSpace ℝ (Fin 2)) = !₂[c, d] ↔ a = c ∧ b = d := by
  constructor
  · intro h
    exact ⟨congrFun (congrArg WithLp.ofLp h) 0, congrFun (congrArg WithLp.ofLp h) 1⟩
  · rintro ⟨rfl, rfl⟩
    rfl

/-- The arc `α₀` as a parametrised segment. -/
theorem standardArc_zero_eq :
    standardArc 0 = (fun x : ℝ => (!₂[x, 0] : EuclideanSpace ℝ (Fin 2))) '' Icc (-1) 1 := by
  ext p
  rw [eq_mk p, mk_mem_standardArc_zero_iff]
  constructor
  · rintro ⟨hb, h⟩
    exact ⟨p 0, h, by rw [hb]⟩
  · rintro ⟨x, hx, h⟩
    have h0 := congrFun (congrArg WithLp.ofLp h) 0
    have h1 := congrFun (congrArg WithLp.ofLp h) 1
    change x = p 0 at h0
    change (0 : ℝ) = p 1 at h1
    exact ⟨h1.symm, h0 ▸ hx⟩

/-- The arc `α₁` as a parametrised segment. -/
theorem standardArc_one_eq :
    standardArc 1 = (fun x : ℝ => (!₂[x, 0] : EuclideanSpace ℝ (Fin 2))) '' Icc (-4) (-3) := by
  ext p
  rw [eq_mk p, mk_mem_standardArc_one_iff]
  constructor
  · rintro ⟨hb, h⟩
    exact ⟨p 0, h, by rw [hb]⟩
  · rintro ⟨x, hx, h⟩
    have h0 := congrFun (congrArg WithLp.ofLp h) 0
    have h1 := congrFun (congrArg WithLp.ofLp h) 1
    change x = p 0 at h0
    change (0 : ℝ) = p 1 at h1
    exact ⟨h1.symm, h0 ▸ hx⟩

/-- The arc `α₂` as a parametrised segment. -/
theorem standardArc_two_eq :
    standardArc 2 = (fun x : ℝ => (!₂[x, 0] : EuclideanSpace ℝ (Fin 2))) '' Icc 3 4 := by
  ext p
  rw [eq_mk p, mk_mem_standardArc_two_iff]
  constructor
  · rintro ⟨hb, h⟩
    exact ⟨p 0, h, by rw [hb]⟩
  · rintro ⟨x, hx, h⟩
    have h0 := congrFun (congrArg WithLp.ofLp h) 0
    have h1 := congrFun (congrArg WithLp.ofLp h) 1
    change x = p 0 at h0
    change (0 : ℝ) = p 1 at h1
    exact ⟨h1.symm, h0 ▸ hx⟩

/-- The arc `α₃` as a parametrised segment. -/
theorem standardArc_three_eq :
    standardArc 3 = (fun y : ℝ => (!₂[0, y] : EuclideanSpace ℝ (Fin 2))) '' Icc (-4) 4 := by
  ext p
  rw [eq_mk p, mk_mem_standardArc_three_iff]
  constructor
  · rintro ⟨ha, h⟩
    exact ⟨p 1, h, by rw [ha]⟩
  · rintro ⟨y, hy, h⟩
    have h0 := congrFun (congrArg WithLp.ofLp h) 0
    have h1 := congrFun (congrArg WithLp.ofLp h) 1
    change (0 : ℝ) = p 0 at h0
    change y = p 1 at h1
    exact ⟨h0.symm, h1 ▸ hy⟩

/-! ### The axes and the disc -/

/-- Every standard arc lies in the twice-punctured disc. -/
theorem standardArc_subset (i : Fin 4) : standardArc i ⊆ twicePuncturedDisc := by
  fin_cases i <;> exact fun p hp => hp.1

/-- The horizontal axis meets the twice-punctured disc in the three arcs `α₁`, `α₀`, `α₂`. -/
theorem horizontal_axis_inter :
    {p : EuclideanSpace ℝ (Fin 2) | p 1 = 0} ∩ twicePuncturedDisc =
      standardArc 1 ∪ standardArc 0 ∪ standardArc 2 := by
  ext p
  rw [eq_mk p]
  simp only [mem_inter_iff, mem_union, mk_mem_standardArc_zero_iff, mk_mem_standardArc_one_iff,
    mk_mem_standardArc_two_iff]
  constructor
  · rintro ⟨hb, hD⟩
    have hb' : p 1 = 0 := hb
    rw [hb'] at hD
    rcases mk_zero_mem_iff.mp hD with h | h | h
    · exact Or.inl (Or.inl ⟨hb', h⟩)
    · exact Or.inl (Or.inr ⟨hb', h⟩)
    · exact Or.inr ⟨hb', h⟩
  · rintro ((⟨hb, h⟩ | ⟨hb, h⟩) | ⟨hb, h⟩)
    · exact ⟨hb, hb ▸ mk_zero_mem_iff.mpr (Or.inl h)⟩
    · exact ⟨hb, hb ▸ mk_zero_mem_iff.mpr (Or.inr (Or.inl h))⟩
    · exact ⟨hb, hb ▸ mk_zero_mem_iff.mpr (Or.inr (Or.inr h))⟩

/-- The vertical axis meets the twice-punctured disc in the arc `α₃`. -/
theorem vertical_axis_inter :
    {p : EuclideanSpace ℝ (Fin 2) | p 0 = 0} ∩ twicePuncturedDisc = standardArc 3 := by
  ext p
  exact ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩

/-- The arcs on the horizontal axis are named in the order `α₁`, `α₀`, `α₂` of increasing first
coordinate: every point of `α₁` lies to the left of every point of `α₀`. -/
theorem lt_of_mem_standardArc_one_of_mem_standardArc_zero {p q : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ standardArc 1) (hq : q ∈ standardArc 0) : p 0 < q 0 := by
  have h1 : p 0 ≤ -3 := hp.2.2
  have h2 : -1 ≤ q 0 := hq.2.2.1
  linarith

/-- Every point of `α₀` lies to the left of every point of `α₂`. -/
theorem lt_of_mem_standardArc_zero_of_mem_standardArc_two {p q : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ standardArc 0) (hq : q ∈ standardArc 2) : p 0 < q 0 := by
  have h1 : p 0 ≤ 1 := hp.2.2.2
  have h2 : 3 ≤ q 0 := hq.2.2
  linarith

/-- The three arcs on the horizontal axis are pairwise disjoint. -/
theorem pairwiseDisjoint_standardArc :
    Disjoint (standardArc 1) (standardArc 0) ∧ Disjoint (standardArc 0) (standardArc 2) ∧
      Disjoint (standardArc 1) (standardArc 2) := by
  refine ⟨Set.disjoint_left.mpr fun p h1 h0 => ?_, Set.disjoint_left.mpr fun p h0 h2 => ?_,
    Set.disjoint_left.mpr fun p h1 h2 => ?_⟩
  · exact lt_irrefl _ (lt_of_mem_standardArc_one_of_mem_standardArc_zero h1 h0)
  · exact lt_irrefl _ (lt_of_mem_standardArc_zero_of_mem_standardArc_two h0 h2)
  · have h3 : p 0 ≤ -3 := h1.2.2
    have h4 : 3 ≤ p 0 := h2.2.2
    linarith

/-- The vertical arc `α₃` crosses `α₀` in the origin. -/
theorem standardArc_zero_inter_three : standardArc 0 ∩ standardArc 3 = {0} := by
  ext p
  rw [mem_inter_iff, mem_singleton_iff]
  constructor
  · rintro ⟨h0, h3⟩
    ext i
    fin_cases i
    · exact h3.2
    · exact h0.2.1
  · rintro rfl
    have h : (0 : EuclideanSpace ℝ (Fin 2)) = !₂[0, 0] := by
      ext i
      fin_cases i <;> rfl
    rw [h, mk_mem_standardArc_zero_iff, mk_mem_standardArc_three_iff]
    norm_num

/-- The vertical arc `α₃` misses `α₁` and `α₂`. -/
theorem disjoint_standardArc_three :
    Disjoint (standardArc 1) (standardArc 3) ∧ Disjoint (standardArc 2) (standardArc 3) := by
  refine ⟨Set.disjoint_left.mpr fun p h1 h3 => ?_, Set.disjoint_left.mpr fun p h2 h3 => ?_⟩
  · have h4 : p 0 ≤ -3 := h1.2.2
    have h5 : p 0 = 0 := h3.2
    linarith
  · have h4 : 3 ≤ p 0 := h2.2.2
    have h5 : p 0 = 0 := h3.2
    linarith

/-! ### Each arc is an arc -/

/-- Every standard arc is connected. -/
theorem isConnected_standardArc : ∀ i : Fin 4, IsConnected (standardArc i)
  | 0 => by
    rw [standardArc_zero_eq]
    exact (isConnected_Icc (by norm_num)).image _ (by fun_prop : Continuous _).continuousOn
  | 1 => by
    rw [standardArc_one_eq]
    exact (isConnected_Icc (by norm_num)).image _ (by fun_prop : Continuous _).continuousOn
  | 2 => by
    rw [standardArc_two_eq]
    exact (isConnected_Icc (by norm_num)).image _ (by fun_prop : Continuous _).continuousOn
  | 3 => by
    rw [standardArc_three_eq]
    exact (isConnected_Icc (by norm_num)).image _ (by fun_prop : Continuous _).continuousOn

/-! ### End points on the boundary circles -/

/-- A point `(a, b)` lies on the boundary of the twice-punctured disc exactly when it lies on
the circle of radius `4` about the origin or on one of the circles of radius `1` about `(-2, 0)`
and `(2, 0)`. -/
theorem mk_mem_frontier_iff {a b : ℝ} :
    !₂[a, b] ∈ frontier twicePuncturedDisc ↔
      a ^ 2 + b ^ 2 = 16 ∨ (a + 2) ^ 2 + b ^ 2 = 1 ∨ (a - 2) ^ 2 + b ^ 2 = 1 := by
  have hn : ‖(!₂[a, b] : EuclideanSpace ℝ (Fin 2))‖ = 4 ↔ a ^ 2 + b ^ 2 = 16 := by
    have e : ∑ i : Fin 2, ‖(!₂[a, b] : EuclideanSpace ℝ (Fin 2)) i‖ ^ 2 = a ^ 2 + b ^ 2 := by
      rw [Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
      rfl
    rw [EuclideanSpace.norm_eq, e,
      Real.sqrt_eq_iff_mul_self_eq (by positivity) (by norm_num)]
    constructor <;> intro h <;> linarith
  have hd : ∀ c : ℝ, dist (!₂[a, b] : EuclideanSpace ℝ (Fin 2)) !₂[c, 0] = 1 ↔
      (a - c) ^ 2 + b ^ 2 = 1 := by
    intro c
    have e : ∑ i : Fin 2, dist ((!₂[a, b] : EuclideanSpace ℝ (Fin 2)) i)
        ((!₂[c, 0] : EuclideanSpace ℝ (Fin 2)) i) ^ 2 = (a - c) ^ 2 + b ^ 2 := by
      rw [Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]
      change (a - c) ^ 2 + (b - 0) ^ 2 = _
      rw [sub_zero]
    rw [EuclideanSpace.dist_eq, e,
      Real.sqrt_eq_iff_mul_self_eq (by positivity) (by norm_num)]
    constructor <;> intro h <;> linarith
  rw [frontier_eq]
  simp only [mem_union, mem_sphere, dist_zero_right]
  rw [hn, hd, hd, sub_neg_eq_add]

/-- The end points `(-1, 0)` and `(1, 0)` of `α₀`, on the two holes, are its only points on the
boundary of the disc. -/
theorem standardArc_zero_inter_frontier :
    standardArc 0 ∩ frontier twicePuncturedDisc = {!₂[-1, 0], !₂[1, 0]} := by
  ext p
  rw [eq_mk p, mem_inter_iff, mk_mem_standardArc_zero_iff, mk_mem_frontier_iff]
  simp only [mem_insert_iff, mem_singleton_iff, mk_eq_mk_iff]
  constructor
  · rintro ⟨⟨hb, h1, h2⟩, h⟩
    rw [hb] at h
    have : (p 0 + 1) * (p 0 - 1) = 0 := by
      rcases h with h | h | h <;> nlinarith
    rcases mul_eq_zero.mp this with h3 | h3
    · exact Or.inl ⟨by linarith, hb⟩
    · exact Or.inr ⟨by linarith, hb⟩
  · rintro (⟨ha, hb⟩ | ⟨ha, hb⟩) <;> rw [ha, hb] <;> norm_num

/-- The end points `(-4, 0)`, on the outer circle, and `(-3, 0)`, on the left hole, of `α₁` are
its only points on the boundary of the disc. -/
theorem standardArc_one_inter_frontier :
    standardArc 1 ∩ frontier twicePuncturedDisc = {!₂[-4, 0], !₂[-3, 0]} := by
  ext p
  rw [eq_mk p, mem_inter_iff, mk_mem_standardArc_one_iff, mk_mem_frontier_iff]
  simp only [mem_insert_iff, mem_singleton_iff, mk_eq_mk_iff]
  constructor
  · rintro ⟨⟨hb, h1, h2⟩, h⟩
    rw [hb] at h
    have : (p 0 + 4) * (p 0 + 3) = 0 := by
      rcases h with h | h | h <;> nlinarith
    rcases mul_eq_zero.mp this with h3 | h3
    · exact Or.inl ⟨by linarith, hb⟩
    · exact Or.inr ⟨by linarith, hb⟩
  · rintro (⟨ha, hb⟩ | ⟨ha, hb⟩) <;> rw [ha, hb] <;> norm_num

/-- The end points `(3, 0)`, on the right hole, and `(4, 0)`, on the outer circle, of `α₂` are
its only points on the boundary of the disc. -/
theorem standardArc_two_inter_frontier :
    standardArc 2 ∩ frontier twicePuncturedDisc = {!₂[3, 0], !₂[4, 0]} := by
  ext p
  rw [eq_mk p, mem_inter_iff, mk_mem_standardArc_two_iff, mk_mem_frontier_iff]
  simp only [mem_insert_iff, mem_singleton_iff, mk_eq_mk_iff]
  constructor
  · rintro ⟨⟨hb, h1, h2⟩, h⟩
    rw [hb] at h
    have : (p 0 - 3) * (p 0 - 4) = 0 := by
      rcases h with h | h | h <;> nlinarith
    rcases mul_eq_zero.mp this with h3 | h3
    · exact Or.inl ⟨by linarith, hb⟩
    · exact Or.inr ⟨by linarith, hb⟩
  · rintro (⟨ha, hb⟩ | ⟨ha, hb⟩) <;> rw [ha, hb] <;> norm_num

/-- The end points `(0, -4)` and `(0, 4)` of `α₃`, on the outer circle, are its only points on
the boundary of the disc. -/
theorem standardArc_three_inter_frontier :
    standardArc 3 ∩ frontier twicePuncturedDisc = {!₂[0, -4], !₂[0, 4]} := by
  ext p
  rw [eq_mk p, mem_inter_iff, mk_mem_standardArc_three_iff, mk_mem_frontier_iff]
  simp only [mem_insert_iff, mem_singleton_iff, mk_eq_mk_iff]
  constructor
  · rintro ⟨⟨ha, h1, h2⟩, h⟩
    rw [ha] at h
    have : (p 1 + 4) * (p 1 - 4) = 0 := by
      rcases h with h | h | h <;> nlinarith
    rcases mul_eq_zero.mp this with h3 | h3
    · exact Or.inl ⟨ha, by linarith⟩
    · exact Or.inr ⟨ha, by linarith⟩
  · rintro (⟨ha, hb⟩ | ⟨ha, hb⟩) <;> rw [ha, hb] <;> norm_num

/-! ### The half-turn -/

/-- The half-turn about the origin exchanges the arcs `α₁` and `α₂`. -/
theorem neg_mem_standardArc_one_iff {p : EuclideanSpace ℝ (Fin 2)} :
    -p ∈ standardArc 1 ↔ p ∈ standardArc 2 := by
  rw [eq_mk p]
  have h : -(!₂[p 0, p 1] : EuclideanSpace ℝ (Fin 2)) = !₂[-p 0, -p 1] := by
    ext i
    fin_cases i <;> rfl
  rw [h, mk_mem_standardArc_one_iff, mk_mem_standardArc_two_iff, neg_eq_zero]
  constructor <;> rintro ⟨hb, h1, h2⟩ <;> exact ⟨hb, by linarith, by linarith⟩

/-- The half-turn about the origin maps the arc `α₀` to itself. -/
theorem neg_mem_standardArc_zero_iff {p : EuclideanSpace ℝ (Fin 2)} :
    -p ∈ standardArc 0 ↔ p ∈ standardArc 0 := by
  rw [eq_mk p]
  have h : -(!₂[p 0, p 1] : EuclideanSpace ℝ (Fin 2)) = !₂[-p 0, -p 1] := by
    ext i
    fin_cases i <;> rfl
  rw [h, mk_mem_standardArc_zero_iff, mk_mem_standardArc_zero_iff, neg_eq_zero]
  constructor <;> rintro ⟨hb, h1, h2⟩ <;> exact ⟨hb, by linarith, by linarith⟩

/-- The half-turn about the origin maps the arc `α₃` to itself. -/
theorem neg_mem_standardArc_three_iff {p : EuclideanSpace ℝ (Fin 2)} :
    -p ∈ standardArc 3 ↔ p ∈ standardArc 3 := by
  rw [eq_mk p]
  have h : -(!₂[p 0, p 1] : EuclideanSpace ℝ (Fin 2)) = !₂[-p 0, -p 1] := by
    ext i
    fin_cases i <;> rfl
  rw [h, mk_mem_standardArc_three_iff, mk_mem_standardArc_three_iff, neg_eq_zero]
  constructor <;> rintro ⟨hb, h1, h2⟩ <;> exact ⟨hb, by linarith, by linarith⟩

/-! ### Points off the arcs -/

/-- The centres of the two holes lie on no standard arc, and the point `(2, 1)` of the disc, on
the right hole, lies on no standard arc either. -/
theorem notMem_standardArc (i : Fin 4) :
    (!₂[-2, 0] : EuclideanSpace ℝ (Fin 2)) ∉ standardArc i ∧
      (!₂[2, 0] : EuclideanSpace ℝ (Fin 2)) ∉ standardArc i ∧
        (!₂[2, 1] : EuclideanSpace ℝ (Fin 2)) ∉ standardArc i := by
  fin_cases i
  · simp only [Fin.zero_eta, mk_mem_standardArc_zero_iff]
    norm_num
  · simp only [Fin.mk_one, mk_mem_standardArc_one_iff]
    norm_num
  · simp only [Fin.reduceFinMk, mk_mem_standardArc_two_iff]
    norm_num
  · simp only [Fin.reduceFinMk, mk_mem_standardArc_three_iff]
    norm_num

end Skein.TwicePuncturedDisc.StandardArcsSanity
