/-
The complement of a tangle in its box, with its base point.
-/
import Canon.Tangle.Basic
import Mathlib.Topology.Path
import Mathlib.Topology.UnitInterval
import Mathlib.Topology.Algebra.Ring.Real

/-!
# The complement of a tangle

The complement of a tangle is taken in its closed box, a 3-ball. It contains the front face and
the parts of the top and of the bottom face off the plane `y = 0`, in which the end points of the
arcs lie. Its base point is the midpoint of the front edge of the top face; the fundamental group
at this point is the group of the tangle.

## Main definitions

* `TangleB.complement`: the complement of a tangle in its box.
* `TangleB.basePoint`: the base point of the complement.
* `TangleB.segPath`: the straight path between two points of a set that contains the segment.
-/

open Set unitInterval

noncomputable section

namespace TangleB

variable {a c : ℕ}

/-- The complement of a tangle in its box: the points of the closed box
`[0, width] × [-1, 1] × [0, height]` that do not lie on the tangle. Its fundamental group is the
group of the tangle.

See more: ohtsuki-problems-invariants p.36
Convention: the complement is taken in the closed box of the tangle, a 3-ball, and not in `ℝ³`. -/
def complement (T : TangleB a c) : Set (ℝ × ℝ × ℝ) :=
  (Icc (0 : ℝ) T.width ×ˢ (Icc (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) T.height)) \ T.carrier

/-- A point of the front face `y = -1` of the box, and a point of the top or of the bottom face
off the plane `y = 0`, does not lie on the tangle. -/
theorem mem_complement_of_face (T : TangleB a c) {q : ℝ × ℝ × ℝ}
    (hq : q ∈ Icc (0 : ℝ) T.width ×ˢ (Icc (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) T.height))
    (hb : q.2.1 = -1 ∨ ((q.2.2 = 0 ∨ q.2.2 = T.height) ∧ q.2.1 ≠ 0)) : q ∈ T.complement := by
  refine ⟨hq, ?_⟩
  rintro (hm | hm)
  · obtain ⟨i, hi⟩ := mem_iUnion.1 hm
    obtain ⟨t, ht, rfl⟩ := hi
    rcases eq_or_lt_of_le ht.1 with h0 | h0
    · have := T.arc_zero_mem i
      rw [← h0] at hb
      rcases hb with hb | hb
      · rw [this.2.2.1] at hb; norm_num at hb
      · exact hb.2 this.2.2.1
    rcases eq_or_lt_of_le ht.2 with h1 | h1
    · have := T.arc_one_mem i
      rw [h1] at hb
      rcases hb with hb | hb
      · rw [this.2.2.1] at hb; norm_num at hb
      · exact hb.2 this.2.2.1
    · have := T.arc_mem_openBox i t ⟨h0, h1⟩
      rcases hb with hb | ⟨hb | hb, -⟩
      · linarith [this.2.2.1]
      · linarith [this.2.2.2.2.1]
      · linarith [this.2.2.2.2.2]
  · obtain ⟨j, hj⟩ := mem_iUnion.1 hm
    obtain ⟨t, rfl⟩ := hj
    have := T.circle_mem_openBox j t
    rcases hb with hb | ⟨hb | hb, -⟩
    · linarith [this.2.2.1]
    · linarith [this.2.2.2.2.1]
    · linarith [this.2.2.2.2.2]

/-- The base point of the complement of a tangle: the midpoint of the front edge of the top face
of the box. -/
def basePoint (T : TangleB a c) : T.complement :=
  ⟨(T.width / 2, -1, T.height),
    T.mem_complement_of_face
      ⟨⟨by have := T.width_pos; positivity, by have := T.width_pos; simp; linarith⟩,
        ⟨le_refl _, by norm_num⟩, T.height_pos.le, le_refl _⟩
      (Or.inl rfl)⟩

/-- The point at time `t` of the straight segment from `x` to `y`. -/
def segPoint (x y : ℝ × ℝ × ℝ) (t : ℝ) : ℝ × ℝ × ℝ :=
  ((1 - t) * x.1 + t * y.1, (1 - t) * x.2.1 + t * y.2.1, (1 - t) * x.2.2 + t * y.2.2)

/-- The straight path from `x` to `y` in a set that contains the segment between them. -/
def segPath {S : Set (ℝ × ℝ × ℝ)} (x y : ℝ × ℝ × ℝ) (h : ∀ t : I, segPoint x y t ∈ S) :
    Path (⟨x, by simpa [segPoint] using h 0⟩ : S) ⟨y, by simpa [segPoint] using h 1⟩ where
  toFun t := ⟨segPoint x y t, h t⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    unfold segPoint
    fun_prop
  source' := by ext <;> simp [segPoint]
  target' := by ext <;> simp [segPoint]

/-- A convex combination of two numbers of an interval lies in the interval. -/
theorem combo_mem_Icc {x y lo hi t : ℝ} (hx : x ∈ Icc lo hi) (hy : y ∈ Icc lo hi)
    (ht : t ∈ Icc (0 : ℝ) 1) : (1 - t) * x + t * y ∈ Icc lo hi := by
  have h1 : 0 ≤ 1 - t := by linarith [ht.2]
  constructor
  · nlinarith [mul_nonneg h1 (sub_nonneg.2 hx.1), mul_nonneg ht.1 (sub_nonneg.2 hy.1)]
  · nlinarith [mul_nonneg h1 (sub_nonneg.2 hx.2), mul_nonneg ht.1 (sub_nonneg.2 hy.2)]

/-- The segment between two points of a box lies in the box. -/
theorem segPoint_mem_box {w h : ℝ} {x y : ℝ × ℝ × ℝ}
    (hx : x ∈ Icc (0 : ℝ) w ×ˢ (Icc (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) h))
    (hy : y ∈ Icc (0 : ℝ) w ×ˢ (Icc (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) h)) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    segPoint x y t ∈ Icc (0 : ℝ) w ×ˢ (Icc (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) h) :=
  ⟨combo_mem_Icc hx.1 hy.1 ht, combo_mem_Icc hx.2.1 hy.2.1 ht, combo_mem_Icc hx.2.2 hy.2.2 ht⟩

end TangleB
