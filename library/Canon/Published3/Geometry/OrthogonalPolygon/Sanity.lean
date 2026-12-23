/-
Tests of orthogonal polygons.
-/
import Canon.Lemmas.Links2.PlanePolygon.EdgePath
import Canon.Published3.Geometry.OrthogonalPolygon
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-!
# Tests of orthogonal polygons

* Examples: the rectangles and an L-shaped hexagon.
* Non-examples: a square that stands on a corner, and every polygon with an odd number of vertices
  or with fewer than four.
* The edges that meet in a vertex are perpendicular, and horizontal edges alternate with vertical
  ones.
* A simple polygon is orthogonal exactly when its edges are parallel to the axes and turn by right
  angles.
-/

namespace Published3.OrthogonalPolygonSanity

/-- The rectangle with a corner at the origin. -/
def rectangle (a b : ℝ) : Polygon (ℝ × ℝ) 4 := ⟨![(0, 0), (a, 0), (a, b), (0, b)]⟩

/-- Rectangles are orthogonal. -/
theorem isOrthogonalPolygon_rectangle {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    IsOrthogonalPolygon (rectangle a b) := by
  refine ⟨by simp, fun i => ?_, fun i => ?_⟩ <;> fin_cases i <;>
    simp [rectangle, ha, hb, ha.symm, hb.symm]

/-- The hexagon in the shape of the letter L. -/
def letterL : Polygon (ℝ × ℝ) 6 := ⟨![(0, 0), (2, 0), (2, 1), (1, 1), (1, 2), (0, 2)]⟩

/-- The hexagon in the shape of the letter L is orthogonal. -/
theorem isOrthogonalPolygon_letterL : IsOrthogonalPolygon letterL := by
  refine ⟨by simp, fun i => ?_, fun i => ?_⟩ <;> fin_cases i <;> simp [letterL]

/-- The square that stands on a corner is not orthogonal, although all its angles are right. -/
theorem not_isOrthogonalPolygon_diamond :
    ¬ IsOrthogonalPolygon (⟨![(1, 0), (0, 1), (-1, 0), (0, -1)]⟩ : Polygon (ℝ × ℝ) 4) := fun h => by
  have := h.2.2 0
  simp at this

variable {n : ℕ} {p : Polygon (ℝ × ℝ) n}

/-- Edges that meet in a vertex are perpendicular. -/
theorem perpendicular (h : IsOrthogonalPolygon p) (i : Fin n) :
    ((p i).1 - (p (finRotate n i)).1) *
        ((p (finRotate n (finRotate n i))).1 - (p (finRotate n i)).1) +
      ((p i).2 - (p (finRotate n i)).2) *
        ((p (finRotate n (finRotate n i))).2 - (p (finRotate n i)).2) = 0 := by
  rcases h.2.2 i with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] <;> ring

/-- An edge is vertical exactly when the next one is not. -/
theorem vertical_iff (h : IsOrthogonalPolygon p) (i : Fin n) :
    (p (finRotate n i)).1 = (p (finRotate n (finRotate n i))).1 ↔
      ¬ (p i).1 = (p (finRotate n i)).1 := by
  have h1 := h.2.1 i
  have h2 := h.2.1 (finRotate n i)
  rw [Ne, Prod.ext_iff, not_and_or] at h1 h2
  have h3 := h.2.2 i
  tauto

/-- An orthogonal polygon has an even number of vertices. -/
theorem even_of_isOrthogonalPolygon (h : IsOrthogonalPolygon p) : Even n := by
  have : NeZero n := ⟨h.1⟩
  have h1 (k : ℕ) : (p ((finRotate n)^[k] 0)).1 = (p (finRotate n ((finRotate n)^[k] 0))).1 ↔
      (Even k ↔ (p 0).1 = (p (finRotate n 0)).1) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', vertical_iff h, ih, Nat.even_add_one]
      tauto
  have h2 (k : ℕ) : (finRotate n)^[k] 0 = Fin.ofNat n k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih, finRotate_apply]
      ext
      simp [Fin.val_add]
  have h3 := h1 n
  have h4 : Fin.ofNat n n = 0 := by ext; simp
  rw [h2, h4] at h3
  tauto

/-- An orthogonal polygon has at least four vertices. -/
theorem four_le_of_isOrthogonalPolygon (h : IsOrthogonalPolygon p) : 4 ≤ n := by
  obtain ⟨m, rfl⟩ := even_of_isOrthogonalPolygon h
  by_contra hlt
  obtain rfl | rfl : m = 0 ∨ m = 1 := by omega
  · exact h.1 rfl
  · have h1 := vertical_iff h 0
    have h2 : finRotate 2 (finRotate 2 0) = 0 := by decide
    rw [show finRotate (1 + 1) = finRotate 2 from rfl, h2] at h1
    tauto

/-- A simple polygon is orthogonal exactly when every edge is horizontal or vertical and edges that
meet in a vertex are perpendicular. -/
theorem isOrthogonalPolygon_iff_of_isSimple (h : Published2.Polygon.IsSimple p) :
    IsOrthogonalPolygon p ↔ ∀ i,
      ((p i).1 = (p (finRotate n i)).1 ∨ (p i).2 = (p (finRotate n i)).2) ∧
      ((p i).1 - (p (finRotate n i)).1) *
          ((p (finRotate n (finRotate n i))).1 - (p (finRotate n i)).1) +
        ((p i).2 - (p (finRotate n i)).2) *
          ((p (finRotate n (finRotate n i))).2 - (p (finRotate n i)).2) = 0 := by
  refine ⟨fun h' i => ⟨(h'.2.2 i).imp And.left And.left, perpendicular h' i⟩, fun h' => ?_⟩
  have hn : n ≠ 0 := by
    have := h.three_le
    omega
  refine ⟨hn, h.ne_finRotate, fun i => ?_⟩
  have h1 := h.ne_finRotate i
  rw [Ne, Prod.ext_iff, not_and_or] at h1
  obtain ⟨h2 | h2, h3⟩ := h' i
  · rw [h2, sub_self, zero_mul, zero_add, mul_eq_zero, sub_eq_zero, sub_eq_zero] at h3
    exact .inl ⟨h2, (h3.resolve_left (h1.resolve_left (not_not.2 h2))).symm⟩
  · rw [h2, sub_self, zero_mul, add_zero, mul_eq_zero, sub_eq_zero, sub_eq_zero] at h3
    exact .inr ⟨h2, (h3.resolve_left (h1.resolve_right (not_not.2 h2))).symm⟩

end Published3.OrthogonalPolygonSanity
