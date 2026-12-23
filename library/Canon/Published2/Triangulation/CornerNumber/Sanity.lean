import Canon.Published2.Triangulation.CornerNumber
import Canon.Surface.IdealTriangulation.Balanced
import Canon.Surface.IdealTriangulation.EdgeCoordinates.Sanity
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tests of the corner numbers

* The geometric meaning: if `n f i` arcs cut off the corner of the triangle `f` between its sides
  `i` and `i + 1`, and the weight of every side is the number of its end points of arcs, then the
  corner numbers are the numbers `n f i`.
* Properties: the weights are recovered from the corner numbers; the two sides on one edge satisfy
  the matching condition; the corner numbers are integers exactly for the balanced weights.
* Values: an arc of the ideal triangle, the loop around the puncture of the once-punctured torus,
  and the closed curve of slope `(1, 2)` of the once-punctured torus with its edge coordinates.
* What fails: weights with an odd sum have no integral corner number, and weights that break the
  triangle inequality have a negative one.
-/

namespace Published2.Triangulation.CornerNumberSanity

variable {F E : Type*} (side : F → Fin 3 → E) (k : E → ℤ)

/-- Sums of sides counted modulo three. -/
theorem side_add (i : Fin 3) : i + 1 + 2 = i ∧ i + 2 + 1 = i ∧ i + 2 + 2 = i + 1 := by
  revert i
  decide

/-- A corner number is half of the integer in its numerator. -/
theorem cornerNumber_eq_half {f : F} {i : Fin 3} (m : ℤ)
    (h : k (side f i) + k (side f (i + 1)) - k (side f (i + 2)) = m) :
    cornerNumber side k f i = (m : ℚ) / 2 := by
  rw [cornerNumber, h]

/-! ### The number of arcs -/

/-- Suppose that in every triangle `f` there are `n f i` arcs that cut off the corner between the
sides `i` and `i + 1`, and that the weight of each side `i` is the number of ends of arcs on it: the
arcs at the corner `i` and those at the corner `i + 2`, between the sides `i + 2` and `i`. Then the
corner numbers of the weights are the numbers of arcs. -/
theorem cornerNumber_eq_of_arcs (n : F → Fin 3 → ℕ)
    (h : ∀ f i, k (side f i) = n f i + n f (i + 2)) (f : F) (i : Fin 3) :
    cornerNumber side k f i = n f i := by
  obtain ⟨h1, -, h2⟩ := side_add i
  rw [cornerNumber, h, h, h, h1, h2]
  push_cast
  ring

/-! ### Properties -/

/-- The weight of a side is the sum of the corner numbers of its two corners. -/
theorem cornerNumber_add_cornerNumber (f : F) (i : Fin 3) :
    cornerNumber side k f i + cornerNumber side k f (i + 2) = k (side f i) := by
  obtain ⟨-, h1, h2⟩ := side_add i
  rw [cornerNumber, cornerNumber, h1, h2]
  push_cast
  ring

/-- The matching condition: two sides on the same edge have the same sum of corner numbers. -/
theorem cornerNumber_matching (f g : F) (i j : Fin 3) (h : side f i = side g j) :
    cornerNumber side k f i + cornerNumber side k f (i + 2) =
      cornerNumber side k g j + cornerNumber side k g (j + 2) := by
  rw [cornerNumber_add_cornerNumber, cornerNumber_add_cornerNumber, h]

/-- Weights on edges that are all sides of triangles are determined by their corner numbers. -/
theorem eq_of_cornerNumber_eq (hside : ∀ e, ∃ f i, side f i = e) (k' : E → ℤ)
    (h : cornerNumber side k = cornerNumber side k') : k = k' := by
  funext e
  obtain ⟨f, i, rfl⟩ := hside e
  have h1 := cornerNumber_add_cornerNumber side k f i
  rw [h, cornerNumber_add_cornerNumber] at h1
  exact_mod_cast h1.symm

/-- The corner numbers are additive in the weights. -/
theorem cornerNumber_add (k' : E → ℤ) (f : F) (i : Fin 3) :
    cornerNumber side (k + k') f i = cornerNumber side k f i + cornerNumber side k' f i := by
  simp only [cornerNumber, Pi.add_apply]
  push_cast
  ring

/-- The corner numbers of weights are all integers exactly when the weights are balanced, that is,
when the weights of the three sides of every triangle have an even sum. -/
theorem integral_iff_balanced :
    (∀ f i, ∃ m : ℤ, cornerNumber side k f i = m) ↔ k ∈ Surface.balancedExponents side := by
  constructor
  · intro h f
    obtain ⟨m, hm⟩ := h f 0
    rw [cornerNumber, div_eq_iff two_ne_zero] at hm
    have h1 : k (side f 0) + k (side f 1) - k (side f 2) = m * 2 := by exact_mod_cast hm
    exact ⟨m + k (side f 2), by linarith⟩
  · intro h f i
    obtain ⟨m, hm⟩ := h f
    refine ⟨m - k (side f (i + 2)), ?_⟩
    rw [cornerNumber, div_eq_iff two_ne_zero]
    have h1 : k (side f i) + k (side f (i + 1)) + k (side f (i + 2)) = m + m := by
      rw [← hm]
      fin_cases i
      · rfl
      · exact (add_comm _ (k (side f 0))).trans (add_assoc _ _ _).symm
      · exact (add_assoc _ _ _).trans (add_comm _ _)
    push_cast
    have h2 : (k (side f i) : ℚ) + k (side f (i + 1)) + k (side f (i + 2)) = m + m := by
      exact_mod_cast h1
    linarith

/-! ### Values -/

/-- The ideal triangle: one triangle whose three sides are three different edges. -/
def triangle : Unit → Fin 3 → Fin 3 := fun _ i => i

/-- One arc of the ideal triangle from the side `0` to the side `1` has the edge weights
`(1, 1, 0)`; its corner numbers are `1` at the corner between these sides and `0` at the others. -/
theorem cornerNumber_triangle_arc :
    cornerNumber triangle ![1, 1, 0] () = ![1, 0, 0] := by
  funext i
  fin_cases i
  · exact (cornerNumber_eq_half _ _ 2 (by decide)).trans (by norm_num)
  · exact (cornerNumber_eq_half _ _ 0 (by decide)).trans (by norm_num)
  · exact (cornerNumber_eq_half _ _ 0 (by decide)).trans (by norm_num)

/-- The weights `(3, 2, 1)` of the ideal triangle, three arcs: two at the corner between the sides
`0` and `1`, none at the corner between the sides `1` and `2`, and one at the third corner. -/
theorem cornerNumber_triangle_arcs :
    cornerNumber triangle ![3, 2, 1] () = ![2, 0, 1] := by
  funext i
  fin_cases i
  · exact (cornerNumber_eq_half _ _ 4 (by decide)).trans (by norm_num)
  · exact (cornerNumber_eq_half _ _ 0 (by decide)).trans (by norm_num)
  · exact (cornerNumber_eq_half _ _ 2 (by decide)).trans (by norm_num)

/-- In the once-punctured torus a small loop around the puncture meets every edge twice, and cuts
off every corner once. -/
theorem cornerNumber_puncturedTorus_loop (f : Fin 2) (i : Fin 3) :
    cornerNumber Surface.IdealTriangulation.puncturedTorus.side (fun _ => 2) f i = 1 := by
  norm_num [cornerNumber]

/-- The closed curve of slope `(1, 2)` of the once-punctured torus, the graph of `z ↦ -z ^ 2`. Its
corner numbers, computed from its edge coordinates `(2, 1, 1)`, are `1, 0, 1` in the first
triangle, whose sides are the edges `0, 1, 2`, and `1, 1, 0` in the second, whose sides are the
edges `2, 0, 1`. -/
theorem cornerNumber_puncturedTorus_negSq :
    cornerNumber Surface.IdealTriangulation.puncturedTorus.side
        (fun e => ((Surface.IdealTriangulation.puncturedTorus.edgeCoordinates
          {x : Surface.puncturedTorus |
            (x : Circle × Circle).2 = -(x : Circle × Circle).1 ^ 2} e).toNat : ℤ)) =
      ![![1, 0, 1], ![1, 1, 0]] := by
  rw [Surface.IdealTriangulation.EdgeCoordinatesSanity.edgeCoordinates_puncturedTorus_negSq]
  have hs : Surface.IdealTriangulation.puncturedTorus.side = ![![0, 1, 2], ![2, 0, 1]] := rfl
  rw [hs]
  have hk : (fun e => (((![2, 1, 1] : Fin 3 → ℕ∞) e).toNat : ℤ)) = ![2, 1, 1] := by
    funext e
    fin_cases e <;> rfl
  rw [hk]
  funext f i
  fin_cases f <;> fin_cases i
  · exact (cornerNumber_eq_half _ _ 2 (by decide)).trans (by norm_num)
  · exact (cornerNumber_eq_half _ _ 0 (by decide)).trans (by norm_num)
  · exact (cornerNumber_eq_half _ _ 2 (by decide)).trans (by norm_num)
  · exact (cornerNumber_eq_half _ _ 2 (by decide)).trans (by norm_num)
  · exact (cornerNumber_eq_half _ _ 2 (by decide)).trans (by norm_num)
  · exact (cornerNumber_eq_half _ _ 0 (by decide)).trans (by norm_num)

/-! ### What fails -/

/-- The weights `(1, 0, 0)` of the ideal triangle have the corner number `1 / 2`: no curve that
crosses the triangle in arcs between different sides has these weights. -/
theorem cornerNumber_triangle_half : cornerNumber triangle ![1, 0, 0] () 0 = 1 / 2 :=
  (cornerNumber_eq_half _ _ 1 (by decide)).trans (by norm_num)

/-- The weights `(0, 0, 2)` of the ideal triangle, of an arc with both ends on the side `2`, have
the corner number `-1` at the opposite corner. -/
theorem cornerNumber_triangle_neg : cornerNumber triangle ![0, 0, 2] () 0 = -1 :=
  (cornerNumber_eq_half _ _ (-2) (by decide)).trans (by norm_num)

end Published2.Triangulation.CornerNumberSanity
