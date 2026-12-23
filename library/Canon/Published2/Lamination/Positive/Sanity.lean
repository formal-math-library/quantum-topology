/-
Tests for positive laminations.
-/
import Canon.FockGoncharov.CanonicalA.Sanity
import Canon.Published2.Lamination.Positive

/-!
# Tests for positive laminations

* A lamination is positive exactly when the coordinates of the three edges at each vertex satisfy
  the triangle inequalities, and then the coordinates are not negative.
* Loops around the holes make every lamination positive when their weights are large.
* On the once-punctured torus the curve with the coordinates `(1, 1, 0)` is positive, and the
  lamination with the coordinates `(3, 1, 1)` is not.  On the sphere with three punctures one loop
  of negative weight is enough to spoil positivity.
-/

namespace Published2.LaminationSanity

open FockGoncharov FockGoncharov.CanonicalASanity FockGoncharov.RibbonGraphSanity Lamination

section General

variable {E : Type*} [Fintype E] [DecidableEq E] {Γ : TrivalentRibbonGraph E}
  {l : ATropicalPoint Γ}

/-- A lamination is positive exactly when the total weight through every corner is not negative. -/
theorem isPositive_iff_corner : IsPositive l ↔ ∀ d, 0 ≤ l.corner d := by
  refine ⟨fun h d => (h d).trans (loopWeight_le_corner l d), fun h d => ?_⟩
  exact (Finset.le_inf'_iff _ _).2 fun d' _ => h d'

/-- A lamination is positive exactly when its coordinates satisfy the triangle inequalities at every
vertex of the graph. -/
theorem isPositive_iff_triangle :
    IsPositive l ↔ ∀ d, l.coord (Γ.right d).1 ≤ l.coord d.1 + l.coord (Γ.left d).1 := by
  rw [isPositive_iff_corner]
  exact forall_congr' fun d => sub_nonneg

/-- The case of graphs with three edges. -/
theorem isPositive_three_iff (Γ : TrivalentRibbonGraph (Fin 3)) (l : ATropicalPoint Γ) :
    IsPositive l ↔ ∀ d, l.coord (Γ.right d).1 ≤ l.coord d.1 + l.coord (Γ.left d).1 :=
  isPositive_iff_triangle

/-- The coordinates of a positive lamination are not negative. -/
theorem coord_nonneg (h : IsPositive l) (e : E) : 0 ≤ l.coord e := by
  have h1 := width_add_loopWeight l (e, false)
  have h2 := h (e, false)
  have h3 := h (otherEnd (e, false))
  change (l.width (e, false) : ℤ) + _ + _ = 2 * l.coord e at h1
  omega

/-- With loops of large weights around the holes every lamination becomes positive. -/
theorem exists_isPositive_addLoops (l : ATropicalPoint Γ) :
    ∃ t₀ : ℤ, ∀ t, t₀ ≤ t → IsPositive (addLoops l t) := by
  refine ⟨∑ d, |l.loopWeight d|, fun t ht d => ?_⟩
  have h1 : |l.loopWeight d| ≤ ∑ d, |l.loopWeight d| :=
    Finset.single_le_sum (f := fun d => |l.loopWeight d|) (fun d _ => abs_nonneg _)
      (Finset.mem_univ d)
  have h2 := neg_abs_le (l.loopWeight d)
  rw [addLoops_loopWeight]
  omega

end General

/-- Example: a curve of weight two on the once-punctured torus. -/
theorem isPositive_weightTwo : IsPositive weightTwo :=
  isPositive_iff_corner.2 (by decide)

/-- Non-example: the coordinates `(1, 0, 0)` on the sphere with three punctures, where the loops
around two holes have the weight one and that around the third hole has the weight minus one. -/
theorem not_isPositive_pants : ¬ IsPositive (.ofCoord ![1, 0, 0] : ATropicalPoint pants) :=
  fun h => absurd (isPositive_iff_corner.1 h) (by decide)

/-- Non-example: a lamination on the once-punctured torus with positive coordinates. -/
theorem not_isPositive_torus : ¬ IsPositive (.ofCoord ![3, 1, 1] : ATropicalPoint torus) :=
  fun h => absurd (isPositive_iff_corner.1 h) (by decide)

end Published2.LaminationSanity
