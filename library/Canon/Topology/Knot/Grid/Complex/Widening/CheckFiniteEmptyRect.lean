import Canon.Topology.Knot.Grid.Complex
import Mathlib.Data.Fintype.Prod

namespace Grid.Complex.Sanity

/-- For every grid number `n` and all generators `x`, `y`, the empty rectangles `Rect°(x, y)` form
a finite type: a rectangle is fixed by its four circles. -/
theorem finite_emptyRect {n : ℕ} (x y : Equiv.Perm (Fin n)) : Finite (Grid.EmptyRect x y) := by
  have hR : Finite (Grid.Rectangle n) :=
    Finite.of_injective (fun r : Grid.Rectangle n => (r.left, r.right, r.bottom, r.top)) (by
      rintro ⟨a, b, c, d, _, _⟩ ⟨a', b', c', d', _, _⟩ h
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl⟩ := h
      rfl)
  exact Subtype.finite

end Grid.Complex.Sanity
