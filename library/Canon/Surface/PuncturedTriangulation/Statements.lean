/-
The number of arcs of an ideal triangulation of a punctured surface.
-/
import Canon.Surface.Basic
import Canon.Surface.PuncturedTriangulation
import Mathlib.Data.Real.Basic
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Counting the arcs of an ideal triangulation

An ideal triangulation of a closed surface of genus `g` with `n` punctures, of negative Euler
characteristic once punctured, has `6g - 6 + 3n` arcs, so that a system of positive numbers on
its arcs, such as the lambda lengths of a decorated metric, is a point of the positive orthant of
that dimension.

## Main statements

* `Surface.PuncturedIdealTriangulation.card_edges`: the count of the arcs.
-/

namespace Surface.PuncturedIdealTriangulation

variable {Sbar : Type*} [TopologicalSpace Sbar] {F E : Type*} {g n : ℕ}

/-- **The number of arcs of an ideal triangulation.**  Let `n ≥ 1` distinct points `v j` be taken
on a closed connected orientable surface `Sbar` of genus `g` with `2 - 2g - n < 0`.  An ideal
triangulation of the surface punctured at these points, a triangulation of `Sbar` by triangles
glued along sides whose set of vertices is exactly the set of the `v j`, has finitely many edges,
`6g - 6 + 3n` of them.  So the positive numbers on its arcs form the positive orthant of
dimension `6g - 6 + 3n`.

Catalogue: qt-thm-w-edge-count-of-an-ideal-triangulation-of-a-punctu
Convention: glued sides have opposite directions for the counterclockwise order of each triangle, as every gluing of triangles to an oriented surface can be given; the arcs are indexed by the edge labels.
First proved or stated (we believe): Standard. -/
theorem card_edges (hS : IsOfType Sbar g 0 0) (hn : 1 ≤ n)
    (hχ : 2 - 2 * (g : ℤ) - (n : ℤ) < 0) (v : Fin n → Sbar) (hv : Function.Injective v)
    (T : PuncturedIdealTriangulation Sbar (Set.range v) F E) :
    Finite E ∧ (Nat.card E : ℤ) = 6 * (g : ℤ) - 6 + 3 * (n : ℤ) ∧
      Nonempty ((E → {x : ℝ // 0 < x}) ≃
        (Fin (6 * g + 3 * n - 6) → {x : ℝ // 0 < x})) :=
  sorry

end Surface.PuncturedIdealTriangulation
