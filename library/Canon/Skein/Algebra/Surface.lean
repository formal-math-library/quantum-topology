import Canon.Skein.Link.VerticalPicture
import Canon.Skein.Module.Basic
import Canon.Skein.MultiCurve.DehnThurston
import Mathlib.Algebra.FreeAlgebra
import Mathlib.Algebra.RingQuot

/-!
# Upper and lower halves of a thickened surface

The map `thickeningHalf F up` compresses `F × [-1, 1]` vertically onto one of its two halves.
It is the ingredient from which stacking in a thickened surface is built.
-/

noncomputable section

open Set

variable (F : Type*)

/-- The vertical compression of `F × [-1, 1]` onto its upper half when `up` is `true`, and onto
its lower half when `up` is `false`. The surface coordinate is left alone. -/
def thickeningHalf (up : Bool) (q : F × Icc (-1 : ℝ) 1) : F × Icc (-1 : ℝ) 1 :=
  (q.1,
    ⟨((q.2 : ℝ) + if up then 1 else -1) / 2, by
      have lo : (-1 : ℝ) ≤ (q.2 : ℝ) := q.2.2.1
      have hi : (q.2 : ℝ) ≤ 1 := q.2.2.2
      refine ⟨?_, ?_⟩
      · split_ifs <;> linarith
      · split_ifs <;> linarith⟩)
