/-
The notation `∅` for the empty boundary of ribbon diagrams.
-/
import Canon.RibbonGraph.Monoidal

/-!
# The empty boundary

The boundary with no point, `RibbonGraphB.Boundary.empty`, is written `∅`.  A ribbon diagram from
`∅` to `∅` has no free end: it is a closed coloured ribbon graph in the cube.
-/

universe v u

namespace RibbonGraphB

variable {C : Type u} [CategoryTheory.Category.{v} C]

/-- The boundary with no point is written `∅`. -/
instance : EmptyCollection (Boundary C) :=
  ⟨Boundary.empty⟩

end RibbonGraphB
