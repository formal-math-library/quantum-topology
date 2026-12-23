/-
Tests for the complementary checkerboard colouring.
-/
import Canon.Diagram.CheckerboardColouring.Sanity
import Canon.Published3.LinkDiagram.ComplementaryColouring
import Canon.Published3.LinkDiagram.TaitGraph.Sanity

/-!
# Tests for the complementary checkerboard colouring

* Exchanging the colours twice gives back the colouring.  A diagram in one piece has no other
  colourings than these two.
* The vertices of the Tait graph of the complementary colouring are the white regions; the edge of a
  crossing joins the regions of the white corners.  Together the two Tait graphs have as many
  vertices as Euler's formula says, and each has the positive edges where the other has the negative
  ones.
* The Tait graph of the trefoil with the three regions with two corners in black has three vertices,
  and that of the complementary colouring has two.
-/

namespace Published3.LinkDiagram.ComplementaryColouringSanity

open Diagram LinkPoly TaitGraphSanity

open scoped Graph

variable {D : PD} (χ : {χ : D.Dart → Bool // D.IsCheckerboardColouring χ})

/-- Exchanging the colours twice gives back the colouring. -/
theorem complementaryColouring_complementaryColouring :
    complementaryColouring (complementaryColouring χ) = χ :=
  Subtype.ext (funext fun d => Bool.not_not (χ.1 d))

/-- If the diagram has a crossing, the complementary colouring is a different one. -/
theorem complementaryColouring_ne (d : D.Dart) : complementaryColouring χ ≠ χ := fun h =>
  Bool.not_ne_self (χ.1 d) (congrFun (congrArg Subtype.val h) d)

/-- A diagram in one piece has only two colourings, which are complementary. -/
theorem eq_or_eq_complementaryColouring (hD : D.numPieces ≤ 1)
    (ψ : {χ : D.Dart → Bool // D.IsCheckerboardColouring χ}) :
    ψ = χ ∨ ψ = complementaryColouring χ :=
  (PD.CheckerboardColouringSanity.IsCheckerboardColouring.eq_or_eq_not hD χ.2 ψ.2).imp
    (fun h => Subtype.ext (funext h)) fun h => Subtype.ext (funext h)

/-! ### The Tait graphs -/

/-- The vertices of the Tait graph of the complementary colouring are the white regions. -/
theorem regionAt_mem_iff_notMem (d : D.Dart) :
    regionAt D d ∈ V(taitGraph D (complementaryColouring χ).2) ↔
      regionAt D d ∉ V(taitGraph D χ.2) := by
  rw [regionAt_mem_iff, regionAt_mem_iff, Bool.not_eq_true]
  exact Bool.not_eq_eq_eq_not

/-- In the Tait graph of the complementary colouring the edge of a crossing joins the regions of its
two white corners. -/
theorem isLink_of_white (c : D.Crossing) (i : ZMod 4) (hi : χ.1 (c, i) = false) :
    (taitGraph D (complementaryColouring χ).2).IsLink c (regionAt D (c, i))
      (regionAt D (c, i + 2)) :=
  ⟨i, congrArg (!·) hi, rfl, rfl⟩

/-- The two Tait graphs of a diagram have together two vertices more than the diagram has
crossings, for a diagram in one piece with a crossing. -/
theorem ncard_add_ncard :
    V(taitGraph D χ.2).ncard + V(taitGraph D (complementaryColouring χ).2).ncard =
      D.numCrossings + 2 * D.numPieces + 2 * D.loops :=
  ncard_vertexSet_add χ.2

/-- The positive edges of the Tait graph of the complementary colouring are the negative edges of
the Tait graph. -/
theorem isPositiveEdge_complementaryColouring_iff (c : D.Crossing) :
    IsPositiveEdge D (complementaryColouring χ).1 c ↔ ¬ IsPositiveEdge D χ.1 c :=
  isPositiveEdge_not χ.2 c

/-- The Tait graph of the trefoil with the regions with two corners in black has three vertices, and
that of the complementary colouring has two. -/
theorem trefoil_ncard :
    V(taitGraph HomflyExample.trefoilLeft trefoil_bigons).ncard = 3 ∧
      V(taitGraph HomflyExample.trefoilLeft
        (complementaryColouring ⟨_, trefoil_bigons⟩).2).ncard = 2 :=
  ⟨trefoil_triangle.1, trefoil_theta.1⟩

end Published3.LinkDiagram.ComplementaryColouringSanity
