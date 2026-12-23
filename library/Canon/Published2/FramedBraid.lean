/-
Ribbon diagrams over the square that are braids.
-/
import Canon.RibbonGraph.Diagram

/-!
# Framed braids

Among the coloured ribbon diagrams over the square are the braids: their strands run from the
bottom to the top of the cube and never turn back.

## Main definitions

* `Published2.FramedBraid.IsBraid D`: the ribbon diagram `D` is a framed braid.
-/

universe v u

namespace Published2.FramedBraid

open CategoryTheory MonoidalCategory

/-- The coloured ribbon diagram `D` over the square is a **framed braid**: all its components are
ribbons, so that there are no annuli and no coupons, and at no point of a ribbon is the tangent
vector of the core horizontal.

See more: cdm-vassiliev-book p.29
Convention: the strands are framed, directed and coloured, with any finite sets of ends on the bottom and top of the cube; nothing is asked of the framing. -/
structure IsBraid {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
    {A B : RibbonGraphB.Boundary C} (D : RibbonGraphB.Diagram A B) : Prop where
  coupons_eq_zero : D.graph.coupons = 0
  annular_eq_false (r : Fin D.graph.ribbons) : D.graph.annular r = false
  deriv_ne_zero (r : Fin D.graph.ribbons) (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    (deriv (D.strand r) s).2.2 ≠ 0

end Published2.FramedBraid
