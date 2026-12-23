import Canon.Other.Proofs.QuantumInvariant.RibbonGraph

/-!
# Diagrams of closed coloured ribbon graphs

A closed ribbon graph in space coloured by a rigid monoidal category is given up to isotopy by a
diagram of it in the plane: a sliced diagram without ends at the bottom or at the top, with coupons
coloured by morphisms.
-/

open CategoryTheory MonoidalCategory

namespace Canon

universe v u

variable (C : Type u) [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- A diagram of a closed `C`-coloured ribbon graph: the drawing in the plane by which such a
graph is depicted, cut by horizontal lines into slices that hold one crossing, extremum or coupon
each. Strands are coloured by objects of `C`, coupons by morphisms of `C`, and no end is left at
the bottom or at the top. Diagrams of isotopic graphs are related by `SlicedTangle.Equivalent`.


-/
abbrev ClosedRibbonGraphDiagram : Type (max u v) :=
  SlicedTangle C (CouponColour C) ([] : List (C × Bool)) ([] : List (C × Bool))

variable {C}

/-- The ends of a diagram on the lower and on the upper line of each slice, from the bottom. -/
def ClosedRibbonGraphDiagram.lines (L : ClosedRibbonGraphDiagram C) :
    List (List (C × Bool) × List (C × Bool)) :=
  L.slices.map fun x => (x.src, x.tgt)

end Canon
