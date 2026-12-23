import Canon.Other.Proofs.Category.ModifiedTrace
import Canon.Other.Proofs.Category.Ribbon.Pivotal
import Canon.Other.Proofs.QuantumInvariant.ClosedRibbonGraph

/-!
# Cutting presentations and renormalised values of closed ribbon graphs

A closed ribbon graph with an edge in an ideal is cut at that edge into a graph with one end at
the bottom and one at the top. The modified trace of the evaluation of the cut graph is the
renormalised value of the closed one.
-/

open CategoryTheory MonoidalCategory

namespace Canon

universe w v u v' u'

namespace SlicedTangle

variable {κ : Type u'} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v'}

/-- The right closure of a diagram with one end at the bottom and the same end at the top: its
top is joined to its bottom by a strand to the right.

-/
def closeUp {a : TangleEnd κ} (T : SlicedTangle κ Coupon [a] [a]) : SlicedTangle κ Coupon [] [] :=
  (ofGenerator (.cup a)).comp ((T.whiskerRight [a.flip]).comp (ofGenerator (.cap a)))

end SlicedTangle

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- Some edge of the closed graph `L` has its colour in the class `I` of objects: one of the lines
between the slices of the diagram meets a strand with such a colour.


-/
def HasEdgeColouredIn (L : ClosedRibbonGraphDiagram C) (I : ObjectProperty C) : Prop :=
  ∃ x ∈ L.slices, ∃ a ∈ x.src ++ x.tgt, I a.1

/-- A cutting presentation of a closed coloured ribbon graph `L`: a graph with the same single
end, its section `(V, ε)` of either direction, at the bottom and at the top, whose closure is
isotopic to `L`.


-/
def IsCuttingPresentation (L : ClosedRibbonGraphDiagram C) {a : TangleEnd C}
    (T : SlicedTangle C (CouponColour C) [a] [a]) : Prop :=
  SlicedTangle.Equivalent T.closeUp L

variable [BraidedCategory C] [RibbonCategory C]

/-- The endomorphism of `V` to which a coloured ribbon graph with one upward end coloured `V` at
the bottom and at the top is evaluated. -/
def cutEndomorphism {V : C} (T : SlicedTangle C (CouponColour C) [(V, true)] [(V, true)]) :
    V ⟶ V :=
  (tensorListSingletonIso (endObject id) (V, true)).inv ≫
    T.eval id (fun _ _ f => f) ≫ (tensorListSingletonIso (endObject id) (V, true)).hom

variable (k : Type w) [CommRing k] [Preadditive C] [Linear k C]

/-- `x` is a renormalised value of the closed coloured ribbon graph `L`, for a family `t` of
linear forms on the endomorphisms of objects in `I` (in the source, a modified trace on an
ideal): it is the form of `V` at the evaluation of a cutting presentation of `L` at a colour `V`
in `I`.


-/
def IsRenormalizedValue (I : ObjectProperty C) (t : ∀ P : C, I P → ((P ⟶ P) →ₗ[k] k))
    (L : ClosedRibbonGraphDiagram C) (x : k) : Prop :=
  ∃ (V : C) (hV : I V) (T : SlicedTangle C (CouponColour C) [(V, true)] [(V, true)]),
    IsCuttingPresentation L T ∧ x = t V hV (cutEndomorphism T)

end Canon
