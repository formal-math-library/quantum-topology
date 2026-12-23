/-
Tests of the reflected link diagram.
-/
import Canon.Published3.Diagram.ReflectedDiagram
import Canon.Published3.Diagram.AbstractLinkDiagram.Sanity
import Canon.Diagram.Witnesses.Standard
import Canon.Lemmas.Diagram.TurnOver

/-!
# Tests of reflected link diagrams

* Reflecting twice gives the diagram back; the reflected picture of a diagram in the plane lies in
  the plane (`exists_ofPD_eq`).
* The left-handed trefoil is reflected to the right-handed one, and is not its own reflection.
* Reflecting a diagram and changing all its crossings gives the diagram of the same link seen from
  the other side of the plane (`ofPD_turnOver`), which has the same bracket.  So the reflected
  diagram has the bracket of the diagram with all crossings changed.
* Yet these two are different pictures: so for a triangle with a curl at each corner.
* The signs of the crossings are reversed, those of a virtual link too.
-/

namespace Published3.AbstractLinkDiagram

namespace ReflectTest

open Diagram Diagram.Example Sanity

/-! ### First properties -/

/-- Reflecting a diagram twice gives it back. -/
theorem reflect_reflect (A : AbstractLinkDiagram) : A.reflect.reflect = A := by
  obtain ⟨n, E, h1, h2, o, h3, l⟩ := A
  simp [reflect]

/-- At a crossing the ends number `0` and `2` keep their names, and the ends number `1` and `3`
exchange theirs. -/
theorem edge_reflect (A : AbstractLinkDiagram) (c : Fin A.numCrossings) :
    A.reflect.edge (c, 1) = ((A.edge (c, 3)).1, -(A.edge (c, 3)).2) ∧
      A.reflect.edge (c, 0) = ((A.edge (c, 0)).1, -(A.edge (c, 0)).2) :=
  ⟨rfl, by simp [reflect]⟩

/-- No crossing is changed. -/
theorem isOver_reflect (A : AbstractLinkDiagram) (d : Fin A.numCrossings × ZMod 4) :
    A.reflect.isOver d = A.isOver d := by
  have key : ∀ f : ZMod 4 → Bool, (∀ j, f (j + 1) = !f j) → ∀ j, f (-j) = f j := by decide
  exact key (fun j => A.isOver (d.1, j)) (A.isOver_add_one d.1) d.2

/-! ### Diagrams in the plane -/

/-- **Reflecting a diagram and changing all its crossings** gives the diagram of the same link seen
from the other side of the plane. -/
theorem ofPD_turnOver (P : PD) : (ofPD P.mirror).reflect = ofPD P.turnOver := rfl

/-- The reflected picture of a diagram in the plane is one in the plane. -/
theorem exists_ofPD_eq (P : PD) : ∃ Q : PD, ofPD Q = (ofPD P).reflect := by
  refine ⟨P.turnOver.mirror, ?_⟩
  have h : ofPD P.mirror.mirror = ofPD P := by
    obtain ⟨n, E, h1, h2, o, h3, l⟩ := P
    simp [ofPD, PD.mirror]
  rw [← h]
  rfl

/-- The reflected diagram has the Kauffman bracket of the diagram with all crossings changed. -/
theorem kauffmanBracket_reflect {P Q : PD} (h : ofPD Q = (ofPD P).reflect) :
    LinkPoly.kauffmanBracket Q = LinkPoly.kauffmanBracket P.mirror := by
  have h1 : (ofPD P).reflect = ofPD P.mirror.turnOver := by
    obtain ⟨n, E, h1, h2, o, h3, l⟩ := P
    simp [ofPD, PD.mirror, PD.turnOver, reflect]
  have h2 : Q = P.mirror.turnOver :=
    planeEquiv.injective (Subtype.ext (h.trans h1))
  rw [h2, LinkPoly.kauffmanBracket_turnOver]

/-! ### Examples -/

/-- The reflected left-handed trefoil is the right-handed trefoil. -/
theorem same_reflect_trefoil : Same (ofPD trefoilLeft).reflect (ofPD trefoilRight) := by
  decide +kernel

/-- It is not the left-handed trefoil. -/
theorem not_same_reflect_trefoil : ¬ Same (ofPD trefoilLeft).reflect (ofPD trefoilLeft) := by
  decide +kernel

/-- Circles without crossings are their own reflection. -/
theorem reflect_circles (n : ℕ) :
    (OrientedAbstractLinkDiagram.circles n).toAbstractLinkDiagram.reflect =
      (OrientedAbstractLinkDiagram.circles n).toAbstractLinkDiagram := by
  simp only [reflect, OrientedAbstractLinkDiagram.circles]
  congr
  funext d
  exact d.1.elim0

/-- The arcs of a triangle with a curl at each corner; the curls do not all lie on one side. -/
def curlsEdge (d : Fin 3 × ZMod 4) : Fin 3 × ZMod 4 :=
  ![![(0, 1), (0, 0), (1, 0), (2, 0)], ![(0, 2), (1, 2), (1, 1), (2, 3)],
    ![(0, 3), (2, 2), (2, 1), (1, 3)]] d.1 d.2

/-- A diagram of the unknot with three crossings: a triangle with a curl at each corner. -/
def curls : PD :=
  haveI : Fact (IsPlanarPairing curlsEdge) := ⟨by decide +kernel⟩
  ⟨3, curlsEdge, by decide, by decide, PD.overOfOdd fun _ => true, PD.overOfOdd_rot _, 0⟩

/-- **Reflecting is not changing all crossings**: the two pictures differ. -/
theorem not_same_reflect_mirror : ¬ Same (ofPD curls).reflect (ofPD curls.mirror) := by
  decide +kernel

/-! ### Signs -/

/-- The reflected diagram with the directions carried over. -/
def reflectDirected (X : OrientedAbstractLinkDiagram) : OrientedAbstractLinkDiagram :=
  { X.toAbstractLinkDiagram.reflect with
    out := fun d => X.out (d.1, -d.2)
    out_edge := fun d => by
      change X.out ((X.edge (d.1, -d.2)).1, -(-(X.edge (d.1, -d.2)).2)) = _
      rw [neg_neg]
      exact X.out_edge _
    out_add_two := fun c i => by
      have h : -(i + 2) = -i + 2 := by revert i; decide
      change X.out (c, -(i + 2)) = _
      rw [h]
      exact X.out_add_two c (-i) }

/-- **Reflection reverses the sign of every crossing.** -/
theorem sign_reflectDirected (X : OrientedAbstractLinkDiagram) (c : Fin X.numCrossings) :
    sign (reflectDirected X) c = -sign X c := by
  have key : ∀ f g : ZMod 4 → Bool, (∀ j, f (j + 1) = !f j) → (∀ j, g (j + 2) = !g j) →
      (if (g (-0) == g (-1)) != f (-1) then (1 : ℤ) else -1) =
        -(if (g 0 == g 1) != f 1 then 1 else -1) := by decide
  exact key (fun i => X.isOver (c, i)) (fun i => X.out (c, i)) (X.isOver_add_one c)
    (X.out_add_two c)

end ReflectTest

end Published3.AbstractLinkDiagram
