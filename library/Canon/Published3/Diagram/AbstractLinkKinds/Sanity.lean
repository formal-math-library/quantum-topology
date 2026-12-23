/-
Tests of the kinds of abstract link diagrams.
-/
import Canon.Diagram.KnotDiagram
import Canon.Diagram.Positive
import Canon.Published3.Diagram.AbstractLinkDiagram.Sanity
import Canon.Published3.Diagram.AbstractLinkKinds

/-!
# Tests of the kinds of abstract link diagrams

* Knot diagrams are the diagrams with one component; in the plane they are the knot diagrams
  `Diagram.PD.IsKnotDiagram`.  The virtual trefoil is one, the virtual Hopf link is not.
* The planar diagrams are the link diagrams of the plane, and the diagrams of genus zero.
* A diagram is positive when every crossing has sign `1`; in the plane this is
  `Diagram.PD.IsPositive`.
-/

namespace Published3.AbstractLinkDiagram

namespace KindsSanity

open Diagram Diagram.BasicTest Sanity

/-- The components: classes of ends joined along arcs and straight across crossings, and circles. -/
theorem numComponents_eq (A : AbstractLinkDiagram) : numComponents A =
    Nat.card (Quotient (Relation.EqvGen.setoid fun x y : Fin A.numCrossings × ZMod 4 =>
      y = A.edge x ∨ y = (x.1, x.2 + 2))) + A.loops := by
  have h := StateCircles.card_sameCycle_quotient
    (α := Function.Involutive.toPerm A.edge A.edge_edge) (τ := across A) A.edge_edge A.edge_ne
    (across_across A) (across_ne A)
  unfold numComponents
  rw [numCycles_eq_card, h, Nat.mul_div_cancel_left _ (by norm_num : 0 < 2)]
  rfl

/-- **A knot diagram is a diagram with one component.** -/
theorem isKnotDiagram_iff (A : AbstractLinkDiagram) : A.IsKnotDiagram ↔ numComponents A = 1 := by
  rw [numComponents_eq]
  constructor
  · rintro (⟨h0, h1⟩ | ⟨h0, h1, h2⟩)
    · have : IsEmpty (Fin A.numCrossings × ZMod 4) := by rw [h0]; infer_instance
      rw [h1, Nat.card_of_isEmpty]
    · rw [h1, add_zero, Nat.card_eq_one_iff_unique]
      refine ⟨⟨fun a b => ?_⟩, ⟨Quotient.mk _ (⟨0, Nat.pos_of_ne_zero h0⟩, 0)⟩⟩
      induction a using Quotient.inductionOn
      induction b using Quotient.inductionOn
      exact Quotient.sound (h2 _ _)
  · intro h
    by_cases h0 : A.numCrossings = 0
    · have : IsEmpty (Fin A.numCrossings × ZMod 4) := by rw [h0]; infer_instance
      rw [Nat.card_of_isEmpty, zero_add] at h
      exact Or.inl ⟨h0, h⟩
    · have hne : Nonempty (Quotient (Relation.EqvGen.setoid
          fun x y : Fin A.numCrossings × ZMod 4 => y = A.edge x ∨ y = (x.1, x.2 + 2))) :=
        ⟨Quotient.mk _ (⟨0, Nat.pos_of_ne_zero h0⟩, 0)⟩
      have hpos := Nat.card_pos_iff.2 ⟨hne, inferInstance⟩
      refine Or.inr ⟨h0, by omega, fun x y => ?_⟩
      have h1 := (Nat.card_eq_one_iff_unique.1 (by omega : Nat.card (Quotient
        (Relation.EqvGen.setoid fun x y : Fin A.numCrossings × ZMod 4 =>
          y = A.edge x ∨ y = (x.1, x.2 + 2))) = 1)).1
      exact Quotient.exact (h1.elim (Quotient.mk _ x) (Quotient.mk _ y))

/-- In the plane the knot diagrams are those of the library. -/
theorem isKnotDiagram_ofPD (P : PD) : (ofPD P).IsKnotDiagram ↔ P.IsKnotDiagram := by
  rw [isKnotDiagram_iff, numComponents_ofPD]
  exact ⟨fun h => ⟨P.planar.out, h⟩, fun h => h.2⟩

/-- The virtual trefoil is a knot diagram. -/
theorem isKnotDiagram_virtualTrefoil : virtualTrefoil.IsKnotDiagram := by
  rw [isKnotDiagram_iff]
  decide

/-- The virtual Hopf link is no knot diagram, though it is in one piece. -/
theorem not_isKnotDiagram_virtualHopf : ¬ virtualHopf.IsKnotDiagram := by
  rw [isKnotDiagram_iff]
  decide

/-- One circle is a knot diagram; no circle and two circles are not. -/
theorem isKnotDiagram_circles (n : ℕ) :
    (OrientedAbstractLinkDiagram.circles n).IsKnotDiagram ↔ n = 1 := by
  rw [isKnotDiagram_iff, (circles_spec n).2]

/-- **The planar diagrams are the link diagrams in the plane.** -/
theorem isPlanar_iff (A : AbstractLinkDiagram) : A.IsPlanar ↔ ∃ P : PD, ofPD P = A :=
  ⟨fun h => ⟨toPD A h, rfl⟩, fun ⟨P, h⟩ => h ▸ P.planar.out⟩

/-- They are the diagrams of genus zero. -/
theorem isPlanar_iff_genus (A : AbstractLinkDiagram) : A.IsPlanar ↔ ∀ g : ℕ,
    faceCount A.edge A.edge_edge + 2 * g = A.numCrossings + 2 * pieceCount A.edge → g = 0 :=
  isPlanarPairing_iff_genus A.edge A.edge_edge A.edge_ne

/-- A diagram in two pieces and the empty diagram are planar. -/
theorem isPlanar_pieces : (ofPD twoCurls).IsPlanar ∧ (ofPD (BasicTest.circles 0)).IsPlanar := by
  decide

/-- The virtual Hopf link and the virtual trefoil are not planar. -/
theorem not_isPlanar_virtual : ¬ virtualHopf.IsPlanar ∧ ¬ virtualTrefoil.IsPlanar := by decide

/-- A diagram is positive when all its crossings have sign `1`. -/
theorem isPositive_iff (X : OrientedAbstractLinkDiagram) :
    X.IsPositive ↔ ∀ c, sign X c = 1 := by
  have key : ∀ f g : ZMod 4 → Bool, (∀ j, f (j + 1) = !f j) → (∀ j, g (j + 2) = !g j) →
      ((∀ i, f i = true → g i = true → g (i + 1) = true) ↔
        (if (g 0 == g 1) != f 1 then (1 : ℤ) else -1) = 1) := by decide
  exact forall_congr' fun c => key (fun j => X.isOver (c, j)) (fun j => X.out (c, j))
    (X.isOver_add_one c) (X.out_add_two c)

/-- In the plane the positive diagrams are those of the library. -/
theorem isPositive_ofOriented (P : PD) (o : P.Orientation) :
    (ofOriented P o).IsPositive ↔ P.IsPositive o := isPositive_iff _

/-- The right-handed trefoil is positive, the left-handed one is not. -/
theorem isPositive_trefoil :
    (ofOriented (trefoil false) (trefoilOrientation false)).IsPositive ∧
      ¬ (ofOriented (trefoil true) (trefoilOrientation true)).IsPositive := by
  rw [isPositive_ofOriented, isPositive_ofOriented]
  decide

/-- One of the two directions of its over strand makes the virtual Hopf link positive. -/
theorem isPositive_directedHopf :
    (directedHopf true).IsPositive ∧ ¬ (directedHopf false).IsPositive := by decide

end KindsSanity

end Published3.AbstractLinkDiagram
