/-
Tests for the relation of lying on one component of a link diagram.
-/
import Canon.Diagram.Witnesses.Standard
import Canon.Diagram.Witnesses.ThreeComponent
import Canon.Lemmas.Diagram.Component
import Canon.Lemmas.Diagram.PresentsComponents
import Canon.Published3.Diagram.SameComponent

/-!
# Tests for the relation of lying on one component

The classes of the relation on the Hopf link, the trefoil and a link with three components; the
relation is the finest one that joins the ends of arcs and opposite ends at crossings; it tells
which ends lie on one curve of the plane diagram; and its classes, with the components without
crossings, number the components of the link.
-/

namespace Published3

namespace SameComponentSanity

open Diagram Diagram.Example

instance (D : PD) : DecidableRel (sameComponent D).r := D.instDecidableRelComponentSetoid

/-- In the Hopf link the two strands at a crossing lie on different components, the two ends of
one strand on the same. -/
theorem sameComponent_hopf :
    (∀ c i, ¬ sameComponent hopf (c, i) (c, i + 1)) ∧
      ∀ c i, sameComponent hopf (c, i) (c, i + 2) := by
  decide

/-- In the standard diagram of the trefoil all ends lie on one component. -/
theorem sameComponent_trefoilLeft : ∀ d d', sameComponent trefoilLeft d d' := by decide

/-- In a diagram of a link with three components there are three classes of ends. -/
theorem card_quotient_threeComponent :
    Nat.card (Quotient (sameComponent threeComponent)) = 3 := by
  rw [Nat.card_eq_fintype_card]
  decide +kernel

/-- The relation is the one that the components of the diagram induce on the ends. -/
theorem sameComponent_iff_componentOf_eq (D : PD) (d d' : D.Dart) :
    sameComponent D d d' ↔ D.componentOf d = D.componentOf d' :=
  (D.componentOf_eq_iff_rel d d').symm

/-- The two ends of an arc lie on one component. -/
theorem sameComponent_edge (D : PD) (d : D.Dart) : sameComponent D d (D.edge d) :=
  Relation.EqvGen.rel _ _ (Or.inl rfl)

/-- Opposite ends at a crossing lie on one component. -/
theorem sameComponent_opp (D : PD) (d : D.Dart) : sameComponent D d (D.opp d) :=
  Relation.EqvGen.rel _ _ (Or.inr rfl)

/-- The relation is the finest equivalence relation that joins the two ends of each arc and
opposite ends at each crossing. -/
theorem sameComponent_le (D : PD) (r : Setoid D.Dart) (he : ∀ d, r d (D.edge d))
    (ho : ∀ d, r d (D.opp d)) : sameComponent D ≤ r := by
  refine Setoid.eqvGen_le ?_
  rintro d _ (rfl | rfl)
  · exact he d
  · exact ho d

/-- The classes of ends and the components without crossings are together the components of the
link. -/
theorem card_quotient_add_loops (D : PD) :
    Nat.card (Quotient (sameComponent D)) + D.loops = D.numComponentsB := by
  rw [← D.card_component, ← Nat.card_eq_fintype_card]
  change _ = Nat.card (Quotient D.componentSetoid ⊕ Fin D.loops)
  rw [Nat.card_sum, Nat.card_fin]
  rfl

/-- In a code read off a plane diagram two ends lie on one component exactly when they sit on one
curve of the plane diagram. -/
theorem sameComponent_iff_of_isMarking {k : ℕ} {P : PD} {o : P.Orientation} {D : PlaneDiagram k}
    {comp : P.Dart → Fin k} {par : P.Dart → ℝ} (h : P.IsMarking o D comp par) (d d' : P.Dart) :
    sameComponent P d d' ↔ comp d = comp d' :=
  ⟨h.comp_eq_of_rel, h.rel_of_comp_eq⟩

end SameComponentSanity

end Published3
