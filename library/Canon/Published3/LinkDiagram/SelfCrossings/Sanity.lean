import Canon.Diagram.Witnesses.Standard
import Canon.Lemmas.Homfly.Examples
import Canon.Published3.LinkDiagram.SelfCrossings
import Mathlib.Algebra.BigOperators.Fin

/-!
# Tests for the self-crossings of the components of a link diagram

Every crossing is either mixed or a self-crossing of exactly one component, the sum of the signs of
the self-crossings is the framing of the component, and a component passes twice through its
self-crossings and once through its crossings with the other components.
-/

namespace Published3.LinkDiagram.SelfCrossingsSanity

open Diagram Diagram.PD LinkPoly

/-- Property. A crossing is mixed exactly when it is a self-crossing of no component, and otherwise
it is a self-crossing of exactly one component. -/
theorem existsUnique_iff (D : PD) (c : D.Crossing) :
    (∃! i, c ∈ selfCrossings D i) ↔ ¬ D.IsMixedCrossing c := by
  simp only [selfCrossings, Finset.mem_filter, Finset.mem_univ, true_and, IsMixedCrossing, not_not]
  constructor
  · rintro ⟨i, ⟨h1, h2⟩, -⟩
    exact h1.trans h2.symm
  · intro h
    exact ⟨D.overComponent c, ⟨rfl, h.symm⟩, fun j hj => hj.1.symm⟩

/-- Property. The mixed crossings and the self-crossings of all the components are all the
crossings. -/
theorem card_add (D : PD) :
    (Finset.univ.filter D.IsMixedCrossing).card + ∑ i, (selfCrossings D i).card =
      D.numCrossings := by
  have h : ∀ i, selfCrossings D i = (Finset.univ.filter fun c => ¬ D.IsMixedCrossing c).filter
      fun c => D.overComponent c = i := by
    intro i
    ext c
    simp only [selfCrossings, Finset.mem_filter, Finset.mem_univ, true_and, IsMixedCrossing,
      not_not]
    exact ⟨fun h => ⟨h.1.trans h.2.symm, h.1⟩, fun h => ⟨h.2, h.1.symm.trans h.2⟩⟩
  simp only [h]
  rw [← Finset.card_eq_sum_card_fiberwise fun c _ => Finset.mem_coe.2 (Finset.mem_univ _),
    Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fin]

/-- Property. The sum of the signs of the self-crossings of a component is its framing, the
diagonal entry of the linking matrix. -/
theorem sum_sign (D : PD) (o : D.Orientation) (i : D.Component) :
    ∑ c ∈ selfCrossings D i, D.sign o c = D.linkingMatrix o i i :=
  rfl

/-- Property. A component passes twice through each of its self-crossings and once through each of
its crossings with other components: the component has four and two of the darts there. -/
theorem card_darts (D : PD) (i : D.Component) :
    (Finset.univ.filter fun d => D.componentOf d = i).card =
      4 * (selfCrossings D i).card + 2 * (Finset.univ.filter fun c =>
        D.IsMixedCrossing c ∧ (D.overComponent c = i ∨ D.underComponent c = i)).card := by
  have h2 : ∀ d, D.componentOf (D.opp d) = D.componentOf d := fun d =>
    congrArg Sum.inl (Quotient.sound (Relation.EqvGen.symm _ _ (.rel _ _ (.inr rfl))))
  simp only [selfCrossings, Finset.card_filter, Finset.mul_sum, ← Finset.sum_add_distrib]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun c _ => ?_
  have h02 : D.componentOf (c, 2) = D.componentOf (c, 0) := h2 (c, 0)
  have h13 : D.componentOf (c, 3) = D.componentOf (c, 1) := h2 (c, 1)
  have h4 : ∀ f : ZMod 4 → ℕ, ∑ j, f j = f 0 + f 1 + f 2 + f 3 := Fin.sum_univ_four
  rw [h4, h02, h13]
  unfold IsMixedCrossing overComponent underComponent
  by_cases ho : D.oddOver c = true <;> by_cases h0 : D.componentOf (c, 0) = i <;>
    by_cases h1 : D.componentOf (c, 1) = i <;> simp [ho, h0, h1, eq_comm (a := i)]

/-- Examples. All crossings of a knot diagram are self-crossings of its component, and the Hopf link
has none. -/
theorem knots :
    (∀ i, (selfCrossings HomflyExample.trefoilLeft i).card = 3) ∧
      ∀ i, selfCrossings HomflyExample.hopf i = ∅ := by
  decide

/-- Example. The standard diagram of the Whitehead link has one self-crossing: one component has one
and the other has none. -/
theorem whitehead :
    Fintype.card Example.whitehead.Component = 2 ∧
      (∃ i, (selfCrossings Example.whitehead i).card = 1) ∧
      ∃ i, selfCrossings Example.whitehead i = ∅ := by
  decide

end Published3.LinkDiagram.SelfCrossingsSanity
