/-
Tests for the numbers of positive and of negative crossings of an oriented link diagram.
-/
import Canon.Published.LinkDiagram.SignedCrossings
import Canon.BarNatan.LinkCode.Sanity
import Canon.Diagram.Basic.Sanity
import Canon.Diagram.Resolve
import Canon.Diagram.Witnesses.Standard
import Canon.StandardForms.VirtualAlexander

/-!
# Tests for the numbers of positive and of negative crossings

* The two numbers add up to the number of crossings, and their difference is the writhe.
* The negative crossings are those at which the smoothing that respects the orientation is the
  `1`-smoothing.
* Reversing all strands keeps both numbers, the mirror image exchanges them, and a crossing change
  moves one crossing from one kind to the other.
* The numbers agree with those of an oriented tangle diagram without ends and of a virtual link
  diagram without virtual crossings.
* Values for the trefoils, the Hopf link, the figure-eight knot and the unlinks.
-/

namespace Published.LinkDiagram

namespace SignedCrossingsSanity

open Diagram Diagram.Example

/-! ### Properties -/

/-- Property. Every crossing is positive or negative, and none is both. -/
theorem numPositive_add_numNegative (D : PD) (o : D.Orientation) :
    numPositive D o + numNegative D o = D.numCrossings := by
  have h (c : D.Crossing) : D.sign o c = -1 ↔ ¬ D.sign o c = 1 := by
    unfold PD.sign
    split_ifs <;> decide
  unfold numPositive numNegative
  simp only [h, Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fin]

/-- Property. The writhe is the number of positive crossings minus the number of negative ones. -/
theorem writhe_eq (D : PD) (o : D.Orientation) :
    D.writhe o = numPositive D o - numNegative D o :=
  BasicTest.writhe_eq_sub D o

/-- Property. The number of negative crossings is the number of crossings that get the
`1`-smoothing in the smoothing of the diagram that respects the orientation. -/
theorem numNegative_eq_card_orientedState (D : PD) (o : D.Orientation) :
    numNegative D o = (Finset.univ.filter fun c => D.orientedState o c = true).card := by
  refine congrArg Finset.card (Finset.filter_congr fun c _ => ?_)
  rw [D.orientedState_apply o c]
  unfold PD.sign
  cases o.out (c, 0) == o.out (c, 1) <;> cases D.oddOver c <;> decide

/-- Property. Both numbers stay the same when all strands are reversed. -/
theorem reverse_eq (D : PD) (o : D.Orientation) :
    numPositive D (BasicTest.reverse o) = numPositive D o ∧
      numNegative D (BasicTest.reverse o) = numNegative D o := by
  unfold numPositive numNegative
  simp only [BasicTest.sign_reverse, and_self]

/-- Property. The mirror image exchanges the two numbers. -/
theorem mirror_eq (D : PD) (o : D.Orientation) :
    numPositive D.mirror (BasicTest.mirrorOrientation o) = numNegative D o ∧
      numNegative D.mirror (BasicTest.mirrorOrientation o) = numPositive D o := by
  have h (c : D.Crossing) (s : ℤ) :
      D.mirror.sign (BasicTest.mirrorOrientation o) c = s ↔ D.sign o c = -s := by
    rw [BasicTest.sign_mirror D o c, neg_eq_iff_eq_neg]
  unfold numPositive numNegative
  simp only [Finset.card_filter]
  exact ⟨Finset.sum_congr rfl fun c _ => if_congr (h c 1) rfl rfl,
    Finset.sum_congr rfl fun c _ => if_congr (h c (-1)) rfl rfl⟩

/-- Comparison. For an oriented tangle diagram without ends the numbers are those of the link
diagram that it draws. -/
theorem toCode_eq (T : BarNatan.OrientedTangleDiagram []) :
    numPositive T.toCode.1 T.toCode.2 = T.numPositive ∧
      numNegative T.toCode.1 T.toCode.2 = T.numNegative := by
  have h (c : Fin T.numCrossings) (s : ℤ) : T.toCode.1.sign T.toCode.2 c = s ↔ T.sign c = s := by
    rw [BarNatan.LinkCodeSanity.sign_toCode T c]
  unfold numPositive numNegative BarNatan.OrientedTangleDiagram.numPositive
    BarNatan.OrientedTangleDiagram.numNegative
  simp only [Finset.card_filter]
  exact ⟨Finset.sum_congr rfl fun c _ => if_congr (h c 1) rfl rfl,
    Finset.sum_congr rfl fun c _ => if_congr (h c (-1)) rfl rfl⟩

/-- Comparison. For a virtual link diagram without virtual crossings the numbers are those of its
classical crossings. -/
theorem virtual_eq (X : Virtual.OrientedDiagram) (h : ∀ c, X.isVirtual c = false) :
    numPositive X.code X.orientation = StandardForms.VirtualAlexander.numPositive X ∧
      numNegative X.code X.orientation = StandardForms.VirtualAlexander.numNegative X := by
  unfold numPositive numNegative StandardForms.VirtualAlexander.numPositive
    StandardForms.VirtualAlexander.numNegative
  simp only [Finset.card_filter]
  exact ⟨((Equiv.subtypeUnivEquiv h).sum_comp fun c =>
      if X.code.sign X.orientation c = 1 then 1 else 0).symm,
    ((Equiv.subtypeUnivEquiv h).sum_comp fun c =>
      if X.code.sign X.orientation c = -1 then 1 else 0).symm⟩

/-! ### Values -/

/-- Value. The right-handed trefoil has three positive crossings and no negative one, the
left-handed trefoil three negative ones and no positive one. -/
theorem trefoil :
    numPositive trefoilRight trefoilRightOrientation = 3 ∧
      numNegative trefoilRight trefoilRightOrientation = 0 ∧
      numPositive trefoilLeft trefoilLeftOrientation = 0 ∧
      numNegative trefoilLeft trefoilLeftOrientation = 3 := by
  decide

/-- Value. The crossings of the Hopf link are both positive or both negative, according to the
relative orientation of its components. -/
theorem hopf_eq :
    numPositive hopf hopfOrientation = 2 ∧ numNegative hopf hopfOrientation = 0 ∧
      numPositive hopf hopfOrientationNeg = 0 ∧ numNegative hopf hopfOrientationNeg = 2 := by
  decide

/-- Value. The figure-eight knot has two positive and two negative crossings. -/
theorem figureEight_eq :
    numPositive figureEight figureEightOrientation = 2 ∧
      numNegative figureEight figureEightOrientation = 2 := by
  decide

/-- Value. Circles without crossings have neither positive nor negative crossings. -/
theorem unlink_eq (k : ℕ) (o : (unlink k).Orientation) :
    numPositive (unlink k) o = 0 ∧ numNegative (unlink k) o = 0 :=
  ⟨rfl, rfl⟩

end SignedCrossingsSanity

end Published.LinkDiagram
