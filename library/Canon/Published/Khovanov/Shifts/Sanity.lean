/-
Tests for the shifts in the normalisation of Khovanov homology.
-/
import Canon.Published.Khovanov.Shifts
import Canon.Diagram.Basic.Sanity
import Canon.Diagram.Resolve
import Canon.Diagram.Witnesses.Standard
import Canon.Khovanov.GradedComplex
import Canon.Khovanov.QuantumGrading

/-!
# Tests for the shifts in the normalisation of Khovanov homology

The two integers move the homology of the Khovanov bracket to the Khovanov homology of the
oriented diagram, and the unnormalised complex over a graded ring to the normalised one.  They
put the smoothing that respects the orientation in the homological degree zero.  They are
computed for the trefoils, the Hopf link with both relative orientations, the figure-eight knot
and the curls; they do not change when all strands are reversed, and the mirror image exchanges
the numbers of positive and of negative crossings.
-/

namespace Published.Khovanov

namespace ShiftsSanity

open Diagram Diagram.Example

universe u w

/-! ### The normalisation -/

/-- Link. The Khovanov homology of an oriented diagram in the bidegree `(i, j)` is the homology
of the Khovanov bracket in the height and the degree that the two shifts take to `i` and `j`. -/
theorem homology_eq_bracketHomology (R : Type u) [CommRing R] (D : PD) (o : D.Orientation)
    (r m : ℤ) :
    KhovanovB.homology R D o (r + heightShift D o) (m + degreeShift D o) =
      KhovanovB.bracketHomology R D r m := by
  unfold KhovanovB.homology heightShift degreeShift LinkDiagram.numNegative LinkDiagram.numPositive
  congr 1 <;> ring

/-- Link. Over a graded ring the normalised Khovanov complex is the unnormalised complex moved by
the two shifts; the complex `gradedComplex.shifted 𝒜 D a b` is moved `a` places to the left and
lowered by `b` degrees. -/
theorem gradedComplex_eq_shifted {R : Type u} [CommRing R] {σ : Type w} [SetLike σ R]
    [AddSubgroupClass σ R] (𝒜 : ℤ → σ) [GradedRing 𝒜] (D : PD) (o : D.Orientation) :
    KhovanovB.gradedComplex 𝒜 D o =
      KhovanovB.gradedComplex.shifted 𝒜 D (-heightShift D o) (-degreeShift D o) := by
  unfold KhovanovB.gradedComplex heightShift degreeShift LinkDiagram.numNegative
    LinkDiagram.numPositive
  congr 1 <;> ring

/-- Link. The homological degree and the quantum degree of a generator of the Khovanov complex are
its height and its degree in the Khovanov bracket, moved by the two shifts. -/
theorem degrees_eq {D : PD} {o : D.Orientation} (x : KhovanovB.EnhancedState D) :
    x.homologicalDegree o = x.height + heightShift D o ∧
      x.quantumDegree o = x.qDegree + degreeShift D o := by
  unfold KhovanovB.EnhancedState.quantumDegree KhovanovB.EnhancedState.qDegree
    KhovanovB.EnhancedState.pDegree KhovanovB.EnhancedState.homologicalDegree
    KhovanovB.EnhancedState.height degreeShift heightShift LinkDiagram.numNegative
    LinkDiagram.numPositive
  constructor <;> ring

/-- Property. The smoothing that respects the orientation takes the 1-smoothing at the negative
crossings only, so the height shift puts its generators in the homological degree zero. -/
theorem height_add_heightShift (D : PD) (o : D.Orientation) (x : KhovanovB.EnhancedState D)
    (hx : x.state = D.orientedState o) : x.height + heightShift D o = 0 := by
  have h : (Finset.univ.filter fun c => x.state c = true) =
      Finset.univ.filter fun c : D.Crossing => D.sign o c = -1 := by
    refine Finset.filter_congr fun c _ => ?_
    rw [hx, D.orientedState_apply o c]
    unfold PD.sign
    cases o.out (c, 0) == o.out (c, 1) <;> cases D.oddOver c <;> decide
  unfold KhovanovB.EnhancedState.height heightShift LinkDiagram.numNegative
  rw [h]
  ring

/-! ### Properties -/

/-- Property. The degree shift exceeds the height shift by the writhe. -/
theorem degreeShift_eq_writhe_add (D : PD) (o : D.Orientation) :
    degreeShift D o = D.writhe o + heightShift D o := by
  rw [BasicTest.writhe_eq_sub]
  unfold degreeShift heightShift LinkDiagram.numNegative LinkDiagram.numPositive
  ring

/-- Property. The height shift is at most zero, with equality exactly when no crossing is
negative. -/
theorem heightShift_nonpos (D : PD) (o : D.Orientation) :
    heightShift D o ≤ 0 ∧ (heightShift D o = 0 ↔ ∀ c, D.sign o c ≠ -1) := by
  unfold heightShift LinkDiagram.numNegative
  refine ⟨by omega, ?_⟩
  rw [neg_eq_zero, Nat.cast_eq_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  simp

/-- Property. The shifts do not change when all strands are reversed. -/
theorem shifts_reverse (D : PD) (o : D.Orientation) :
    heightShift D (BasicTest.reverse o) = heightShift D o ∧
      degreeShift D (BasicTest.reverse o) = degreeShift D o := by
  unfold heightShift degreeShift LinkDiagram.numNegative LinkDiagram.numPositive
  simp only [BasicTest.sign_reverse, and_self]

/-- Property. The mirror image exchanges the numbers of positive and of negative crossings: its
shifts are `-n₊` and `n₋ - 2n₊`. -/
theorem shifts_mirror (D : PD) (o : D.Orientation) :
    heightShift D.mirror (BasicTest.mirrorOrientation o) = heightShift D o - D.writhe o ∧
      degreeShift D.mirror (BasicTest.mirrorOrientation o) =
        degreeShift D o - 3 * D.writhe o := by
  have h : heightShift D.mirror (BasicTest.mirrorOrientation o) =
      heightShift D o - D.writhe o := by
    have h1 : heightShift D.mirror (BasicTest.mirrorOrientation o) =
        -((Finset.univ.filter fun c : D.Crossing => D.sign o c = 1).card : ℤ) := by
      have h2 : ∀ c : D.Crossing,
          D.mirror.sign (BasicTest.mirrorOrientation o) c = -1 ↔ D.sign o c = 1 := fun c => by
        rw [BasicTest.sign_mirror D o c, neg_inj]
      unfold heightShift LinkDiagram.numNegative
      rw [Finset.card_filter, Finset.card_filter]
      exact congrArg (fun k : ℕ => -(k : ℤ))
        (Finset.sum_congr rfl fun c _ => if_congr (h2 c) rfl rfl)
    rw [h1, BasicTest.writhe_eq_sub]
    unfold heightShift LinkDiagram.numNegative
    ring
  refine ⟨h, ?_⟩
  rw [degreeShift_eq_writhe_add, degreeShift_eq_writhe_add, h, BasicTest.writhe_mirror]
  ring

/-! ### Values -/

/-- Value. The left-handed trefoil, with three negative crossings, has the shifts `-3` and `-6`,
and the right-handed trefoil, with three positive crossings, has the shifts `0` and `3`. -/
theorem shifts_trefoil :
    heightShift trefoilLeft trefoilLeftOrientation = -3 ∧
      degreeShift trefoilLeft trefoilLeftOrientation = -6 ∧
      heightShift trefoilRight trefoilRightOrientation = 0 ∧
      degreeShift trefoilRight trefoilRightOrientation = 3 := by
  decide

/-- Value. The shifts of the Hopf link depend on the relative orientation of its components:
they are `0` and `2` when both crossings are positive, and `-2` and `-4` when one component is
reversed. -/
theorem shifts_hopf :
    heightShift hopf hopfOrientation = 0 ∧ degreeShift hopf hopfOrientation = 2 ∧
      heightShift hopf hopfOrientationNeg = -2 ∧ degreeShift hopf hopfOrientationNeg = -4 := by
  decide

/-- Value. The figure-eight knot, with two positive and two negative crossings, has the shifts
`-2` and `-2`. -/
theorem shifts_figureEight :
    heightShift figureEight figureEightOrientation = -2 ∧
      degreeShift figureEight figureEightOrientation = -2 := by
  decide

/-- Value. The shifts belong to the diagram and not to the link: for the diagrams of the unknot
with one positive and with one negative crossing they are `0`, `1` and `-1`, `-2`. -/
theorem shifts_kink :
    heightShift kink kinkOrientation = 0 ∧ degreeShift kink kinkOrientation = 1 ∧
      heightShift kinkNeg kinkNegOrientation = -1 ∧
      degreeShift kinkNeg kinkNegOrientation = -2 := by
  decide

end ShiftsSanity

end Published.Khovanov
