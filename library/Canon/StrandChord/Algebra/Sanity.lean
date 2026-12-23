import Mathlib.Data.Rat.Encodable
import Canon.Jacobi.Operations
import Canon.Lemmas.SharedLemmasB.LinearChords.FourTerm
import Canon.Lemmas.Checks.Associators
import Canon.Lemmas.Jacobi.StrandResolution.Bijective
import Canon.Lemmas.FurtherNotions.ChordJacobiAgreement
import Canon.Lemmas.RingTheory.GradedCompletion
import Canon.Lemmas.RingTheory.GradedCompletionLogExp
import Canon.Lemmas.StrandChord.Antipode
import Canon.Lemmas.StrandChord.BraidWeight
import Canon.Lemmas.StrandChord.Chords
import Canon.Lemmas.StrandChord.CircleClosure
import Canon.Lemmas.StrandChord.ClosureBijective
import Canon.Lemmas.StrandChord.DegreeOne
import Canon.Lemmas.StrandChord.DegreeTwo
import Canon.Lemmas.StrandChord.OneStrand
import Canon.Lemmas.StrandChord.StrandDeletion
import Canon.StrandChord.Algebra
import Canon.StrandChord.Completion
import Canon.StrandChord.SlotOperations
import Canon.StrandChord.StrandDoubling
import Canon.StrandChord.StrandPermutation

/-!
# Tests for the algebra of chord diagrams on strands

The four diagrams of a four-term relation among horizontal chords on three strands and of one on a
single strand; these relations and what they say in the algebra; a single diagram is never one side
of a four-term relation, and the relations are homogeneous; two relations on two strands, which move
an isolated chord past the fixed chord; the two relations among the diagrams with three chords on
one strand; a weight on three strands respects the relations, and the four diagrams of a relation
paired otherwise are not related; the classes of diagrams are not zero, multiply by stacking, the
first factor on top, and span the algebra; the relations hold whether the three end points lie on
one, two or three strands; the universal property; the algebra is the direct sum of its parts by
degree, the part of degree `0` being the scalars, and over a field the part of degree `1` has
dimension three on two strands and six on three, and the part of degree `2` on one strand has
dimension two, the diagram of two crossing chords not being a product of chords. Degree by degree
the chord diagrams modulo the four-term relations are the Jacobi diagrams, which may have trivalent
vertices off the strands, modulo the STU relations alone; the diagram with one such vertex on three
strands is a commutator of chords. On one strand the algebra is commutative, and closing the strand
to a circle is a bijective homomorphism onto the algebra of chord diagrams on a circle. The
operations of the sources are defined on the algebra: the coproduct that splits the chords of a
diagram in two parts, with which it is a Hopf algebra; the deletion of a strand and the doubling of
a strand, with their values on a chord; the action of the permutations of three strands. In the
completed algebra formal sums with infinitely many terms exist, among them the exponential of half a
chord, and are determined by their terms; on no strands it consists of the scalars, and over a field
it is a local ring.
-/

namespace StrandChord

namespace Diagram

section Quadruple

/-- The four-term quadruple of horizontal chords on three strands: the fixed chord joins the last
two strands, the moving chord starts on the first strand and ends below or above either end point
of the fixed chord. -/
theorem fourTerm_chord_horizontal :
    fourTerm (chord (1 : Fin 3) 2) (1, 0) (2, 0) (0, 0) =
      ![chord 1 2 * chord 0 1, chord 0 1 * chord 1 2, chord 1 2 * chord 0 2,
        chord 0 2 * chord 1 2] := by
  decide

/-- A four-term quadruple on one strand: the fixed chord has adjacent end points, the moving
chord starts below them. The first diagram has its chords one above the other, the second and
the third have crossing chords, the last has one chord inside the other. -/
theorem chords_fourTerm_chord_self :
    (fourTerm (chord (0 : Fin 1) 0) (0, 0) (0, 1) (0, 0) 0).chords =
        {s((0, 0), (0, 1)), s((0, 2), (0, 3))} ∧
      (fourTerm (chord (0 : Fin 1) 0) (0, 0) (0, 1) (0, 0) 1).chords =
        {s((0, 0), (0, 2)), s((0, 1), (0, 3))} ∧
      (fourTerm (chord (0 : Fin 1) 0) (0, 0) (0, 1) (0, 0) 2).chords =
        {s((0, 0), (0, 2)), s((0, 1), (0, 3))} ∧
      (fourTerm (chord (0 : Fin 1) 0) (0, 0) (0, 1) (0, 0) 3).chords =
        {s((0, 0), (0, 3)), s((0, 1), (0, 2))} := by
  decide

/-- The same quadruple with the two end points of the fixed chord named in the other order: the
two pairs of diagrams are exchanged. -/
theorem chords_fourTerm_chord_self_swap :
    (fourTerm (chord (0 : Fin 1) 0) (0, 1) (0, 0) (0, 0) 0).chords =
        {s((0, 0), (0, 2)), s((0, 1), (0, 3))} ∧
      (fourTerm (chord (0 : Fin 1) 0) (0, 1) (0, 0) (0, 0) 1).chords =
        {s((0, 0), (0, 3)), s((0, 1), (0, 2))} ∧
      (fourTerm (chord (0 : Fin 1) 0) (0, 1) (0, 0) (0, 0) 2).chords =
        {s((0, 0), (0, 1)), s((0, 2), (0, 3))} ∧
      (fourTerm (chord (0 : Fin 1) 0) (0, 1) (0, 0) (0, 0) 3).chords =
        {s((0, 0), (0, 2)), s((0, 1), (0, 3))} := by
  decide

/-- The moving chord may start above the fixed chord: the four diagrams are then the previous
ones in reverse order. -/
theorem fourTerm_chord_self_top :
    (fun k => fourTerm (chord (0 : Fin 1) 0) (0, 0) (0, 1) (0, 2) k) =
      fun k => fourTerm (chord (0 : Fin 1) 0) (0, 0) (0, 1) (0, 0) (3 - k) := by
  decide

/-- Each diagram of a four-term quadruple has one chord more than the given diagram. -/
theorem degree_fourTerm_chord :
    ∀ k, (fourTerm (chord (1 : Fin 3) 2) (1, 0) (2, 0) (0, 0) k).degree = 2 := by
  decide

end Quadruple

end Diagram

open Diagram

section Relation

/-- The four-term relation among the diagrams of two horizontal chords on three strands: the
fixed chord joins the last two strands, and the moving chord starts on the first strand and
ends below (left side) or above (right side) an end point of the fixed chord. -/
theorem fourTermRel_chord :
    FourTermRel ℚ (Fin 3)
      (MonoidAlgebra.of ℚ (Diagram (Fin 3)) (chord 1 2 * chord 0 1) +
        MonoidAlgebra.of ℚ (Diagram (Fin 3)) (chord 1 2 * chord 0 2))
      (MonoidAlgebra.of ℚ (Diagram (Fin 3)) (chord 0 1 * chord 1 2) +
        MonoidAlgebra.of ℚ (Diagram (Fin 3)) (chord 0 2 * chord 1 2)) := by
  refine ⟨chord 1 2, (1, 0), (2, 0), (0, 0), by decide, ?_, ?_⟩
  · rw [show fourTerm (chord (1 : Fin 3) 2) (1, 0) (2, 0) (0, 0) 0 = chord 1 2 * chord 0 1 by
        decide,
      show fourTerm (chord (1 : Fin 3) 2) (1, 0) (2, 0) (0, 0) 2 = chord 1 2 * chord 0 2 by
        decide]
  · rw [show fourTerm (chord (1 : Fin 3) 2) (1, 0) (2, 0) (0, 0) 1 = chord 0 1 * chord 1 2 by
        decide,
      show fourTerm (chord (1 : Fin 3) 2) (1, 0) (2, 0) (0, 0) 3 = chord 0 2 * chord 1 2 by
        decide]

/-- A four-term relation on one strand: with the fixed chord on two adjacent end points and the
moving chord starting below them, the two middle diagrams agree, and the relation pairs the
diagram of two chords one above the other with a diagram of two crossing chords on the left,
and a diagram of two crossing chords with the diagram of one chord inside the other on the
right. -/
theorem fourTermRel_chord_self :
    FourTermRel ℚ (Fin 1)
      (MonoidAlgebra.of ℚ (Diagram (Fin 1)) (chord 0 0 * chord 0 0) +
        MonoidAlgebra.of ℚ (Diagram (Fin 1)) (ofRaw {s((0, 0), (0, 2)), s((0, 1), (0, 3))}))
      (MonoidAlgebra.of ℚ (Diagram (Fin 1)) (ofRaw {s((0, 0), (0, 2)), s((0, 1), (0, 3))}) +
        MonoidAlgebra.of ℚ (Diagram (Fin 1)) (ofRaw {s((0, 0), (0, 3)), s((0, 1), (0, 2))})) := by
  refine ⟨chord 0 0, (0, 0), (0, 1), (0, 0), by decide, ?_, ?_⟩
  · rw [show fourTerm (chord (0 : Fin 1) 0) (0, 0) (0, 1) (0, 0) 0 = chord 0 0 * chord 0 0 by
        decide,
      show fourTerm (chord (0 : Fin 1) 0) (0, 0) (0, 1) (0, 0) 2 =
        ofRaw {s((0, 0), (0, 2)), s((0, 1), (0, 3))} by decide]
  · rw [show fourTerm (chord (0 : Fin 1) 0) (0, 0) (0, 1) (0, 0) 1 =
        ofRaw {s((0, 0), (0, 2)), s((0, 1), (0, 3))} by decide,
      show fourTerm (chord (0 : Fin 1) 0) (0, 0) (0, 1) (0, 0) 3 =
        ofRaw {s((0, 0), (0, 3)), s((0, 1), (0, 2))} by decide]

/-- A single diagram is never the left side of a four-term relation: each side of a relation is
a sum of two diagrams. -/
theorem not_fourTermRel_of (R : Type*) [CommRing R] [Nontrivial R] {ι : Type*} [DecidableEq ι]
    (D : Diagram ι) (y : MonoidAlgebra R (Diagram ι)) :
    ¬ FourTermRel R ι (MonoidAlgebra.of R (Diagram ι) D) y := by
  rintro ⟨E, p, q, r, -, hx, -⟩
  have h := congrArg (MonoidAlgebra.lift R R (Diagram ι) 1) hx
  rw [map_add, MonoidAlgebra.lift_of, MonoidAlgebra.lift_of, MonoidAlgebra.lift_of] at h
  exact one_ne_zero (α := R) (by simp at h)

/-- The four-term relations are homogeneous: all the diagrams on the two sides of a relation
have the same number of chords, at least two. -/
theorem exists_degree_of_fourTermRel {ι : Type*} [DecidableEq ι]
    {x y : MonoidAlgebra ℚ (Diagram ι)} (h : FourTermRel ℚ ι x y) :
    ∃ m : ℕ, 2 ≤ m ∧ (∀ E : Diagram ι, x.coeff E ≠ 0 → E.degree = m) ∧
      ∀ E : Diagram ι, y.coeff E ≠ 0 → E.degree = m := by
  obtain ⟨D, p, q, r, hpq, rfl, rfl⟩ := h
  have hD : 1 ≤ D.degree := Finset.card_pos.mpr ⟨_, hpq⟩
  have key : ∀ (i j : Fin 4) (E : Diagram ι),
      (MonoidAlgebra.of ℚ (Diagram ι) (D.fourTerm p q r i) +
        MonoidAlgebra.of ℚ (Diagram ι) (D.fourTerm p q r j)).coeff E ≠ 0 →
      E.degree = D.degree + 1 := by
    intro i j E hE
    simp only [MonoidAlgebra.coeff_add, MonoidAlgebra.of_apply, MonoidAlgebra.coeff_single,
      Finsupp.add_apply, Finsupp.single_apply] at hE
    by_cases hi : D.fourTerm p q r i = E
    · rw [← hi, degree_fourTerm]
    · by_cases hj : D.fourTerm p q r j = E
      · rw [← hj, degree_fourTerm]
      · rw [if_neg hi, if_neg hj, add_zero] at hE
        exact absurd rfl hE
  exact ⟨D.degree + 1, by omega, key 0 2, key 1 3⟩

/-- A combination of diagrams is not related to itself by the four-term relation on three
strands written above: the two sides of that relation are different combinations. -/
theorem fourTermRel_chord_sides_ne :
    MonoidAlgebra.of ℚ (Diagram (Fin 3)) (chord 1 2 * chord 0 1) +
        MonoidAlgebra.of ℚ (Diagram (Fin 3)) (chord 1 2 * chord 0 2) ≠
      MonoidAlgebra.of ℚ (Diagram (Fin 3)) (chord 0 1 * chord 1 2) +
        MonoidAlgebra.of ℚ (Diagram (Fin 3)) (chord 0 2 * chord 1 2) := by
  intro h
  have h1 := congrArg (fun x => x.coeff (chord (1 : Fin 3) 2 * chord 0 1)) h
  simp only [MonoidAlgebra.coeff_add, MonoidAlgebra.of_apply, MonoidAlgebra.coeff_single,
    Finsupp.add_apply, Finsupp.single_apply] at h1
  rw [if_pos trivial, if_neg (by decide), if_neg (by decide), if_neg (by decide)] at h1
  norm_num at h1

/-- A four-term relation on two strands, the fixed chord joining them and the moving chord
starting at the bottom of the first strand: the diagram with an isolated chord on the first
strand below the fixed chord, plus the diagram of two parallel chords, is related to the diagram
in which a chord of the first strand encloses an end point of the fixed chord, plus the diagram
of two crossing chords. -/
theorem fourTermRel_chord_two_strands :
    FourTermRel ℚ (Fin 2)
      (MonoidAlgebra.of ℚ (Diagram (Fin 2)) (chord 0 1 * chord 0 0) +
        MonoidAlgebra.of ℚ (Diagram (Fin 2)) (chord 0 1 * chord 0 1))
      (MonoidAlgebra.of ℚ (Diagram (Fin 2)) (ofRaw {s((0, 0), (0, 2)), s((0, 1), (1, 0))}) +
        MonoidAlgebra.of ℚ (Diagram (Fin 2)) (ofRaw {s((0, 0), (1, 1)), s((0, 1), (1, 0))})) := by
  refine ⟨chord 0 1, (0, 0), (1, 0), (0, 0), by decide, ?_, ?_⟩
  · rw [show fourTerm (chord (0 : Fin 2) 1) (0, 0) (1, 0) (0, 0) 0 = chord 0 1 * chord 0 0 by
        decide,
      show fourTerm (chord (0 : Fin 2) 1) (0, 0) (1, 0) (0, 0) 2 = chord 0 1 * chord 0 1 by
        decide]
  · rw [show fourTerm (chord (0 : Fin 2) 1) (0, 0) (1, 0) (0, 0) 1 =
        ofRaw {s((0, 0), (0, 2)), s((0, 1), (1, 0))} by decide,
      show fourTerm (chord (0 : Fin 2) 1) (0, 0) (1, 0) (0, 0) 3 =
        ofRaw {s((0, 0), (1, 1)), s((0, 1), (1, 0))} by decide]

/-- The same with the moving chord starting at the top of the first strand: the two diagrams on
the right of the previous relation are now on the left, and on the right the isolated chord lies
above the fixed chord.  With the previous relation, the isolated chord may pass the fixed chord
in the algebra. -/
theorem fourTermRel_chord_two_strands_top :
    FourTermRel ℚ (Fin 2)
      (MonoidAlgebra.of ℚ (Diagram (Fin 2)) (ofRaw {s((0, 0), (0, 2)), s((0, 1), (1, 0))}) +
        MonoidAlgebra.of ℚ (Diagram (Fin 2)) (ofRaw {s((0, 0), (1, 1)), s((0, 1), (1, 0))}))
      (MonoidAlgebra.of ℚ (Diagram (Fin 2)) (chord 0 0 * chord 0 1) +
        MonoidAlgebra.of ℚ (Diagram (Fin 2)) (chord 0 1 * chord 0 1)) := by
  refine ⟨chord 0 1, (0, 0), (1, 0), (0, 1), by decide, ?_, ?_⟩
  · rw [show fourTerm (chord (0 : Fin 2) 1) (0, 0) (1, 0) (0, 1) 0 =
        ofRaw {s((0, 0), (0, 2)), s((0, 1), (1, 0))} by decide,
      show fourTerm (chord (0 : Fin 2) 1) (0, 0) (1, 0) (0, 1) 2 =
        ofRaw {s((0, 0), (1, 1)), s((0, 1), (1, 0))} by decide]
  · rw [show fourTerm (chord (0 : Fin 2) 1) (0, 0) (1, 0) (0, 1) 1 = chord 0 0 * chord 0 1 by
        decide,
      show fourTerm (chord (0 : Fin 2) 1) (0, 0) (1, 0) (0, 1) 3 = chord 0 1 * chord 0 1 by
        decide]

/-- A four-term relation on two strands whose fixed chord has both ends on the first strand, the
moving chord starting at the bottom of the second strand: on its two sides the chord that joins the
strands lies below and above the fixed chord, and the diagram in which it ends inside the fixed
chord is on both. -/
theorem fourTermRel_chord_self_two_strands :
    FourTermRel ℚ (Fin 2)
      (MonoidAlgebra.of ℚ (Diagram (Fin 2)) (chord 0 0 * chord 0 1) +
        MonoidAlgebra.of ℚ (Diagram (Fin 2)) (ofRaw {s((0, 0), (0, 2)), s((0, 1), (1, 0))}))
      (MonoidAlgebra.of ℚ (Diagram (Fin 2)) (ofRaw {s((0, 0), (0, 2)), s((0, 1), (1, 0))}) +
        MonoidAlgebra.of ℚ (Diagram (Fin 2)) (chord 0 1 * chord 0 0)) := by
  refine ⟨chord 0 0, (0, 0), (0, 1), (1, 0), by decide, ?_, ?_⟩
  · rw [show fourTerm (chord (0 : Fin 2) 0) (0, 0) (0, 1) (1, 0) 0 = chord 0 0 * chord 0 1 by
        decide,
      show fourTerm (chord (0 : Fin 2) 0) (0, 0) (0, 1) (1, 0) 2 =
        ofRaw {s((0, 0), (0, 2)), s((0, 1), (1, 0))} by decide]
  · rw [show fourTerm (chord (0 : Fin 2) 0) (0, 0) (0, 1) (1, 0) 1 =
        ofRaw {s((0, 0), (0, 2)), s((0, 1), (1, 0))} by decide,
      show fourTerm (chord (0 : Fin 2) 0) (0, 0) (0, 1) (1, 0) 3 = chord 0 1 * chord 0 0 by
        decide]

/-- The diagram of the three chords `ab`, `cd` and `ef` on one strand, whose end points are numbered
from below. -/
def threeOnStrand (a b c d e f : ℕ) : Diagram (Fin 1) :=
  ofRaw {s((0, a), (0, b)), s((0, c), (0, d)), s((0, e), (0, f))}

/-- The worked case of order three: a linear form on the combinations of diagrams on one strand that
takes the same value on the two sides of every four-term relation. It takes the same value on the
diagram of three chords one above the other and on that of one chord below two nested chords, and
its values on three diagrams `D₁`, `D₂`, `D₃` with one, two and three pairs of crossing chords
satisfy `f D₁ - 2 f D₂ + f D₃ = 0`. -/
theorem weight_of_three_chords (f : MonoidAlgebra ℚ (Diagram (Fin 1)) →ₗ[ℚ] ℚ)
    (hf : ∀ x y, FourTermRel ℚ (Fin 1) x y → f x = f y) :
    f (MonoidAlgebra.of ℚ _ (threeOnStrand 0 1 2 3 4 5)) =
        f (MonoidAlgebra.of ℚ _ (threeOnStrand 0 1 2 5 3 4)) ∧
      f (MonoidAlgebra.of ℚ _ (threeOnStrand 0 1 2 4 3 5)) -
          2 * f (MonoidAlgebra.of ℚ _ (threeOnStrand 0 2 1 4 3 5)) +
          f (MonoidAlgebra.of ℚ _ (threeOnStrand 0 3 1 4 2 5)) = 0 := by
  have rel : ∀ (D : Diagram (Fin 1)) (p q r : Fin 1 × ℕ) (E : Fin 4 → Diagram (Fin 1)),
      s(p, q) ∈ D.chords → D.fourTerm p q r = E →
      f (MonoidAlgebra.of ℚ _ (E 0)) + f (MonoidAlgebra.of ℚ _ (E 2)) =
        f (MonoidAlgebra.of ℚ _ (E 1)) + f (MonoidAlgebra.of ℚ _ (E 3)) := by
    rintro D p q r _ h rfl
    exact (map_add f _ _).symm.trans ((hf _ _ ⟨D, p, q, r, h, rfl, rfl⟩).trans (map_add f _ _))
  have h1 := rel (chord 0 0 * chord 0 0) (0, 2) (0, 3) (0, 2)
    ![threeOnStrand 0 1 2 3 4 5, threeOnStrand 0 1 2 4 3 5, threeOnStrand 0 1 2 4 3 5,
      threeOnStrand 0 1 2 5 3 4] (by decide) (by decide)
  have h2 := rel (ofRaw {s((0, 0), (0, 2)), s((0, 1), (0, 3))}) (0, 0) (0, 2) (0, 0)
    ![threeOnStrand 0 1 2 4 3 5, threeOnStrand 0 2 1 4 3 5, threeOnStrand 0 3 1 4 2 5,
      threeOnStrand 0 4 1 3 2 5] (by decide) (by decide)
  have h3 := rel (ofRaw {s((0, 0), (0, 2)), s((0, 1), (0, 3))}) (0, 0) (0, 2) (0, 3)
    ![threeOnStrand 0 4 1 3 2 5, threeOnStrand 0 3 1 4 2 5, threeOnStrand 0 3 1 5 2 4,
      threeOnStrand 0 2 1 5 3 4] (by decide) (by decide)
  have h4 := rel (ofRaw {s((0, 0), (0, 2)), s((0, 1), (0, 3))}) (0, 1) (0, 3) (0, 3)
    ![threeOnStrand 0 3 1 4 2 5, threeOnStrand 0 3 1 5 2 4, threeOnStrand 0 2 1 5 3 4,
      threeOnStrand 0 2 1 4 3 5] (by decide) (by decide)
  simp only [Matrix.cons_val] at h1 h2 h3 h4
  constructor <;> linarith

/-- The weight on diagrams on three strands which is `1`, `-1`, `1` on three diagrams of two
chords and `0` on all other diagrams takes the same value on the two sides of every four-term
relation: it is a weight system. -/
theorem braidSum_eq_of_fourTermRel {x y : MonoidAlgebra ℚ (Diagram (Fin 3))}
    (h : FourTermRel ℚ (Fin 3) x y) :
    ChordAlgebra.braidSum ℚ x = ChordAlgebra.braidSum ℚ y := by
  simpa using ChordAlgebra.braidSum_mul_mul ℚ 1 1 x y h

/-- The four diagrams of the relation among horizontal chords on three strands, paired by the
end point of the fixed chord next to which the moving chord ends, and not by the side of that
end point on which it ends, are not the two sides of a four-term relation. -/
theorem not_fourTermRel_chord_by_end :
    ¬ FourTermRel ℚ (Fin 3)
      (MonoidAlgebra.of ℚ (Diagram (Fin 3)) (chord 1 2 * chord 0 1) +
        MonoidAlgebra.of ℚ (Diagram (Fin 3)) (chord 0 1 * chord 1 2))
      (MonoidAlgebra.of ℚ (Diagram (Fin 3)) (chord 1 2 * chord 0 2) +
        MonoidAlgebra.of ℚ (Diagram (Fin 3)) (chord 0 2 * chord 1 2)) := by
  intro h
  have h1 := braidSum_eq_of_fourTermRel h
  rw [map_add, map_add, ChordAlgebra.braidSum_of, ChordAlgebra.braidSum_of,
    ChordAlgebra.braidSum_of, ChordAlgebra.braidSum_of,
    show braidWeight (chord (1 : Fin 3) 2 * chord 0 1) = 0 by decide,
    show braidWeight (chord (0 : Fin 3) 1 * chord 1 2) = 1 by decide,
    show braidWeight (chord (1 : Fin 3) 2 * chord 0 2) = 0 by decide,
    show braidWeight (chord (0 : Fin 3) 2 * chord 1 2) = -1 by decide] at h1
  norm_num at h1

/-- Nor are they when the moving chord below one end point of the fixed chord is paired with the
moving chord above the other end point. -/
theorem not_fourTermRel_chord_crosswise :
    ¬ FourTermRel ℚ (Fin 3)
      (MonoidAlgebra.of ℚ (Diagram (Fin 3)) (chord 1 2 * chord 0 1) +
        MonoidAlgebra.of ℚ (Diagram (Fin 3)) (chord 0 2 * chord 1 2))
      (MonoidAlgebra.of ℚ (Diagram (Fin 3)) (chord 0 1 * chord 1 2) +
        MonoidAlgebra.of ℚ (Diagram (Fin 3)) (chord 1 2 * chord 0 2)) := by
  intro h
  have h1 := braidSum_eq_of_fourTermRel h
  rw [map_add, map_add, ChordAlgebra.braidSum_of, ChordAlgebra.braidSum_of,
    ChordAlgebra.braidSum_of, ChordAlgebra.braidSum_of,
    show braidWeight (chord (1 : Fin 3) 2 * chord 0 1) = 0 by decide,
    show braidWeight (chord (0 : Fin 3) 2 * chord 1 2) = -1 by decide,
    show braidWeight (chord (0 : Fin 3) 1 * chord 1 2) = 1 by decide,
    show braidWeight (chord (1 : Fin 3) 2 * chord 0 2) = 0 by decide] at h1
  norm_num at h1

end Relation

namespace ChordAlgebra

section Classes

variable (R : Type*) [CommRing R] (ι : Type*) [DecidableEq ι]

/-- The class of the diagram without chords is the unit, and the class of a stack of diagrams is
the product of their classes, the upper diagram first. -/
theorem of_one_and_of_stack (D E : Diagram ι) :
    of R ι 1 = 1 ∧ of R ι (stack D E) = of R ι D * of R ι E :=
  ⟨map_one _, map_mul _ D E⟩

/-- In the algebra of chord diagrams every four-term relation holds: for a chord `{p, q}` of a
diagram and a place `r`, the classes of the diagrams with the moving end just below `p` and just
below `q` add up to the same as those with the moving end just above `p` and just above `q`. -/
theorem of_fourTerm_add {D : Diagram ι} {p q : ι × ℕ} (hpq : s(p, q) ∈ D.chords) (r : ι × ℕ) :
    of R ι (D.fourTerm p q r 0) + of R ι (D.fourTerm p q r 2) =
      of R ι (D.fourTerm p q r 1) + of R ι (D.fourTerm p q r 3) :=
  of_fourTerm R hpq r

/-- The four-term relation in commutator form, on three strands: the chord joining the last two
strands commutes with the sum of the two chords that start on the first strand. -/
theorem chord_mul_add_comm :
    of R (Fin 3) (chord 1 2) * (of R (Fin 3) (chord 0 1) + of R (Fin 3) (chord 0 2)) =
      (of R (Fin 3) (chord 0 1) + of R (Fin 3) (chord 0 2)) * of R (Fin 3) (chord 1 2) := by
  have h := of_fourTerm R (D := chord (1 : Fin 3) 2) (p := (1, 0)) (q := (2, 0)) (by decide)
    (0, 0)
  rw [show fourTerm (chord (1 : Fin 3) 2) (1, 0) (2, 0) (0, 0) 0 = chord 1 2 * chord 0 1 by
      decide,
    show fourTerm (chord (1 : Fin 3) 2) (1, 0) (2, 0) (0, 0) 2 = chord 1 2 * chord 0 2 by
      decide,
    show fourTerm (chord (1 : Fin 3) 2) (1, 0) (2, 0) (0, 0) 1 = chord 0 1 * chord 1 2 by
      decide,
    show fourTerm (chord (1 : Fin 3) 2) (1, 0) (2, 0) (0, 0) 3 = chord 0 2 * chord 1 2 by
      decide] at h
  rw [mul_add, add_mul, ← map_mul, ← map_mul, ← map_mul, ← map_mul]
  exact h

/-- Chords on disjoint pairs of strands commute in the algebra. -/
theorem chord_mul_chord_comm :
    of R (Fin 4) (chord 0 1) * of R (Fin 4) (chord 2 3) =
      of R (Fin 4) (chord 2 3) * of R (Fin 4) (chord 0 1) := by
  rw [← map_mul, ← map_mul, show chord (0 : Fin 4) 1 * chord 2 3 = chord 2 3 * chord 0 1 by decide]

/-- On one strand, the four-term relation lets a chord on two adjacent end points pass through
the end of another chord: the diagram with a chord above the other equals the one with the first
chord inside the other. -/
theorem of_chord_self_mul :
    of R (Fin 1) (chord 0 0 * chord 0 0) =
      of R (Fin 1) (ofRaw {s((0, 0), (0, 3)), s((0, 1), (0, 2))}) := by
  have h := of_fourTerm R (D := chord (0 : Fin 1) 0) (p := (0, 0)) (q := (0, 1)) (by decide)
    (0, 0)
  rw [show fourTerm (chord (0 : Fin 1) 0) (0, 0) (0, 1) (0, 0) 0 = chord 0 0 * chord 0 0 by
      decide,
    show fourTerm (chord (0 : Fin 1) 0) (0, 0) (0, 1) (0, 0) 2 =
      fourTerm (chord (0 : Fin 1) 0) (0, 0) (0, 1) (0, 0) 1 by decide,
    show fourTerm (chord (0 : Fin 1) 0) (0, 0) (0, 1) (0, 0) 3 =
      ofRaw {s((0, 0), (0, 3)), s((0, 1), (0, 2))} by decide, add_comm] at h
  exact add_left_cancel h

/-- The product in the algebra stacks its first factor on its second: the product of the chord
joining the first two strands with the chord joining the first and the last strand is the class of
the diagram in which the chord to the last strand ends lower on the first strand. -/
theorem of_chord_mul_of_chord :
    of R (Fin 3) (chord 0 1) * of R (Fin 3) (chord 0 2) =
      of R (Fin 3) (ofRaw {s((0, 0), (2, 0)), s((0, 1), (1, 0))}) := by
  rw [← map_mul]
  exact congrArg _ (by decide)

/-- On two strands a chord with both end points next to each other on the first strand commutes
with the chord joining the two strands: two four-term relations whose three end points do not lie
on three different strands move it past an end point of the other chord. -/
theorem chord_self_mul_chord_comm :
    of R (Fin 2) (chord 0 0) * of R (Fin 2) (chord 0 1) =
      of R (Fin 2) (chord 0 1) * of R (Fin 2) (chord 0 0) := by
  have h1 := of_fourTerm R (D := chord (0 : Fin 2) 1) (p := (0, 0)) (q := (1, 0)) (by decide)
    (0, 0)
  have h2 := of_fourTerm R (D := chord (0 : Fin 2) 1) (p := (0, 0)) (q := (1, 0)) (by decide)
    (0, 1)
  rw [show fourTerm (chord (0 : Fin 2) 1) (0, 0) (1, 0) (0, 1) 0 =
      fourTerm (chord (0 : Fin 2) 1) (0, 0) (1, 0) (0, 0) 1 by decide,
    show fourTerm (chord (0 : Fin 2) 1) (0, 0) (1, 0) (0, 1) 2 =
      fourTerm (chord (0 : Fin 2) 1) (0, 0) (1, 0) (0, 0) 3 by decide, ← h1,
    show fourTerm (chord (0 : Fin 2) 1) (0, 0) (1, 0) (0, 0) 0 = chord 0 1 * chord 0 0 by decide,
    show fourTerm (chord (0 : Fin 2) 1) (0, 0) (1, 0) (0, 0) 2 = chord 0 1 * chord 0 1 by decide,
    show fourTerm (chord (0 : Fin 2) 1) (0, 0) (1, 0) (0, 1) 1 = chord 0 0 * chord 0 1 by decide,
    show fourTerm (chord (0 : Fin 2) 1) (0, 0) (1, 0) (0, 1) 3 = chord 0 1 * chord 0 1 by
      decide] at h2
  rw [← map_mul, ← map_mul]
  exact (add_right_cancel h2).symm

/-- Over a nontrivial ring of scalars the class of a diagram is not zero. -/
theorem of_ne_zero_of_nontrivial [Nontrivial R] (D : Diagram ι) : of R ι D ≠ 0 :=
  of_ne_zero R ι D

/-- The class of the diagram of one chord on one strand is not zero: a diagram with an isolated
chord is not killed. -/
theorem of_chord_self_ne_zero : of ℚ (Fin 1) (chord 0 0) ≠ 0 :=
  of_ne_zero ℚ (Fin 1) _

/-- The algebra of chord diagrams on three strands is not commutative: the chord joining the
first two strands and the chord joining the first and the last strand do not commute. -/
theorem chord_mul_chord_ne_comm :
    of ℚ (Fin 3) (chord 0 2) * of ℚ (Fin 3) (chord 0 1) ≠
      of ℚ (Fin 3) (chord 0 1) * of ℚ (Fin 3) (chord 0 2) :=
  chord_mul_chord_ne ℚ

/-- Two chords with a common strand do not commute, and by the four-term relation their
commutator is minus the commutator of the first chord with the third chord on three strands. -/
theorem chord_commutator :
    of ℚ (Fin 3) (chord 1 2) * of ℚ (Fin 3) (chord 0 1) -
        of ℚ (Fin 3) (chord 0 1) * of ℚ (Fin 3) (chord 1 2) =
      -(of ℚ (Fin 3) (chord 1 2) * of ℚ (Fin 3) (chord 0 2) -
        of ℚ (Fin 3) (chord 0 2) * of ℚ (Fin 3) (chord 1 2)) := by
  have h := chord_mul_add_comm ℚ
  rw [mul_add, add_mul] at h
  rw [neg_sub, sub_eq_sub_iff_add_eq_add, h, add_comm]

/-- On one strand the algebra of chord diagrams is commutative: a diagram slides along the strand
through any other. -/
theorem mul_comm_fin_one (x y : ChordAlgebra R (Fin 1)) : x * y = y * x :=
  mul_comm_of_unique R x y

/-- On one strand the diagram of two chords that cross and the diagram of two chords one above
the other have different classes: the four-term relations do not identify them. -/
theorem of_cross_ne_of_chord_mul_chord :
    of ℚ (Fin 1) (ofRaw {s((0, 0), (0, 2)), s((0, 1), (0, 3))}) ≠
      of ℚ (Fin 1) (chord 0 0 * chord 0 0) :=
  of_cross_ne ℚ

/-- The scalars embed in the algebra of chord diagrams. -/
theorem algebraMap_injective_test : Function.Injective (algebraMap R (ChordAlgebra R ι)) :=
  algebraMap_injective R ι

/-- The classes of the diagrams span the algebra of chord diagrams. -/
theorem span_range_of_eq_top : Submodule.span R (Set.range (of R ι)) = ⊤ :=
  span_range_of R

/-- The universal property of the algebra of chord diagrams: a multiplicative map on diagrams
whose values satisfy the four-term relations extends to exactly one algebra map. -/
theorem existsUnique_algHom {B : Type*} [Ring B] [Algebra R B] (g : Diagram ι →* B)
    (hg : ∀ (D : Diagram ι) (p q r : ι × ℕ), s(p, q) ∈ D.chords →
      g (D.fourTerm p q r 0) + g (D.fourTerm p q r 2) =
        g (D.fourTerm p q r 1) + g (D.fourTerm p q r 3)) :
    ∃! φ : ChordAlgebra R ι →ₐ[R] B, ∀ D, φ (of R ι D) = g D :=
  ⟨lift R ι g (lift_rel R g hg), lift_of R g _, fun _ hψ =>
    algHom_ext R fun D => (hψ D).trans (lift_of R g _ D).symm⟩

end Classes

section Degree

variable (R : Type*) [CommRing R] (ι : Type*) [DecidableEq ι]

/-- The class of a diagram with `m` chords lies in the part of degree `m`. -/
theorem of_mem_degreePart_degree (D : Diagram ι) : of R ι D ∈ degreePart R ι D.degree :=
  of_mem_degreePart R ι D

/-- Over a nontrivial ring the class of a diagram lies in the part of degree `m` exactly when
the diagram has `m` chords. -/
theorem of_mem_degreePart_iff [Nontrivial R] (D : Diagram ι) (m : ℕ) :
    of R ι D ∈ degreePart R ι m ↔ D.degree = m :=
  ⟨degree_eq_of_of_mem R ι, fun h => h ▸ of_mem_degreePart R ι D⟩

/-- The class of two stacked horizontal chords has degree two and not degree one. -/
theorem chord_mul_chord_mem :
    of ℚ (Fin 3) (chord 0 1) * of ℚ (Fin 3) (chord 1 2) ∈ degreePart ℚ (Fin 3) 2 ∧
      of ℚ (Fin 3) (chord 0 1) * of ℚ (Fin 3) (chord 1 2) ∉ degreePart ℚ (Fin 3) 1 := by
  rw [← map_mul]
  constructor
  · exact (of_mem_degreePart_iff ℚ (Fin 3) _ 2).mpr (by decide)
  · exact fun h => absurd ((of_mem_degreePart_iff ℚ (Fin 3) _ 1).mp h) (by decide)

/-- The unit has degree zero and not degree one. -/
theorem one_notMem_degreePart_one : (1 : ChordAlgebra ℚ (Fin 1)) ∉ degreePart ℚ (Fin 1) 1 := by
  rw [← map_one (of ℚ (Fin 1)), of_mem_degreePart_iff]
  decide

/-- Degrees add up under products. -/
theorem mul_mem_degreePart {m n : ℕ} {x y : ChordAlgebra R ι} (hx : x ∈ degreePart R ι m)
    (hy : y ∈ degreePart R ι n) : x * y ∈ degreePart R ι (m + n) :=
  SetLike.mul_mem_graded hx hy

/-- The algebra of chord diagrams is graded by the number of chords: it is the direct sum of its
parts by degree. -/
theorem isInternal_degreePart_test : DirectSum.IsInternal (degreePart R ι) :=
  isInternal_degreePart R ι

/-- The part of degree `0` consists of the scalar multiples of the unit. -/
theorem degreePart_zero_eq_span_one : degreePart R ι 0 = Submodule.span R {1} :=
  degreePart_zero R ι

/-- The part of degree `1` is spanned by the classes of the diagrams with one chord: the chords
joining two strands and the chords with both end points on one strand. -/
theorem degreePart_one_eq_span :
    degreePart R ι 1 =
      Submodule.span R (Set.range fun ij : ι × ι => of R ι (chord ij.1 ij.2)) :=
  degreePart_one R ι

/-- Over a field the part of degree `0` has dimension one. -/
theorem finrank_degreePart_zero (K : Type*) [Field K] :
    Module.finrank K (degreePart K ι 0) = 1 := by
  rw [degreePart_zero]
  exact finrank_span_singleton (by rw [← map_one (of K ι)]; exact of_ne_zero K ι 1)

/-- Over a field the part of degree `1` has dimension three on two strands and six on three
strands: the classes of the diagrams with one chord are linearly independent, and there is one
of them for each strand and one for each pair of strands. -/
theorem finrank_degreePart_one (K : Type*) [Field K] :
    Module.finrank K (degreePart K (Fin 2) 1) = 3 ∧
      Module.finrank K (degreePart K (Fin 3) 1) = 6 :=
  ⟨finrank_degreePart_one_fin_two K, finrank_degreePart_one_fin_three K⟩

/-- Over a field the part of degree `2` has dimension two on one strand: of the three diagrams
with two chords, the four-term relations identify the two in which the chords do not cross, and
the diagram of two crossing chords is independent of them. -/
theorem finrank_degreePart_two (K : Type*) [Field K] :
    Module.finrank K (degreePart K (Fin 1) 2) = 2 :=
  finrank_degreePart_two_fin_one K

end Degree

section JacobiDiagrams

open Jacobi FiniteTypeFoundations

variable (R : Type*) [CommRing R] (X : Type) [Fintype X] [DecidableEq X]

/-- The algebra of chord diagrams on the strands `X` is the space of Jacobi diagrams on `X`, which
may have trivalent vertices off the strands, modulo the relations AS, IHX and STU. The bijection
reads a chord diagram as a Jacobi diagram all of whose vertices lie on the strands, and it carries
the part of degree `m` onto the span of the Jacobi diagrams of degree `m`, those with `2 * m`
vertices. -/
theorem exists_linearEquiv_tangleSpace :
    ∃ e : ChordAlgebra R X ≃ₗ[R] TangleSpace R (fun _ : X => SiteKind.interval),
      (∀ D : Diagram X, e (of R X D) = TangleSpace.of R _ (chordTangle D)) ∧
      ∀ m, (degreePart R X m).map e.toLinearMap =
        TangleSpace.degreePart R (fun _ : X => SiteKind.interval) m :=
  ⟨LinearEquiv.ofBijective _ (StrandResolution.chordsToJacobi_bijective R),
    chordsToJacobi_of R fun _ => false, StrandResolution.map_degreePart_chordsToJacobi R⟩

/-- The same holds for the space of the source, in which the STU relations are the only ones: the
free module on the Jacobi diagrams on the strands, modulo the differences of equivalent diagrams and
the STU relations. -/
theorem exists_linearEquiv_stuSpace :
    ∃ e : ChordAlgebra R X ≃ₗ[R]
        (TangleDiagram X →₀ R) ⧸ Submodule.span R (FurtherNotions.Stu.stuRelators R fun _ => false),
      (∀ D : Diagram X, e (of R X D) = Submodule.Quotient.mk (Finsupp.single (chordTangle D) 1)) ∧
      ∀ m, (degreePart R X m).map e.toLinearMap =
        Submodule.span R {x | ∃ D : TangleDiagram X, D.degree = m ∧
          x = Submodule.Quotient.mk (Finsupp.single D 1)} :=
  FurtherNotions.Stu.exists_chordAlgebra_equiv_space R X

/-- The Jacobi diagram on three strands with one trivalent vertex off the strands, joined to each
of them. -/
def strandTripod : TangleDiagram (Fin 3) where
  V := Fin 1
  L := Fin 3
  graph := Jacobi.Diagram.tripod
  legs := fun s => [s]
  legs_nodup := List.nodup_singleton
  legs_disjoint := fun _ _ h =>
    List.disjoint_singleton.mpr fun e => h (List.mem_singleton.mp e).symm
  legs_cover := fun s => ⟨s, List.mem_singleton_self s⟩
  linked_leg := fun v => ⟨0, Relation.ReflTransGen.single ⟨Sum.inl (v, 0), rfl, rfl⟩⟩

/-- The edge at the leg on the first strand ends in the first slot of the vertex. -/
theorem strandTripod_pair :
    strandTripod.graph.pair (Sum.inr (0 : Fin 3)) = Sum.inl ((0 : Fin 1), 0) := rfl

omit [Fintype X] in
/-- A Jacobi diagram without trivalent vertices whose legs on every strand follow each other in
the order of their heights is the diagram of the chords that join the partners. -/
theorem of_eq_of_chordTangle_ofRaw (E : TangleDiagram X) [IsEmpty E.V] {τ : E.L → E.L}
    (hτ : ∀ a, E.graph.pair (Sum.inr a) = Sum.inr (τ a)) {key : E.L → X × ℕ}
    (hkey : Function.Injective key)
    (hlegs : ∀ s, (E.legs s).Pairwise fun a b => (key a).2 < (key b).2)
    (hsite : ∀ s a, a ∈ E.legs s ↔ (key a).1 = s) (T : Finset (Sym2 (X × ℕ)))
    (hT : Raw.IsValid T) (hmem : ∀ a, s(key a, key (τ a)) ∈ T)
    (hcov : ∀ z ∈ Raw.points T, ∃ a, key a = z) :
    TangleSpace.of R (fun _ : X => SiteKind.interval) E =
      TangleSpace.of R _ (chordTangle (ofRaw T)) := by
  have hinv : Function.Involutive τ := fun a => by
    have h := E.graph.pair_pair (Sum.inr a)
    rw [hτ, hτ] at h
    exact Sum.inr_injective h
  have hne : ∀ a, τ a ≠ a := fun a h =>
    E.graph.pair_ne (Sum.inr a) ((hτ a).trans (congrArg _ h))
  refine (TangleSpace.of_iso (TangleDiagram.Iso.trans ?_
    (chordTangle_ofRaw_iso hinv hne hkey hT hmem hcov _))).symm
  refine TangleDiagram.Iso.of_pair (D := E) (E := placedTangle key τ hinv hne)
    (Equiv.equivOfIsEmpty E.V (Fin 0)) (Equiv.refl E.L) ?_ fun s => SiteKind.SameLegs.of_eq _
      ((eq_of_increasing (pairwise_sortByHeight hkey s) (hlegs s) fun a =>
        (mem_sortByHeight key).trans (hsite s a).symm).trans (List.map_id _).symm)
  rintro (⟨v, _⟩ | a)
  · exact isEmptyElim v
  · rw [hτ]
    rfl

/-- The Jacobi diagram on three strands with one trivalent vertex, joined to each of them, is not
a chord diagram; in the space it is the commutator of the chord from the first to the second strand
with the chord from the first to the third. -/
theorem chordsToJacobi_commutator :
    chordsToJacobi R (fun _ : Fin 3 => false)
        (of R (Fin 3) (chord 0 1) * of R (Fin 3) (chord 0 2) -
          of R (Fin 3) (chord 0 2) * of R (Fin 3) (chord 0 1)) =
      TangleSpace.of R (fun _ : Fin 3 => SiteKind.interval) strandTripod := by
  let D := strandTripod.unfuse (0 : Fin 3) (0 : Fin 1) strandTripod_pair
  have : IsEmpty D.V := ⟨fun u => u.2 (Subsingleton.elim (α := Fin 1) _ _)⟩
  have : IsEmpty (D.permLegs (Equiv.swap (some (0 : Fin 3)) none)).V := this
  let τ : Option (Fin 3) → Option (Fin 3)
  | none => some 1
  | some 0 => some 2
  | some 1 => none
  | some 2 => some 0
  have hτ : ∀ a : Option (Fin 3), D.graph.pair (Sum.inr a) = Sum.inr (τ a) := by
    rintro (_ | a)
    · rfl
    · fin_cases a <;> rfl
  let key (b : ℕ) : Option (Fin 3) → Fin 3 × ℕ := fun a =>
    a.elim (0, 1 - b) fun i => (i, if i = 0 then b else 0)
  have hkey : Function.Injective (key 0) ∧ Function.Injective (key 1) := by decide
  let l (s : Fin 3) : List (Option (Fin 3)) := if s = 0 then [some 0, none] else [some s]
  rw [map_sub, ← map_mul, ← map_mul, TangleSpace.of_eq_of_unfuse_sub (fun _ => Or.inl rfl)
    strandTripod strandTripod_pair]
  refine congrArg₂ (· - ·) ((chordsToJacobi_of R _ _).trans (Eq.symm ?_))
    ((chordsToJacobi_of R _ _).trans (Eq.symm ?_))
  · rw [show chord (0 : Fin 3) 1 * chord 0 2 = ofRaw {s((0, 0), (2, 0)), s((0, 1), (1, 0))} by
      decide]
    exact of_eq_of_chordTangle_ofRaw R _ _ hτ hkey.1 (by decide)
      (show ∀ (s : Fin 3) (a : Option (Fin 3)), a ∈ [s].flatMap l ↔ (key 0 a).1 = s by decide)
      _ (by decide) (by decide) (by decide)
  · rw [show chord (0 : Fin 3) 2 * chord 0 1 = ofRaw {s((0, 1), (2, 0)), s((0, 0), (1, 0))} by
      decide]
    exact of_eq_of_chordTangle_ofRaw R _ _ hτ hkey.2 (by decide)
      (show ∀ (s : Fin 3) (a : Option (Fin 3)),
        a ∈ ([s].flatMap l).map (Equiv.swap (some 0) none) ↔ (key 1 a).1 = s by decide)
      _ (by decide) (by decide) (by decide)

end JacobiDiagrams

section Operations

open TensorProduct

variable (R : Type*) [CommRing R] (ι : Type*) [DecidableEq ι]

/-- The coproduct of the algebra of chord diagrams is defined by all ways of splitting the
chords of a diagram in two parts: the class of a diagram goes to the sum, over the sets `C` of its
chords, of the class of the diagram of the chords in `C` tensor the class of the diagram of the
other chords. -/
theorem comul_of_eq_sum_powerset (D : Diagram ι) :
    Coalgebra.comul (R := R) (of R ι D) =
      ∑ C ∈ D.chords.powerset, of R ι (ofRaw C) ⊗ₜ[R] of R ι (ofRaw (D.chords \ C)) :=
  comul_of R ι D

/-- With this coproduct the algebra of chord diagrams is a Hopf algebra: the coproduct is
multiplicative, the counit is the coefficient of the diagram without chords, the class of a
diagram with one chord is primitive, and the antipode sends it to its negative. -/
theorem comul_mul_and_counit_and_antipode (x y : ChordAlgebra R ι) (D : Diagram ι) (i j : ι) :
    Coalgebra.comul (R := R) (x * y) =
        Coalgebra.comul (R := R) x * Coalgebra.comul (R := R) y ∧
      Coalgebra.counit (R := R) (of R ι D) = (if D = 1 then 1 else 0) ∧
      Coalgebra.comul (R := R) (of R ι (chord i j)) =
        of R ι (chord i j) ⊗ₜ[R] 1 + 1 ⊗ₜ[R] of R ι (chord i j) ∧
      HopfAlgebra.antipode R (of R ι (chord i j)) = -of R ι (chord i j) := by
  refine ⟨Bialgebra.comul_mul x y, ?_, comul_of_chord R i j,
    antipode_of_of_degree_eq_one R (degree_chord i j)⟩
  show counit R ι (of R ι D) = _
  rw [counit_of]
  refine if_congr ⟨eq_one_of_degree_eq_zero, fun h => ?_⟩ rfl rfl
  rw [h, degree_one]

/-- The deletion of the strand `i` is a homomorphism from the algebra on `n + 1` strands to the
algebra on `n` strands: it sends the class of a diagram with an end point on the strand `i` to
`0`, and it gives back every element to which a strand without end points was added at the
place `i`. -/
theorem slotOperations_snd_of {n : ℕ} (i : Fin (n + 1)) :
    (∀ D : Diagram (Fin (n + 1)), D.count i ≠ 0 →
        (slotOperations R i).2 (of R (Fin (n + 1)) D) = 0) ∧
      ∀ x : ChordAlgebra R (Fin n),
        (slotOperations R i).2 (pull R (Fin.insertNth i none fun a => some a) x) = x :=
  ⟨fun _ hD => pull_succAbove_of_of_count_ne_zero R i hD, pull_succAbove_pull_insertNth R i⟩

/-- Deleting a strand of three: the diagram without chords goes to the diagram without chords,
whichever strand is deleted; the chord joining the first two strands goes to `0` when the first
or the second strand is deleted, and to the chord joining the two strands that are left when the
third is. -/
theorem slotOperations_snd_chord :
    (∀ i : Fin 3, (slotOperations R i).2 (of R (Fin 3) 1) = of R (Fin 2) 1) ∧
      (slotOperations R (0 : Fin 3)).2 (of R (Fin 3) (chord 0 1)) = 0 ∧
      (slotOperations R (1 : Fin 3)).2 (of R (Fin 3) (chord 0 1)) = 0 ∧
      (slotOperations R (2 : Fin 3)).2 (of R (Fin 3) (chord 0 1)) = of R (Fin 2) (chord 0 1) := by
  refine ⟨fun i => by rw [map_one, map_one, map_one], ?_, ?_, ?_⟩
  · exact pull_succAbove_of_of_count_ne_zero R 0 (by decide)
  · exact pull_succAbove_of_of_count_ne_zero R 1 (by decide)
  · show pull R _ _ = _
    rw [pull_of, show lifts (fun a : Fin 2 => some ((2 : Fin 3).succAbove a))
      (chord (0 : Fin 3) 1) = {chord (0 : Fin 2) 1} by decide]
    exact add_zero _

/-- Doubling a strand of two sends the chord joining the two strands to the sum of its two
liftings, in which the end point on the doubled strand has gone to either copy; on one strand
the chord has four liftings, and the chord joining the two copies arises twice. -/
theorem double_chord :
    double R (0 : Fin 2) (of R (Fin 2) (chord 0 1)) =
        of R (Fin 3) (chord 0 2) + of R (Fin 3) (chord 1 2) ∧
      double R (1 : Fin 2) (of R (Fin 2) (chord 0 1)) =
        of R (Fin 3) (chord 0 1) + of R (Fin 3) (chord 0 2) ∧
      double R (0 : Fin 1) (of R (Fin 1) (chord 0 0)) =
        of R (Fin 2) (chord 0 0) + 2 * of R (Fin 2) (chord 0 1) + of R (Fin 2) (chord 1 1) := by
  refine ⟨?_, ?_, ?_⟩
  · show pull R _ _ = _
    rw [pull_of, show lifts (fun a : Fin 3 => some ((0 : Fin 2).predAbove a))
      (chord (0 : Fin 2) 1) = {chord (0 : Fin 3) 2, chord 1 2} by decide]
    show of R (Fin 3) (chord 0 2) + (of R (Fin 3) (chord 1 2) + 0) = _
    rw [add_zero]
  · show pull R _ _ = _
    rw [pull_of, show lifts (fun a : Fin 3 => some ((1 : Fin 2).predAbove a))
      (chord (0 : Fin 2) 1) = {chord (0 : Fin 3) 1, chord 0 2} by decide]
    show of R (Fin 3) (chord 0 1) + (of R (Fin 3) (chord 0 2) + 0) = _
    rw [add_zero]
  · show pull R _ _ = _
    rw [pull_of, show lifts (fun a : Fin 2 => some ((0 : Fin 1).predAbove a))
      (chord (0 : Fin 1) 0) = {chord (0 : Fin 2) 0, chord 0 1, chord 0 1, chord 1 1} by decide]
    show of R (Fin 2) (chord 0 0) + (of R (Fin 2) (chord 0 1) +
      (of R (Fin 2) (chord 0 1) + (of R (Fin 2) (chord 1 1) + 0))) = _
    rw [add_zero, two_mul, add_assoc, add_assoc]

/-- Deleting either copy of a doubled strand gives back the element. -/
theorem slotOperations_snd_double {n : ℕ} (i : Fin (n + 1)) (x : ChordAlgebra R (Fin (n + 1))) :
    (slotOperations R i.castSucc).2 (double R i x) = x ∧
      (slotOperations R i.succ).2 (double R i x) = x :=
  ⟨pull_succAbove_castSucc_pull_predAbove R i x, pull_succAbove_succ_pull_predAbove R i x⟩

/-- The permutations of three strands act on the algebra of chord diagrams on three strands by
homomorphisms: the chord joining two different strands goes to the chord joining their images,
acting by `τ` and then by `σ` is acting by `σ * τ`, and the identity acts as the identity. -/
theorem strandPermutation_onChordAlgebra_chord (σ τ : Equiv.Perm (Fin 3)) {i j : Fin 3}
    (h : i ≠ j) (x : ChordAlgebra R (Fin 3)) :
    strandPermutation.onChordAlgebra R σ (of R (Fin 3) (chord i j)) =
        of R (Fin 3) (chord (σ i) (σ j)) ∧
      strandPermutation.onChordAlgebra R σ (strandPermutation.onChordAlgebra R τ x) =
        strandPermutation.onChordAlgebra R (σ * τ) x ∧
      strandPermutation.onChordAlgebra R 1 x = x := by
  have h1 : ∀ k : Fin 3, Finset.univ.filter (fun a => some (σ.symm a) = some k) = {σ k} := by
    intro k
    ext a
    rw [Finset.mem_filter, Finset.mem_singleton, Option.some_inj, Equiv.symm_apply_eq]
    exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩
  refine ⟨?_, pull_pull R _ _ x, DFunLike.congr_fun (pull_some R) x⟩
  unfold strandPermutation.onChordAlgebra
  rw [pull_of_chord R _ h, h1, h1, Finset.sum_singleton, Finset.sum_singleton]

/-- Closing the strand of the diagrams on one strand to a circle is a homomorphism to the
algebra of chord diagrams on a circle, whose product is the connected sum: products go to
products and the unit to the unit. -/
theorem closure_mul_and_one (x y : ChordAlgebra R (Fin 1)) :
    closure R [0] (x * y) = closure R [0] x * closure R [0] y ∧
      closure R [0] (1 : ChordAlgebra R (Fin 1)) = 1 :=
  ⟨closure_single_mul R x y, closure_single_one R⟩

/-- The closure of the diagram with one chord is the diagram with one chord on the circle, and
the closure of the diagram of two crossing chords is the diagram on the circle whose two chords
cross. -/
theorem closure_of_chord :
    closure R [0] (of R (Fin 1) (chord 0 0)) =
        ChordDiagram.Space.of R (ChordDiagram.OnCircles.mk (fun _ => [0, 0]) (by decide)) ∧
      closure R [0] (of R (Fin 1) (ofRaw {s((0, 0), (0, 2)), s((0, 1), (0, 3))})) =
        ChordDiagram.Space.of R
          (ChordDiagram.OnCircles.mk (fun _ => [0, 1, 0, 1]) (by decide)) := by
  have ho : ∀ s : Fin 1, s ∈ [(0 : Fin 1)] := by decide
  constructor
  · rw [closure_of_eq_ofWords R ho, ← ChordDiagram.Space.ofWords_of_isCode]
    congr 1
    funext _
    rw [closureWord_eq_firstPlaces ho (List.nodup_singleton 0)]
    decide
  · rw [closure_of_eq_ofWords R ho, ← ChordDiagram.Space.ofWords_of_isCode]
    congr 1
    funext _
    rw [closureWord_eq_firstPlaces ho (List.nodup_singleton 0)]
    decide

/-- Closing the strand is a bijection from the algebra of chord diagrams on one strand onto the
space of chord diagrams on a circle: modulo the four-term relations, chord diagrams on a line
and on a circle are the same. -/
theorem closure_bijective :
    Function.Bijective
      (closure R [0] : ChordAlgebra R (Fin 1) →ₗ[R] ChordDiagram.Space R 1) :=
  closure_single_bijective R

end Operations

end ChordAlgebra

namespace CompletedChordAlgebra

section FormalSums

variable (R : Type*) [CommRing R] {ι : Type*} [DecidableEq ι]

/-- Two elements of the completed algebra with the same terms are equal. -/
theorem ext_component {x y : CompletedChordAlgebra R ι}
    (h : ∀ d, GradedCompletion.component (ChordAlgebra.degreePart R ι) d x =
      GradedCompletion.component (ChordAlgebra.degreePart R ι) d y) : x = y :=
  GradedCompletion.ext h

/-- Every sequence of terms, the `d`-th of degree `d`, is the sequence of terms of an element
of the completed algebra: infinitely many terms may be different from zero. -/
theorem exists_component_eq (f : ∀ d, ChordAlgebra.degreePart R ι d) :
    ∃ x : CompletedChordAlgebra R ι,
      ∀ d, GradedCompletion.component (ChordAlgebra.degreePart R ι) d x = f d :=
  ⟨GradedCompletion.mk _ f, fun d => GradedCompletion.component_mk f d⟩

/-- The geometric series of the chord on one strand is an element of the completed algebra; all
its terms are different from zero, so that it is not a finite combination of diagrams. -/
theorem exists_geometric_series :
    ∃ x : CompletedChordAlgebra ℚ (Fin 1),
      ∀ d, GradedCompletion.component (ChordAlgebra.degreePart ℚ (Fin 1)) d x =
          ChordAlgebra.of ℚ (Fin 1) (chord 0 0) ^ d ∧
        GradedCompletion.component (ChordAlgebra.degreePart ℚ (Fin 1)) d x ≠ 0 := by
  have hmem : ∀ d, ChordAlgebra.of ℚ (Fin 1) (chord 0 0) ^ d ∈
      ChordAlgebra.degreePart ℚ (Fin 1) d := by
    intro d
    have h := SetLike.pow_mem_graded d (ChordAlgebra.of_chord_mem_degreePart ℚ (0 : Fin 1) 0)
    rwa [smul_eq_mul, mul_one] at h
  refine ⟨GradedCompletion.mk _ fun d => ⟨_, hmem d⟩, fun d => ?_⟩
  rw [GradedCompletion.component_mk]
  refine ⟨rfl, ?_⟩
  show ChordAlgebra.of ℚ (Fin 1) (chord 0 0) ^ d ≠ 0
  rw [← map_pow]
  exact ChordAlgebra.of_ne_zero ℚ (Fin 1) _

/-- The element `R = exp (u / 2)` of the completed algebra on two strands, with `u` the chord
joining them: its term of degree `d` is `u ^ d / (2 ^ d d!)`, which is not zero, and its product
with `exp (-u / 2)` is `1`. -/
theorem component_exp_half_chord :
    (∀ d : ℕ, GradedCompletion.component (ChordAlgebra.degreePart ℚ (Fin 2)) d
          (rMatrix ℚ (0 : Fin 2) 1).val =
        (2 ^ d * d.factorial : ℚ)⁻¹ • ChordAlgebra.of ℚ (Fin 2) (chord 0 1) ^ d ∧
      GradedCompletion.component (ChordAlgebra.degreePart ℚ (Fin 2)) d
          (rMatrix ℚ (0 : Fin 2) 1).val ≠ 0) ∧
    (rMatrix ℚ (0 : Fin 2) 1).val * GradedCompletion.exp (-halfChord ℚ (0 : Fin 2) 1) = 1 := by
  have h : ∀ d : ℕ, GradedCompletion.component (ChordAlgebra.degreePart ℚ (Fin 2)) d
          (rMatrix ℚ (0 : Fin 2) 1).val =
        (2 ^ d * d.factorial : ℚ)⁻¹ • ChordAlgebra.of ℚ (Fin 2) (chord 0 1) ^ d := by
    intro d
    have h1 : halfChord ℚ (0 : Fin 2) 1 = GradedCompletion.ofHomogeneous
        (ChordAlgebra.degreePart ℚ (Fin 2)) 1
        ((2⁻¹ : ℚ) • ⟨_, ChordAlgebra.of_chord_mem_degreePart ℚ (0 : Fin 2) 1⟩) := by
      rw [map_smul]
      rfl
    show GradedCompletion.component _ d (GradedCompletion.exp (halfChord ℚ (0 : Fin 2) 1)) = _
    rw [h1, GradedCompletion.component_exp_ofHomogeneous_one, Submodule.coe_smul, smul_pow,
      smul_smul, mul_inv, inv_pow, mul_comm]
    rfl
  refine ⟨fun d => ⟨h d, ?_⟩, (rMatrix ℚ (0 : Fin 2) 1).val_inv⟩
  rw [h d, ← map_pow]
  exact smul_ne_zero (by positivity) (ChordAlgebra.of_ne_zero ℚ (Fin 2) _)

/-- The axioms of an associator are equations in the completed algebras on three and on four
strands.  The source's exercise on them: when deleting the middle strand sends `Φ` to `1`, the
pentagon relation implies that so do deleting the first and deleting the last strand. -/
theorem delete_eq_one_of_pentagon {Φ : CompletedChordAlgebra R (Fin 3)} (h : delete R 1 Φ = 1)
    (hp : addStrand R 0 Φ * double R 1 Φ * addStrand R 3 Φ = double R 2 Φ * double R 0 Φ) :
    delete R 0 Φ = 1 ∧ delete R 2 Φ = 1 :=
  Checks.Associators.delete_eq_one_of_pentagon R h hp

/-- The term of degree `d` of a product is the sum of the products of the terms of degrees `i`
and `j` with `i + j = d`. -/
theorem component_mul_eq (d : ℕ) (x y : CompletedChordAlgebra R ι) :
    GradedCompletion.component (ChordAlgebra.degreePart R ι) d (x * y) =
      ∑ p ∈ Finset.antidiagonal d,
        GradedCompletion.component (ChordAlgebra.degreePart R ι) p.1 x *
          GradedCompletion.component (ChordAlgebra.degreePart R ι) p.2 y :=
  GradedCompletion.component_mul d x y

/-- On no strands the only diagram is the diagram without chords, and the completed algebra
consists of the scalars. -/
theorem exists_eq_algebraMap_of_isEmpty [IsEmpty ι] (x : CompletedChordAlgebra R ι) :
    ∃ r : R, x = algebraMap R (CompletedChordAlgebra R ι) r := by
  have hD : ∀ D : Diagram ι, D.degree = 0 := fun D => by
    unfold degree
    rw [Finset.eq_empty_of_isEmpty D.chords, Finset.card_empty]
  have h0 := GradedCompletion.component_mem (𝒜 := ChordAlgebra.degreePart R ι) 0 x
  rw [ChordAlgebra.degreePart_zero, Submodule.mem_span_singleton] at h0
  obtain ⟨r, hr⟩ := h0
  refine ⟨r, GradedCompletion.ext fun d => ?_⟩
  rw [GradedCompletion.component_algebraMap]
  by_cases hd : d = 0
  · subst hd
    rw [if_pos rfl, ← hr, Algebra.algebraMap_eq_smul_one]
  · rw [if_neg hd]
    have hmem := GradedCompletion.component_mem (𝒜 := ChordAlgebra.degreePart R ι) d x
    have hempty : {D : Diagram ι | D.degree = d} = ∅ :=
      Set.eq_empty_of_forall_notMem fun D hDd => hd (hDd.symm.trans (hD D))
    unfold ChordAlgebra.degreePart at hmem
    rw [hempty, Set.image_empty, Submodule.span_empty] at hmem
    exact (Submodule.mem_bot R).mp hmem

/-- The completed algebra of chord diagrams on no strands over the rational numbers consists of
the scalars. -/
theorem exists_eq_algebraMap_fin_zero (x : CompletedChordAlgebra ℚ (Fin 0)) :
    ∃ r : ℚ, x = algebraMap ℚ (CompletedChordAlgebra ℚ (Fin 0)) r :=
  exists_eq_algebraMap_of_isEmpty ℚ x

/-- On no strands the completed algebra over the rational numbers is countable, since it
consists of the scalars. -/
theorem countable_fin_zero : Countable (CompletedChordAlgebra ℚ (Fin 0)) :=
  Function.Surjective.countable (f := algebraMap ℚ (CompletedChordAlgebra ℚ (Fin 0)))
    fun x => (exists_eq_algebraMap_fin_zero x).imp fun _ h => h.symm

/-- On one strand the completed algebra over the rational numbers is not countable: the formal
sums of the powers of the chord on one strand with exponents in a set of natural numbers are
different for different sets. -/
theorem not_countable_fin_one : ¬ Countable (CompletedChordAlgebra ℚ (Fin 1)) := by
  intro h
  have hmem : ∀ d, ChordAlgebra.of ℚ (Fin 1) (chord 0 0) ^ d ∈
      ChordAlgebra.degreePart ℚ (Fin 1) d := by
    intro d
    have h := SetLike.pow_mem_graded d (ChordAlgebra.of_chord_mem_degreePart ℚ (0 : Fin 1) 0)
    rwa [smul_eq_mul, mul_one] at h
  have hne : ∀ d, ChordAlgebra.of ℚ (Fin 1) (chord 0 0) ^ d ≠ 0 := by
    intro d
    rw [← map_pow]
    exact ChordAlgebra.of_ne_zero ℚ (Fin 1) _
  obtain ⟨g, hg⟩ := h.exists_injective_nat
  classical
  let φ : Set ℕ → CompletedChordAlgebra ℚ (Fin 1) := fun S =>
    GradedCompletion.mk _ fun d => if d ∈ S then ⟨_, hmem d⟩ else 0
  have hφ : Function.Injective φ := by
    intro S T hST
    ext n
    have h1 := congrArg (GradedCompletion.component (ChordAlgebra.degreePart ℚ (Fin 1)) n) hST
    simp only [φ, GradedCompletion.component_mk] at h1
    by_cases hS : n ∈ S <;> by_cases hT : n ∈ T
    · exact ⟨fun _ => hT, fun _ => hS⟩
    · rw [if_pos hS, if_neg hT] at h1
      exact absurd h1 (hne n)
    · rw [if_neg hS, if_pos hT] at h1
      exact absurd h1.symm (hne n)
    · exact ⟨fun h' => absurd h' hS, fun h' => absurd h' hT⟩
  exact Function.cantor_injective (g ∘ φ) (hg.comp hφ)

/-- Over a field, an element of the completed algebra is invertible exactly when its term of
degree zero is not zero. -/
theorem isUnit_iff_component_zero_ne_zero (K : Type*) [Field K]
    (x : CompletedChordAlgebra K ι) :
    IsUnit x ↔ GradedCompletion.component (ChordAlgebra.degreePart K ι) 0 x ≠ 0 := by
  constructor
  · rintro ⟨u, rfl⟩ h
    have h1 := congrArg (GradedCompletion.component (ChordAlgebra.degreePart K ι) 0) u.mul_inv
    rw [GradedCompletion.component_zero_mul, h, zero_mul,
      GradedCompletion.component_zero_one] at h1
    exact ChordAlgebra.of_ne_zero K ι 1 (by rw [map_one]; exact h1.symm)
  · intro h
    have h0 := GradedCompletion.component_mem (𝒜 := ChordAlgebra.degreePart K ι) 0 x
    rw [ChordAlgebra.degreePart_zero, Submodule.mem_span_singleton] at h0
    obtain ⟨a, ha⟩ := h0
    have ha0 : a ≠ 0 := by
      rintro rfl
      rw [zero_smul] at ha
      exact h ha.symm
    have hy : IsUnit (a⁻¹ • x) := by
      apply GradedCompletion.isUnit_of_component_zero_eq_one
      rw [map_smul, ← ha, smul_smul, inv_mul_cancel₀ ha0, one_smul]
    have hx : x = algebraMap K (CompletedChordAlgebra K ι) a * (a⁻¹ • x) := by
      rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, smul_smul,
        mul_inv_cancel₀ ha0, one_smul]
    rw [hx]
    exact ((IsUnit.mk0 a ha0).map (algebraMap K (CompletedChordAlgebra K ι))).mul hy

/-- Over a field the completed algebra of chord diagrams is a local ring: of two elements with
sum `1`, one has a term of degree zero different from zero, and is invertible. -/
theorem isLocalRing_of_field (K : Type*) [Field K] : IsLocalRing (CompletedChordAlgebra K ι) := by
  have hne : (0 : CompletedChordAlgebra K ι) ≠ 1 := by
    intro h
    have h1 := congrArg (GradedCompletion.component (ChordAlgebra.degreePart K ι) 0) h
    rw [map_zero, GradedCompletion.component_zero_one] at h1
    exact ChordAlgebra.of_ne_zero K ι 1 (by rw [map_one]; exact h1.symm)
  have : Nontrivial (CompletedChordAlgebra K ι) := ⟨⟨0, 1, hne⟩⟩
  refine ⟨fun {a b} hab => ?_⟩
  by_contra hcon
  rw [not_or, isUnit_iff_component_zero_ne_zero, isUnit_iff_component_zero_ne_zero, not_not,
    not_not] at hcon
  have h1 := congrArg (GradedCompletion.component (ChordAlgebra.degreePart K ι) 0) hab
  rw [map_add, hcon.1, hcon.2, add_zero, GradedCompletion.component_zero_one] at h1
  exact ChordAlgebra.of_ne_zero K ι 1 (by rw [map_one]; exact h1.symm)

end FormalSums

end CompletedChordAlgebra

open SharedLemmasB.LinearChords in
/-- On one strand the four-term relations are those of the linear chord diagrams, whose end points
are numbered along the line. -/
theorem fourTermRel_iff_linearChordDiagram (R : Type*) [CommRing R] :
    ∃ f : LinearChordDiagram ≃ Diagram (Fin 1),
      (∀ E, (f E).chords =
        (Finset.range (2 * E.degree)).image fun i => s((0, i), (0, E.pair i))) ∧
      ∀ x y, FourTermRel R (Fin 1) x y ↔
        ∃ D₁ D₂ D₃ D₄, LinearChordDiagram.IsFourTerm D₁ D₂ D₃ D₄ ∧
          x = .of R _ (f D₁) + .of R _ (f D₃) ∧ y = .of R _ (f D₂) + .of R _ (f D₄) :=
  ⟨.ofBijective toStrand ⟨toStrand_injective, toStrand_surjective⟩, chords_toStrand,
    fourTermRel_iff R⟩

end StrandChord
