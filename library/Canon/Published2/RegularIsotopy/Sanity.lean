/-
Tests for regular isotopy of link diagrams.
-/
import Canon.Diagram.ReidemeisterEquivalence.Sanity
import Canon.Published2.RegularIsotopy

/-!
# Tests for `Published2.RegularIsotopy`

* Regular isotopy is an equivalence relation, finer than the equivalence by all Reidemeister moves
  and contained in the one by framed moves.
* It keeps the Kauffman bracket and, for oriented diagrams, the writhe.
* The two circles of a split link can be drawn apart or across each other. A curl cannot be removed,
  and neither can two curls with the same sign.
-/

namespace Published2.RegularIsotopy.RegularIsotopySanity

open Diagram Diagram.PD Diagram.Example LinkPoly

/-! ### An equivalence relation -/

/-- Regular isotopy is an equivalence relation. -/
theorem equivalence_regularIsotopic : Equivalence RegularIsotopic := by
  refine ⟨fun _ => Relation.ReflTransGen.refl, fun {D D'} h => ?_, fun h h' => h.trans h'⟩
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih =>
    refine Relation.ReflTransGen.head ?_ ih
    rcases hstep with h | h | h
    · exact Or.inl h.symm
    · exact Or.inr (Or.inl h.symm)
    · exact Or.inr (Or.inr h.symm)

/-- Relabellings, second moves and third moves are regular isotopies. -/
theorem regularIsotopic_of_step {D D' : PD} (h : D.Iso D' ∨ D.IsOmega2 D' ∨ D.IsOmega3 D') :
    RegularIsotopic D D' :=
  Relation.ReflTransGen.single h

/-- Regular isotopy of oriented diagrams is an equivalence relation. -/
theorem equivalence_orientedRegularIsotopic : Equivalence OrientedRegularIsotopic :=
  ⟨fun _ => Relation.ReflTransGen.refl, ReidemeisterEquivalence.orientedReidemeisterEquivalent_symm,
    fun h h' => h.trans h'⟩

/-- Relabellings, second moves and third moves of oriented diagrams are regular isotopies, whatever
the directions of the strands at the move. -/
theorem orientedRegularIsotopic_of_step {X Y : Σ D : PD, D.Orientation}
    (h : IsoCarrying X.1 Y.1 X.2.out Y.2.out ∨ ∃ τ, IsOrientedReidemeisterMove (.inr τ) X Y) :
    OrientedRegularIsotopic X Y :=
  Relation.ReflTransGen.single (h.imp_right fun ⟨τ, h⟩ => ⟨.inr τ, ⟨τ, rfl⟩, h⟩)

/-- Regularly isotopic diagrams are related by framed moves. -/
theorem framedReidemeisterEquivalent_of_regularIsotopic {D D' : PD} (h : RegularIsotopic D D') :
    D.FramedReidemeisterEquivalent D' :=
  Relation.ReflTransGen.mono (fun _ _ => Or.imp_right Or.inr) _ _ h

/-- Regularly isotopic diagrams are related by Reidemeister moves. -/
theorem reidemeisterEquivalent_of_regularIsotopic {D D' : PD} (h : RegularIsotopic D D') :
    D.ReidemeisterEquivalent D' :=
  Relation.ReflTransGen.mono (fun _ _ => Or.imp_right Or.inr) _ _ h

/-- Without the directions, regularly isotopic oriented diagrams are regularly isotopic. -/
theorem regularIsotopic_of_oriented {X Y : Σ D : PD, D.Orientation}
    (h : OrientedRegularIsotopic X Y) : RegularIsotopic X.1 Y.1 := by
  have key : ∀ {τ : Bool × Bool ⊕ Bool × Bool × Bool} {E E' : Σ D : PD, D.Orientation},
      IsOrientedMove (.inr τ) E E' → RegularIsotopic E.1 E'.1 := by
    rintro (⟨parallel, firstPositive⟩ | ⟨tm, tb, mb⟩) E E' hm
    · exact regularIsotopic_of_step (Or.inr (Or.inl (hm.isOmega2_of_addsBigon hm.addsBigon)))
    · exact regularIsotopic_of_step (Or.inr (Or.inr (Or.inl hm.flipsTriangle)))
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih =>
    refine Relation.ReflTransGen.trans ih ?_
    rcases hstep with h | ⟨-, ⟨τ, rfl⟩, ⟨hm, -⟩ | ⟨hm, -⟩⟩
    · exact regularIsotopic_of_step (Or.inl h.iso)
    · exact key hm
    · exact equivalence_regularIsotopic.symm (key hm)

/-! ### Invariants -/

/-- The Kauffman bracket is an invariant of regular isotopy. -/
theorem kauffmanBracket_eq_of_regularIsotopic {D D' : PD} (h : RegularIsotopic D D') :
    kauffmanBracket D' = kauffmanBracket D :=
  ReidemeisterEquivalence.kauffmanBracket_eq_of_framedReidemeisterEquivalent
    (framedReidemeisterEquivalent_of_regularIsotopic h)

/-- The parity of the number of crossings is an invariant of regular isotopy. -/
theorem numCrossings_mod_two_of_regularIsotopic {D D' : PD} (h : RegularIsotopic D D') :
    D.numCrossings % 2 = D'.numCrossings % 2 :=
  ReidemeisterEquivalence.numCrossings_mod_two_of_framedReidemeisterEquivalent
    (framedReidemeisterEquivalent_of_regularIsotopic h)

/-- The writhe is an invariant of regular isotopy of oriented diagrams. -/
theorem writhe_eq_of_orientedRegularIsotopic {X Y : Σ D : PD, D.Orientation}
    (h : OrientedRegularIsotopic X Y) : Y.1.writhe Y.2 = X.1.writhe X.2 := by
  have key : ∀ {τ : Bool × Bool ⊕ Bool × Bool × Bool} {E E' : Σ D : PD, D.Orientation},
      IsOrientedMove (.inr τ) E E' → E'.1.writhe E'.2 = E.1.writhe E.2 := by
    rintro (⟨parallel, firstPositive⟩ | τ) E E' hm
    · exact hm.writhe_bigon
    · exact writhe_eq_of_isOrientedMove_triangle hm
  induction h with
  | refl => rfl
  | tail _ hstep ih =>
    refine Eq.trans ?_ ih
    rcases hstep with h | ⟨-, ⟨τ, rfl⟩, ⟨hm, -⟩ | ⟨hm, -⟩⟩
    · exact h.writhe_eq
    · exact key hm
    · exact (key hm).symm

/-! ### Examples -/

/-- Two circles without crossings are regularly isotopic to two circles one of which lies across the
other, and the diagram of the unknot with three crossings that do not alternate is regularly
isotopic to the one in which a strand has been moved across a crossing. -/
theorem regularIsotopic_examples :
    RegularIsotopic (unlink 2) splitPair ∧ RegularIsotopic trefoilChanged threeCurls :=
  ⟨regularIsotopic_of_step (Or.inr (Or.inl (by decide))),
    regularIsotopic_of_step (Or.inr (Or.inr ReidemeisterEquivalence.isOmega3_trefoilChanged))⟩

/-- A curl cannot be removed by regular isotopy, nor can two curls with the same sign, although all
these are diagrams of the unknot. -/
theorem not_regularIsotopic_curls :
    ¬ RegularIsotopic kink unknot ∧ ¬ RegularIsotopic kink kinkNeg ∧
      ¬ RegularIsotopic unknot sameCurls :=
  ⟨fun h => ReidemeisterEquivalence.not_framedReidemeisterEquivalent_unknot_kink.1
      (framedReidemeisterEquivalent_of_regularIsotopic (equivalence_regularIsotopic.symm h)),
    fun h => ReidemeisterEquivalence.not_framedReidemeisterEquivalent_curls.1
      (framedReidemeisterEquivalent_of_regularIsotopic h),
    fun h => ReidemeisterEquivalence.not_framedReidemeisterEquivalent_curls.2.1
      (framedReidemeisterEquivalent_of_regularIsotopic h)⟩

/-- With directions a second and a third move lead from the diagram of the unknot with one negative
crossing to the triangle with three curls. -/
theorem orientedRegularIsotopic_threeCurlsOriented :
    OrientedRegularIsotopic kinkNegOriented threeCurlsOriented :=
  (orientedRegularIsotopic_of_step (Or.inr ⟨.inl (true, true),
      Or.inl ⟨show IsOrientedMove _ kinkNegOriented trefoilChangedOriented by decide,
        by decide⟩⟩)).trans
    (orientedRegularIsotopic_of_step (Or.inr ⟨.inr (false, true, false),
      Or.inl ⟨ReidemeisterEquivalence.isOrientedMove_trefoilChangedOriented, by decide⟩⟩))

/-- The oriented circle with one curl is not regularly isotopic to the oriented circle without
crossings, nor to the one with the opposite curl. -/
theorem not_orientedRegularIsotopic_kinkOriented :
    ¬ OrientedRegularIsotopic (unknotOriented true) kinkOriented ∧
      ¬ OrientedRegularIsotopic kinkOriented kinkNegOriented :=
  ⟨fun h => absurd (writhe_eq_of_orientedRegularIsotopic h) (by decide),
    fun h => absurd (writhe_eq_of_orientedRegularIsotopic h) (by decide)⟩

end Published2.RegularIsotopy.RegularIsotopySanity
