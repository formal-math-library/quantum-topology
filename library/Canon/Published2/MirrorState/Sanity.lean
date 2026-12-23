/-
Tests for the enhanced states of the mirror image.
-/
import Canon.Diagram.Witnesses.Standard
import Canon.Lemmas.Khovanov.Incidence
import Canon.Lemmas.Khovanov.MarkedCircle
import Canon.Lemmas.Khovanov.Torsion.Mirror
import Canon.Lemmas.Links2.MirrorState
import Canon.Published2.MirrorState

/-!
# Tests for `Published2.MirrorState`

* Circles: the identification keeps the circle through each end of a strand and each component
  without crossings.
* Dual states: a bijection; heights `h` and `n - h`, degrees `j` and `n - j` for `n` crossings; the
  matrix of the Khovanov differential of the mirror image is the transpose of that of the diagram,
  up to a sign for each state.
* Reduced dual states: relabel the marked circle, then take the dual state; a bijection; the same
  degrees in the reduced complex, and the same transposition.
* Values: on the round circle the dual state exchanges `1` and `x`, and the reduced one keeps `1`;
  the state of the right-handed trefoil with three `0`-smoothings goes to the one of the left-handed
  trefoil with three `1`-smoothings, both with two circles.
-/

namespace Published2.MirrorState

namespace MirrorStateSanity

open Diagram KhovanovB
open LinkPoly.KauffmanWitness (unknot)

variable {D : PD} {p : D.Edge}

/-! ### Circles -/

/-- Property. The circle through an end of a strand goes to the circle through the same end. -/
theorem circle_dartCircle (s : D.State) (d : D.Dart) :
    circle D s (D.dartCircle s d) = D.mirror.dartCircle (opposite s) d := by
  refine congrArg Sum.inl (Subtype.ext ?_)
  show D.circleRoot s d = D.mirror.circleRoot (opposite s) d
  unfold PD.circleRoot
  rw [smooth_opposite]
  rfl

/-- Property. A component without crossings goes to itself. -/
theorem circle_loopCircle (s : D.State) (l : Fin D.loops) :
    circle D s (D.loopCircle s l) = D.mirror.loopCircle (opposite s) l :=
  rfl

/-- Property. The circle on which an arc lies goes to the circle on which the same arc lies. -/
theorem circle_circleOf (s : D.State) (e : D.Edge) :
    circle D s (D.circleOf s e) = D.mirror.circleOf (opposite s) e := by
  rcases e with ⟨⟨d⟩⟩ | l
  · exact circle_dartCircle s d
  · rfl

/-! ### Dual enhanced states -/

/-- Property. The labels of the dual state. -/
theorem dual_label (S : EnhancedState D) (C : D.Circle S.state) :
    (dual S).label (circle D S.state C) = !S.label C :=
  congrArg (fun C => !S.label C) ((circle D S.state).symm_apply_apply C)

/-- The dual state is the one by which the library transposes the Khovanov differential. -/
theorem dual_eq_mirrorState (S : EnhancedState D) : dual S = KhovanovB.mirrorState S := by
  refine (EnhancedState.eq_iff_label _ _).2 ⟨rfl, fun d => ?_, fun l => rfl⟩
  refine Eq.trans ?_ (KhovanovB.mirrorState_label_dartCircle S d).symm
  exact (congrArg (dual S).label (circle_dartCircle S.state d).symm).trans (dual_label S _)

/-- Property. Every enhanced state of the mirror image is dual to exactly one of the diagram. -/
theorem bijective_dual : Function.Bijective (dual (D := D)) := by
  rw [show dual (D := D) = KhovanovB.mirrorState from funext dual_eq_mirrorState]
  exact ⟨KhovanovB.mirrorState_injective, KhovanovB.mirrorState_surjective⟩

/-- Property. With `n` crossings a state of height `h` and degree `j` has a dual state of height
`n - h` and degree `n - j`. -/
theorem height_dual (S : EnhancedState D) :
    (dual S).height = D.numCrossings - S.height ∧ (dual S).qDegree = D.numCrossings - S.qDegree := by
  rw [dual_eq_mirrorState]
  exact ⟨KhovanovB.height_mirrorState S, KhovanovB.qDegree_mirrorState S⟩

/-- The duality of the complexes. Up to a sign `ε s` for every state `s`, the coefficient of the
dual of `x` in the Khovanov differential of the dual of `y` is the coefficient of `y` in the
differential of `x`. -/
theorem differentialCoeff_dual (D : PD) : ∃ ε : D.State → ℤ, (∀ s, ε s * ε s = 1) ∧
    ∀ x y : EnhancedState D, differentialCoeff D.mirror (dual x) (dual y) =
      ε x.state * ε y.state * differentialCoeff D y x := by
  refine ⟨mirrorSign, mirrorSign_mul_self, fun x y => ?_⟩
  rw [dual_eq_mirrorState, dual_eq_mirrorState]
  exact KhovanovB.incidence_mirrorState (isMergeSplit_of_isPlanar D.isPlanar) x y

/-! ### Reduced dual states -/

/-- The reduced dual state is found by relabelling the marked circle `x` and taking the dual. -/
theorem reducedDual_eq (S : ReducedState D p) : (reducedDual S).1 = dual (relabel S) := by
  have h : (reducedDual S).1.label = (dual (relabel S)).label := by
    funext C
    obtain ⟨B, rfl⟩ := (circle D S.1.state).surjective C
    refine Eq.trans ?_ (dual_label (relabel S) B).symm
    show (if circle D S.1.state B = D.mirror.circleOf (opposite S.1.state) p then false
      else !S.1.label ((circle D S.1.state).symm (circle D S.1.state B))) =
      !(Function.update S.1.label (D.circleOf S.1.state p) true) B
    rw [← circle_circleOf, Equiv.symm_apply_apply]
    by_cases hB : B = D.circleOf S.1.state p
    · rw [if_pos (congrArg _ hB), hB, Function.update_self]
      rfl
    · rw [if_neg fun e => hB ((circle D S.1.state).injective e), Function.update_of_ne hB]
  exact congrArg (EnhancedState.mk (D := D.mirror) (opposite S.1.state)) h

/-- Property. Every reduced state of the mirror image is dual to exactly one of the diagram. -/
theorem bijective_reducedDual : Function.Bijective (reducedDual (D := D) (p := p)) := by
  constructor
  · intro S T h
    refine relabel_injective (bijective_dual.1 ?_)
    rw [← reducedDual_eq, ← reducedDual_eq, h]
  · intro T
    obtain ⟨U, hU⟩ := bijective_dual.2
      (⟨T.1.state, Function.update T.1.label (D.mirror.circleOf T.1.state p) true⟩ :
        EnhancedState D.mirror)
    obtain ⟨s, f⟩ := U
    obtain ⟨⟨t, g⟩, hg⟩ := T
    obtain rfl : opposite s = t := congrArg EnhancedState.state hU
    have hl : ∀ C, (!f C) = Function.update g (D.mirror.circleOf (opposite s) p) true
        (circle D s C) := fun C =>
      (dual_label ⟨s, f⟩ C).symm.trans
        (congrFun (eq_of_heq (EnhancedState.mk.inj hU).2) (circle D s C))
    refine ⟨⟨⟨s, f⟩, ?_⟩, Subtype.ext (congrArg (EnhancedState.mk (opposite s)) (funext fun C => ?_))⟩
    · have := hl (D.circleOf s p)
      rw [circle_circleOf, Function.update_self] at this
      exact Bool.not_inj this
    · obtain ⟨B, rfl⟩ := (circle D s).surjective C
      show (if circle D s B = D.mirror.circleOf (opposite s) p then false
        else !f ((circle D s).symm (circle D s B))) = g (circle D s B)
      by_cases hB : circle D s B = D.mirror.circleOf (opposite s) p
      · rw [if_pos hB, hB]
        exact Eq.symm hg
      · rw [if_neg hB, Equiv.symm_apply_apply, hl, Function.update_of_ne hB]

/-- The duality of the reduced complexes. Up to a sign for every state, the coefficient of the
reduced dual of `x` in the differential of the reduced dual of `y` is the coefficient of `y` in the
differential of `x`. -/
theorem reducedIncidence_reducedDual (D : PD) (p : D.Edge) :
    ∃ ε : D.State → ℤ, (∀ s, ε s * ε s = 1) ∧ ∀ x y : ReducedState D p,
      reducedIncidence D.mirror p (reducedDual y) (reducedDual x) =
        ε x.1.state * ε y.1.state * reducedIncidence D p x y := by
  obtain ⟨ε, hε, h⟩ := differentialCoeff_dual D
  refine ⟨ε, hε, fun x y => ?_⟩
  show differentialCoeff D.mirror (reducedDual x).1 (reducedDual y).1 = _
  rw [reducedDual_eq, reducedDual_eq, h]
  refine congrArg (ε x.1.state * ε y.1.state * ·) ?_
  show incidence D (relabel x) (relabel y) = incidence D x.1 y.1
  rw [incidence_eq_planarCube D.isPlanar, incidence_eq_planarCube D.isPlanar]
  exact PlanarCube.incidence_update_marked D.isPlanar p ⟨x.1.state, x.1.label⟩
    ⟨y.1.state, y.1.label⟩ x.2 y.2

/-! ### Values -/

/-- Value. On the round circle the dual state exchanges the two labels. -/
theorem dual_round (b : Bool) (C : unknot.mirror.Circle (dual (round b)).state) :
    (dual (round b)).label C = !b :=
  rfl

/-- Value. The reduced dual state of the round circle keeps the label `1` of the marked circle, so
it is not the dual state. -/
theorem reducedDual_round (p : unknot.Edge) (h : (round false).label
      (unknot.circleOf (round false).state p) = false) :
    (∀ C, (reducedDual (p := p) ⟨round false, h⟩).1.label C = false) ∧
      (reducedDual (p := p) ⟨round false, h⟩).1 ≠ dual (round false) := by
  have key : ∀ C, (reducedDual (p := p) ⟨round false, h⟩).1.label C = false := fun C => by
    refine if_pos ?_
    have : Subsingleton (unknot.mirror.Circle (opposite (round false).state)) :=
      ⟨by rintro (⟨⟨c, -⟩, -⟩ | a) (⟨⟨d, -⟩, -⟩ | b) <;> first
        | exact c.elim0 | exact d.elim0 | exact congrArg Sum.inr (Subsingleton.elim (α := Fin 1) a b)⟩
    exact Subsingleton.elim _ _
  refine ⟨key, fun e => ?_⟩
  have h1 := (reducedDual (p := p) ⟨round false, h⟩).2
  rw [e] at h1
  exact Bool.false_ne_true h1.symm

/-- Value. For two disjoint circles labelled `1` the reduced dual state keeps the label of the
marked circle and exchanges that of the other one. -/
theorem reducedDual_twoRound :
    (reducedDual twoRound).1.label (Sum.inr (0 : Fin 2)) = false ∧
      (reducedDual twoRound).1.label (Sum.inr (1 : Fin 2)) = true := by
  decide

/-- Value. The state of the right-handed trefoil with three `0`-smoothings and the state of its
mirror image with three `1`-smoothings have two circles each. -/
theorem card_circle_trefoil :
    Fintype.card (Example.trefoilRight.Circle fun _ => false) = 2 ∧
      Fintype.card (Example.trefoilRight.mirror.Circle fun _ => true) = 2 := by
  have h : Fintype.card (Example.trefoilRight.Circle fun _ => false) = 2 := by decide
  exact ⟨h, (Fintype.card_congr (circle Example.trefoilRight fun _ => false)).symm.trans h⟩

end MirrorStateSanity

end Published2.MirrorState
