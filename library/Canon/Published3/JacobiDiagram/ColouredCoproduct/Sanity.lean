import Canon.Jacobi.ChordSubstitution
import Canon.Jacobi.Coproduct
import Canon.Jacobi.GaussianIntegral
import Canon.Lemmas.Jacobi.Forest.SplitSumStack
import Canon.Lemmas.Jacobi.SplitSumValues
import Canon.Published3.JacobiDiagram.ColouredCoproduct
import Mathlib.RingTheory.TensorProduct.Basic

/-!
# Tests of the coproduct of coloured open Jacobi diagrams

A connected diagram goes to the left or to the right; the coproduct of a disjoint union is the
product of the coproducts, so two struts of different colours have four terms. The coproduct is
symmetric, and on the diagrams all of whose legs have one colour it is the coproduct of the space
of open diagrams without colours.
-/

noncomputable section

namespace Published3

namespace ColouredCoproductSanity

open _root_.Jacobi TangleSpace TangleDiagram TensorProduct JacobiDiagram

variable (k : Type*) [CommRing k] (p : ℕ)

/-- The value on the class of a diagram, as a split sum. -/
theorem colouredCoproduct_of (D : TangleDiagram (Colour p)) :
    colouredCoproduct k p (of k _ D) =
      splitSum (TensorProduct.mk k (TangleSpace k (colourKinds p))
        (TangleSpace k (colourKinds p))) D :=
  lift_of _ _ _ _ _ _ D

/-- The coproduct of the unit, the class of the empty diagram. -/
theorem colouredCoproduct_one : colouredCoproduct k p 1 = 1 ⊗ₜ[k] 1 := by
  rw [show (1 : TangleSpace k (colourKinds p)) = of k _ (empty _) from rfl, colouredCoproduct_of,
    splitSum_empty]
  rfl

/-- A connected diagram is primitive. -/
theorem colouredCoproduct_of_connected (D : TangleDiagram (Colour p)) (hD : D.graph.Connected) :
    colouredCoproduct k p (of k _ D) = of k _ D ⊗ₜ[k] 1 + 1 ⊗ₜ[k] of k _ D := by
  rw [colouredCoproduct_of, splitSum_of_connected _ D hD]
  rfl

/-- The coproduct of a disjoint union is the product of the coproducts. -/
theorem colouredCoproduct_mul (x y : TangleSpace k (colourKinds p)) :
    colouredCoproduct k p (x * y) = colouredCoproduct k p x * colouredCoproduct k p y := by
  induction x using TangleSpace.induction_on with
  | h0 => rw [zero_mul, map_zero, zero_mul]
  | hof D =>
    induction y using TangleSpace.induction_on with
    | h0 => rw [mul_zero, map_zero, mul_zero]
    | hof E =>
      have hm : ∀ A B : TangleDiagram (Colour p),
          of k (colourKinds p) A * of k (colourKinds p) B = of k (colourKinds p) (stack A B) :=
        fun A B => stack_of_of k _ _ A B
      rw [hm, colouredCoproduct_of, colouredCoproduct_of, colouredCoproduct_of, splitSum_stack]
      simp only [splitSum, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun e _ => ?_
      by_cases h : D.IsNodeColoring c ∧ E.IsNodeColoring e
      · rw [dif_pos h, dif_pos h.1, dif_pos h.2, TensorProduct.mk_apply, TensorProduct.mk_apply,
          TensorProduct.mk_apply, Algebra.TensorProduct.tmul_mul_tmul, hm, hm]
      · rw [dif_neg h]
        rcases not_and_or.mp h with h | h <;> rw [dif_neg h] <;> simp
    | hadd a b ha hb => rw [mul_add, map_add, ha, hb, map_add, mul_add]
    | hsmul r a ha => rw [mul_smul_comm, map_smul, ha, map_smul, mul_smul_comm]
  | hadd a b ha hb => rw [add_mul, map_add, ha, hb, map_add, add_mul]
  | hsmul r a ha => rw [smul_mul_assoc, map_smul, ha, map_smul, smul_mul_assoc]

/-- Exchanging the two factors of the tensor square does not change the coproduct. -/
theorem comm_colouredCoproduct (x : TangleSpace k (colourKinds p)) :
    TensorProduct.comm k _ _ (colouredCoproduct k p x) = colouredCoproduct k p x := by
  induction x using TangleSpace.induction_on with
  | h0 => rw [map_zero, map_zero]
  | hof D =>
    rw [colouredCoproduct_of]
    conv_rhs => rw [← splitSum_flip]
    unfold splitSum
    rw [map_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    by_cases hc : D.IsNodeColoring c
    · rw [dif_pos hc, dif_pos hc]
      rfl
    · rw [dif_neg hc, dif_neg hc, map_zero]
  | hadd a b ha hb => rw [map_add, map_add, ha, hb]
  | hsmul r a ha => rw [map_smul, map_smul, ha]

/-- A strut is primitive, whatever the colours of its ends. -/
theorem colouredCoproduct_colouredStrut (x y : Colour p) :
    colouredCoproduct k p (colouredStrut k x y) =
      colouredStrut k x y ⊗ₜ[k] 1 + 1 ⊗ₜ[k] colouredStrut k x y := by
  refine colouredCoproduct_of_connected k p (SmallDiagram.strandChord x y) ?_
  refine ⟨⟨Sum.inr (0 : Fin 2)⟩, ?_⟩
  have h01 : SmallDiagram.chordGraph.Linked (Sum.inr (0 : Fin 2)) (Sum.inr (1 : Fin 2)) :=
    Diagram.linked_pair SmallDiagram.chordGraph (Sum.inr (0 : Fin 2))
  rintro (v | a) (w | b)
  · exact v.elim
  · exact v.elim
  · exact w.elim
  · fin_cases a <;> fin_cases b
    · exact Diagram.Linked.refl _ _
    · exact h01
    · exact h01.symm
    · exact Diagram.Linked.refl _ _

/-- Two struts with their ends at the colours `x`, `y` and at the colours `z`, `w`: the four ways
of sending the two components to the left or to the right. -/
theorem colouredCoproduct_strut_mul_strut (x y z w : Colour p) :
    colouredCoproduct k p (colouredStrut k x y * colouredStrut k z w) =
      (colouredStrut k x y * colouredStrut k z w) ⊗ₜ[k] 1 +
        colouredStrut k x y ⊗ₜ[k] colouredStrut k z w +
        colouredStrut k z w ⊗ₜ[k] colouredStrut k x y +
        1 ⊗ₜ[k] (colouredStrut k x y * colouredStrut k z w) := by
  rw [colouredCoproduct_mul, colouredCoproduct_colouredStrut, colouredCoproduct_colouredStrut,
    add_mul, mul_add, mul_add]
  simp only [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
  abel

/-- A part of a diagram without colours, with all its legs at the colour `i`, is the part of the
diagram with all its legs at the colour `i`. -/
theorem of_part_colourLegs (i : Colour p) (D : TangleDiagram Unit) (c : D.V ⊕ D.L → Fin 2)
    (hc : D.IsNodeColoring c) (hc' : (D.colourLegs i).IsNodeColoring c) (j : Fin 2) :
    of k (colourKinds p) ((D.colourLegs i).part c hc' j) =
      of k (colourKinds p) ((D.part c hc j).colourLegs i) := by
  refine of_iso (D := (D.part c hc j).colourLegs i) (E := (D.colourLegs i).part c hc' j)
    (Iso.of_pair (Equiv.refl _) (Equiv.refl _) (fun x => ?_) fun s => ?_)
  · have e : ∀ y, halfEdgeEquiv (Equiv.refl (D.part c hc j).V)
        (Equiv.refl (D.part c hc j).L) y = y := by
      rintro (⟨v, _⟩ | a) <;> rfl
    refine (congrArg ((D.colourLegs i).part c hc' j).graph.pair (e x)).trans ?_
    refine Eq.trans ?_ (e ((D.part c hc j).graph.pair x)).symm
    have hincl : ∀ y, D.partIncl (fun a => c a = j) y =
        (D.colourLegs i).partIncl (fun a => c a = j) y := by
      rintro (⟨v, _⟩ | a) <;> rfl
    apply (D.partIncl_injective fun a => c a = j)
    exact (hincl _).trans <|
      ((D.colourLegs i).partIncl_restrictGraph_pair (fun a => c a = j)
        (hc'.isPart j) x).trans <|
      (congrArg D.graph.pair (hincl x).symm).trans
        (D.partIncl_restrictGraph_pair (fun a => c a = j) (hc.isPart j) x).symm
  · refine SiteKind.SameLegs.of_eq _ ?_
    refine Eq.trans ?_ (List.map_id _).symm
    change List.filterMap _ (if s = i then D.legs () else []) =
      if s = i then List.filterMap _ (D.legs ()) else []
    split_ifs <;> rfl

/-- On the diagrams all of whose legs have the colour `i` the coproduct is that of the space of
open diagrams without colours. -/
theorem colouredCoproduct_atChord (K : Type*) [Field K] [CharZero K] (i : Colour p)
    (x : OpenSpace K) :
    colouredCoproduct K p (atChord K i x) =
      TensorProduct.map (atChord K i) (atChord K i) (OpenSpace.coproduct K x) := by
  induction x using TangleSpace.induction_on with
  | h0 => simp only [map_zero]
  | hof D =>
    have hval : ∀ E : TangleDiagram Unit,
        atChord K i (of K _ E) = of K (colourKinds p) (E.colourLegs i) :=
      fun E => lift_of _ _ _ _ _ _ E
    have hone : OpenSpace.coproduct K (of K _ D) =
        splitSum (TensorProduct.mk K (OpenSpace K) (OpenSpace K)) D := lift_of _ _ _ _ _ _ D
    rw [hval, colouredCoproduct_of, hone]
    unfold splitSum
    rw [map_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    by_cases hc : D.IsNodeColoring c
    · have hc' : (D.colourLegs i).IsNodeColoring c := hc
      rw [dif_pos hc, dif_pos hc', TensorProduct.mk_apply, TensorProduct.mk_apply,
        TensorProduct.map_tmul, hval, hval]
      exact congrArg₂ (· ⊗ₜ[K] ·) (of_part_colourLegs K p i D c hc hc' 0)
        (of_part_colourLegs K p i D c hc hc' 1)
    · rw [dif_neg hc, dif_neg (show ¬ (D.colourLegs i).IsNodeColoring c from hc), map_zero]
  | hadd a b ha hb => simp only [map_add, ha, hb]
  | hsmul r a ha => simp only [map_smul, ha]

end ColouredCoproductSanity

end Published3

end
