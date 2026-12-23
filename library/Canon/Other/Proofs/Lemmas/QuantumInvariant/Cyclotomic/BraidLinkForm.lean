import Canon.Other.Proofs.Knot.LinkingNumber.DiagramMatrix
import Canon.Other.Proofs.Lemmas.QuantumInvariant.Cyclotomic.BraidTermSplit
import Canon.Other.Proofs.Lemmas.QuantumInvariant.RankOneBridge.Sign

/-!
# The quadratic form of a braid word and the linking matrix of its closure

With the positions at the top coloured by the components of the closure, twice the quadratic form
of the signs of the crossings is the form of the doubled linking matrix of the closed-up diagram.

## Main results

* `Canon.BraidWord.two_mul_linkForm`
* `Canon.BraidWord.linkForm_eq_zero`
-/

noncomputable section

open Finset

namespace Canon.BraidWord

open BraidGroup MelvinMorton RankOneBridge

variable {m : ℕ}

/-- The quadratic form as a sum over the crossings. -/
theorem linkForm_eq_sum {C : Type*} : ∀ (w : BraidWord m) (c : Fin m → C) (X : C → ℤ),
    linkForm w c X = ∑ i : Fin w.length, letterSign (w.get i) *
      (X (c (topOf w i (upperPos (w.get i)))) * X (c (topOf w i (lowerPos (w.get i)))))
  | [], c, X => by simp [linkForm]
  | l :: w, c, X => by
    rw [linkForm, linkForm_eq_sum w]
    refine Eq.trans ?_ (Fin.sum_univ_succ _).symm
    refine congrArg₂ (· + ·) (by simp [topOf]) (sum_congr rfl fun i _ => ?_)
    simp only [topOf, List.get_cons_succ', Fin.val_succ, List.take_succ_cons,
      toPerm_ofWord_cons_apply, Function.comp_apply]

variable {w : BraidWord m} (hw : ∀ p, IsTouched w p)

/-- Twice the quadratic form is the form of the doubled linking matrix of the closure. -/
theorem two_mul_linkForm (X : w.closureDiagram.Component → ℤ) :
    2 * linkForm w (axisComponent hw) X =
      ∑ x, ∑ y, w.closureDiagram.doubledLinkingMatrix x y * (X x * X y) := by
  classical
  have hpos : ∀ i : Fin w.length, visitPos w (i, true) = upperPos (w.get i) ∧
      visitPos w (i, false) = lowerPos (w.get i) := fun i => by
    unfold visitPos upperPos lowerPos
    cases (w.get i).2 <;> simp
  have hcomp : ∀ i : Fin w.length,
      w.closureDiagram.componentAt (i, true) = axisComponent hw (topOf w i (upperPos (w.get i))) ∧
      w.closureDiagram.componentAt (i, false) =
        axisComponent hw (topOf w i (lowerPos (w.get i))) := fun i =>
    ⟨(componentAt_eq_axisComponent hw (i, true)).trans (by rw [visitTop, (hpos i).1]),
      (componentAt_eq_axisComponent hw (i, false)).trans (by rw [visitTop, (hpos i).2])⟩
  simp only [linkForm_eq_sum, LinkDiagram.doubledLinkingMatrix, mul_sum, sum_mul, mul_add,
    add_mul, mul_ite, mul_one, mul_zero, ite_mul, zero_mul]
  rw [sum_comm_cycle]
  refine sum_congr rfl fun i _ => ?_
  simp only [sum_add_distrib, ite_and, sum_ite_eq, sum_ite_irrel, sum_const_zero, mem_univ, if_true,
    (hcomp i).1, (hcomp i).2]
  rw [show w.closureDiagram.sign i = letterSign (w.get i) from rfl]
  ring

/-- With linking numbers and self-writhes zero the quadratic form vanishes. -/
theorem linkForm_eq_zero (h : w.closureDiagram.doubledLinkingMatrix = 0)
    (X : w.closureDiagram.Component → ℤ) : linkForm w (axisComponent hw) X = 0 := by
  have h2 := two_mul_linkForm hw X
  simp only [h, Matrix.zero_apply, zero_mul, sum_const_zero] at h2
  omega

end Canon.BraidWord

end
