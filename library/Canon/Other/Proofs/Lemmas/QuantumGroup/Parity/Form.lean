import Canon.Other.Proofs.QuantumGroup.CartanDatum
import Mathlib.Algebra.Ring.NegOnePow
import Mathlib.Data.Fintype.EquivFin

/-!
# A bilinear form halving the form of the root lattice modulo two

The form of the root lattice is even, so it is congruent modulo two to the sum of a bilinear form
and its transpose: the part above the diagonal in any order of the simple roots. The signs
`(-1) ^ parityForm` make the change `v ↦ -v` of the quantum parameter an isomorphism on modules
whose weights lie in the root lattice.

## Main definitions

* `Canon.CartanDatum.parityForm`: this bilinear form.

## Main statements

* `Canon.CartanDatum.negOnePow_parityForm_flip`: the congruence, as an equation between signs.
-/

noncomputable section

open Finsupp

namespace Canon.CartanDatum

variable {I : Type*} [Fintype I] (D : CartanDatum I)

/-- The part above the diagonal of the form of the root lattice, in some order of the simple
roots. -/
def parityForm : (I →₀ ℤ) →ₗ[ℤ] (I →₀ ℤ) →ₗ[ℤ] ℤ :=
  linearCombination ℤ fun i => linearCombination ℤ fun j =>
    if Fintype.equivFin I i < Fintype.equivFin I j then D.dot i j else 0

lemma parityForm_single (i j : I) (m n : ℤ) :
    D.parityForm (single i m) (single j n) =
      m * (n * if Fintype.equivFin I i < Fintype.equivFin I j then D.dot i j else 0) := by
  simp [parityForm, linearCombination_single]

/-- The form and the two parity forms sum to an even number. -/
lemma even_form_add_parityForm (x y : I →₀ ℤ) :
    Even (D.form x y + (D.parityForm x y + D.parityForm y x)) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb =>
    simpa [map_add, add_add_add_comm] using ha.add hb
  | single i m =>
    induction y using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb =>
      simpa [map_add, add_add_add_comm] using ha.add hb
    | single j n =>
      rw [D.form_single, D.parityForm_single, D.parityForm_single]
      rcases lt_trichotomy (Fintype.equivFin I i) (Fintype.equivFin I j) with h | h | h
      · rw [if_pos h, if_neg h.not_gt]
        exact ⟨m * (n * D.dot i j), by ring⟩
      · obtain rfl := (Fintype.equivFin I).injective h
        rw [if_neg (lt_irrefl _), D.dot_self]
        exact ⟨m * (n * D.d i), by ring⟩
      · rw [if_neg h.not_gt, if_pos h, D.dot_comm j i]
        exact ⟨m * (n * D.dot i j), by ring⟩

/-- The sign of the form is the product of the signs of the parity form in both orders. -/
lemma negOnePow_parityForm_flip (x y : I →₀ ℤ) :
    (D.form x y).negOnePow = (D.parityForm x y).negOnePow * (D.parityForm y x).negOnePow := by
  rw [← Int.negOnePow_add, Int.negOnePow_eq_iff]
  have h := (D.even_form_add_parityForm x y).sub (even_two_mul (D.parityForm x y +
    D.parityForm y x))
  rwa [show D.form x y + (D.parityForm x y + D.parityForm y x) -
      2 * (D.parityForm x y + D.parityForm y x) =
        D.form x y - (D.parityForm x y + D.parityForm y x) by ring] at h

end Canon.CartanDatum

end
