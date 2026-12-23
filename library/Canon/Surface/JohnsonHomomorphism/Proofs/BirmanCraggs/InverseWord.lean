/-
The residue of the inverse of a spin word.
-/
import Canon.Other.Proofs.Lemmas.LinearAlgebra.SignatureDual
import Canon.Surface.JohnsonHomomorphism.Proofs.BirmanCraggs.SpinWord

/-!
# The inverse of a spin word

The word read backwards with the signs changed gives the inverse element.  Its linking matrix is
that of the word, negated and renumbered, for the Seifert form `-Sᵀ`, which has the same skew part
and the same parities on the diagonal; so the residue stays.

## Main results

* `spinValues_inv`: the inverse of a value acting trivially on homology has the same residue.
-/

open Matrix
open Surface.Johnson (wordStabilizer)

noncomputable section

namespace StableMappingClass.BirmanCraggs

open StableMappingClass.Torelli (HandleFree)

variable {g : ℕ} [NeZero g]

/-- The word read backwards with the opposite signs. -/
def invWord (w : List (MulAut (HandleFree g) × ℤˣ)) : List (MulAut (HandleFree g) × ℤˣ) :=
  (w.map fun l => (l.1, -l.2)).reverse

/-- The inverse word gives the inverse element. -/
theorem wordAut_invWord (w : List (MulAut (HandleFree g) × ℤˣ)) :
    wordAut (invWord w) = (wordAut w)⁻¹ := by
  have h : ∀ l : MulAut (HandleFree g) × ℤˣ, letterAut (l.1, -l.2) = (letterAut l)⁻¹ := fun l => by
    simp [letterAut, Units.val_neg, _root_.zpow_neg, mul_assoc]
  induction w with
  | nil => simp [invWord, wordAut]
  | cons l w ih =>
    rw [show invWord (l :: w) = invWord w ++ [(l.1, -l.2)] by simp [invWord], wordAut_append, ih,
      show l :: w = [l] ++ w from rfl, wordAut_append, _root_.mul_inv_rev]
    simp [wordAut, h]

/-- The inverse word is a spin word. -/
theorem IsSpinWord.invWord {S : Matrix (Idx g) (Idx g) ℤ} {w : List (MulAut (HandleFree g) × ℤˣ)}
    (h : IsSpinWord S w) : IsSpinWord S (invWord w) := fun l hl => by
  obtain ⟨l', hl', rfl⟩ := List.mem_map.1 (List.mem_reverse.1 hl)
  exact h l' hl'

/-- **The inverse of a value acting trivially has the same residue.** -/
theorem spinValues_inv {S : Matrix (Idx g) (Idx g) ℤ} (hS : IsSeifertForm S)
    {x : MulAut (HandleFree g)} {c : ZMod 2} (hx : (x, c) ∈ spinValues S)
    (hx1 : actMatrix g x = 1) : (x⁻¹, c) ∈ spinValues S := by
  obtain ⟨w, hw, hwx, hwc⟩ := hx
  dsimp only at hwx hwc
  refine ⟨invWord w, hw.invWord, by rw [wordAut_invWord, hwx], ?_⟩
  dsimp only
  rw [← hwc]
  have hl : (invWord w).length = w.length := by simp [invWord]
  set r : Fin (invWord w).length ≃ Fin w.length := (finCongr hl).trans Fin.revPerm
  set C := classMatrix (invWord w)
  set ε := signs (invWord w)
  have hget : ∀ i, (invWord w)[i] = (w[r i].1, -w[r i].2) := fun i => by
    have hv : (r i : ℕ) = w.length - 1 - i := by
      simp [r, Fin.val_rev, Nat.sub_sub, Nat.add_comm 1 (i : ℕ)]
    simp only [Fin.getElem_fin, hv]
    rw [List.getElem_of_eq (show invWord w = (w.map fun l => (l.1, -l.2)).reverse from rfl)]
    simp [List.getElem_reverse]
  have hC : ∀ y i, C y i = classMatrix w y (r i) := fun y i => by
    show classOf (invWord w)[i].1 y = _
    rw [hget]; rfl
  have hε : ∀ i, ε i = -signs w (r i) := fun i => by
    show (invWord w)[i].2 = _
    rw [hget]; rfl
  have hr : ∀ {i j}, r i < r j ↔ j < i := fun {i j} => by
    simp only [r, Equiv.trans_apply, Fin.revPerm_apply, Fin.rev_lt_rev]
    exact Iff.rfl
  have hc : IsClosedWord S C ε := isClosedWord_of_actMatrix hS (fun l h => (hw.invWord l h).1) <| by
    rw [wordAut_invWord, hwx]
    simpa [hx1] using (map_mul (actMatrix g) x x⁻¹).symm
  let : LinearOrder (Idx g) := LinearOrder.lift' finSumFinEquiv finSumFinEquiv.injective
  have h := hc.signature_eq_of_seifert (S' := -Sᵀ)
    (by rw [transpose_neg, transpose_transpose]; abel) fun a => ⟨-S a a, by simp; ring⟩
  rw [residue, residue, wordResidue, wordResidue, ← h,
    show wordMatrix (-Sᵀ) C ε = (-wordMatrix S (classMatrix w) (signs w)).submatrix r r from ?_,
    Canon.IntegralForm.signature_submatrix_equiv,
    Canon.IntegralForm.signature_eq_neg_of_signs (B := wordMatrix S (classMatrix w) (signs w)) 1
      fun i j => by simp,
    Int.neg_ediv_of_dvd (Canon.IntegralForm.eight_dvd_signature (isEven_wordMatrix _ _ _ hw.odd)
      (isClosedWord_of_actMatrix hS (fun l h => (hw l h).1) (hwx ▸ hx1)).isUnit_det),
    Int.cast_neg, ZMod.neg_eq_self_mod_two]
  have e : ∀ i j, (Cᵀ * Sᵀ * C) i j =
      ((classMatrix w)ᵀ * S * classMatrix w) (r j) (r i) := fun i j => by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, hC, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  ext i j
  simp only [wordMatrix, Matrix.of_apply, submatrix_apply, Matrix.neg_apply, Matrix.mul_neg,
    Matrix.neg_mul, e, hε, hr]
  rcases lt_trichotomy i j with h' | h' | h'
  · simp [h', h'.not_gt]
  · subst h'; simp; ring
  · simp [h', h'.not_gt]

end StableMappingClass.BirmanCraggs
