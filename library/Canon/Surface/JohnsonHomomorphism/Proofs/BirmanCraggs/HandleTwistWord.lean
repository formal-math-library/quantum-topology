/-
The residue of the twist round a handle on which the quadratic function is odd.
-/
import Canon.Lemmas.StableMappingClass.Johnson.TauValues
import Canon.Lemmas.StableMappingClass.Twists.SeedWords
import Canon.Other.Proofs.Lemmas.LinearAlgebra.EvenUnimodular
import Canon.Surface.JohnsonHomomorphism.Proofs.BirmanCraggs.SpinWord

/-!
# The twist round a handle of Arf invariant one

The separating twist round the first handle is the sixth power of the two twists of the handle.
When the quadratic function is one on both curves this is a spin word, whose linking matrix is an
explicit matrix of twelve rows of signature minus eight, by an integral diagonalisation.

## Main results

* `signature_eq_sum_sign`: the signature from an integral diagonalisation.
* `spinValues_sepTwist_one`: the twist has residue one.
-/

open Matrix
open Surface.Johnson (wordStabilizer expo)

noncomputable section

namespace StableMappingClass.BirmanCraggs

open StableMappingClass.Torelli (HandleFree)

/-- The signature of an integral matrix which an integral matrix makes diagonal, without zero on
the diagonal. -/
theorem signature_eq_sum_sign {n : Type*} [Fintype n] [DecidableEq n] {A P : Matrix n n ℤ}
    {d : n → ℤ} (h : Pᵀ * A * P = diagonal d) (hd : ∀ i, d i ≠ 0) :
    Canon.IntegralForm.signature A = ∑ i, Int.sign (d i) := by
  have hP : P.det ≠ 0 := fun h0 => by
    have := congrArg Matrix.det h
    rw [det_mul, det_mul, h0, mul_zero, det_diagonal] at this
    exact Finset.prod_ne_zero_iff.2 (fun i _ => hd i) this.symm
  set R := P.map (Int.cast : ℤ → ℝ)
  have hR : IsUnit R.det := by
    rw [← Int.cast_det]
    exact isUnit_iff_ne_zero.2 (Int.cast_ne_zero.2 hP)
  have heq : (Canon.IntegralForm.realForm (diagonal d)).Equivalent
      (Canon.IntegralForm.realForm A) :=
    ⟨⟨Matrix.toLin'OfInv (nonsing_inv_mul R hR) (mul_nonsing_inv R hR), fun x => by
      simp only [Canon.IntegralForm.realForm_eq_dotProduct]
      show R *ᵥ x ⬝ᵥ A.map (Int.cast : ℤ → ℝ) *ᵥ (R *ᵥ x) = x ⬝ᵥ (diagonal d).map _ *ᵥ x
      rw [← h, Canon.map_intCast_mul, Canon.map_intCast_mul, transpose_map, ← mulVec_mulVec,
        ← mulVec_mulVec, dotProduct_mulVec x, vecMul_transpose]⟩⟩
  rw [Canon.IntegralForm.signature, ← heq.sigPos_eq, ← heq.sigNeg_eq]
  have hw : Canon.IntegralForm.realForm (diagonal d) =
      QuadraticMap.weightedSumSquares ℝ fun i => (d i : ℝ) := by
    ext x
    simp [Canon.IntegralForm.realForm, Matrix.toQuadraticForm', Matrix.toLinearMap₂'_apply,
      diagonal_apply, QuadraticMap.weightedSumSquares_apply, mul_comm, mul_assoc]
  rw [hw, QuadraticForm.sigPos_weightedSumSquares, QuadraticForm.sigNeg_weightedSumSquares]
  simp only [Int.cast_pos, Int.cast_lt_zero, Set.ncard_eq_toFinset_card', Set.toFinset_ofPred]
  rw [Finset.natCast_card_filter, Finset.natCast_card_filter, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases (hd i).lt_or_gt with hi | hi
  · simp [hi, hi.not_gt, Int.sign_eq_neg_one_of_neg hi]
  · simp [hi, hi.not_gt, Int.sign_eq_one_of_pos hi]

/-- The linking matrix of the sixth power of the two twists of an odd handle. -/
def handleMatrix : Matrix (Fin 12) (Fin 12) ℤ := Matrix.of fun i j =>
  if i = j then 0 else if Even (min i.val j.val) ∧ Odd (max i.val j.val) then 0 else 1

/-- The matrix which makes the linking matrix diagonal. -/
def handleDiagonaliser : Matrix (Fin 12) (Fin 12) ℤ :=
  !![1, -1, -1, -1, 0, 2, 1, 1, 1, 1, 2, 0;
    0, 2, 2, 0, -1, -1, -2, 0, -1, 1, -1, 1;
    1, -1, -1, 1, -1, 1, -1, 1, 0, 2, 1, 1;
    0, 0, 1, -1, 0, -2, -1, -1, -1, -1, -2, 0;
    0, 0, 0, 0, 1, -1, -2, 0, -1, 1, -1, 1;
    0, 0, 0, 0, 0, 2, 1, -1, 0, -2, -1, -1;
    0, 0, 0, 0, 0, 0, 3, -1, -1, -1, -2, 0;
    0, 0, 0, 0, 0, 0, 0, 2, 1, -1, 1, -1;
    0, 0, 0, 0, 0, 0, 0, 0, 2, -2, -1, -1;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 2, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, -1;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2]

/-- The diagonal form of the linking matrix. -/
theorem handleDiagonaliser_spec :
    handleDiagonaliserᵀ * handleMatrix * handleDiagonaliser =
      diagonal ![2, -2, 2, -2, -2, -6, -12, -4, -4, -12, -6, -2] := by
  decide +kernel

/-- The signature of the linking matrix is minus eight. -/
theorem signature_handleMatrix : Canon.IntegralForm.signature handleMatrix = -8 := by
  rw [signature_eq_sum_sign handleDiagonaliser_spec (by decide)]
  decide

variable {g : ℕ} [NeZero g]

/-- The conjugator which carries `a 0` to the curve of class `b 0`. -/
def toHandleTwist (g : ℕ) : wordStabilizer g := Twists.chainTwist g 0 * Twists.handleTwist g 0

/-- The twist of the handle is a conjugate of the first twist. -/
theorem handleTwist_zero_eq_conj :
    Twists.handleTwist g 0 = toHandleTwist g * Twists.chainTwist g 0 * (toHandleTwist g)⁻¹ := by
  refine Twists.eq_conj_of_braid (Torelli.ext_handles fun i _ => ?_)
  simp only [Subgroup.coe_mul, MulAut.mul_apply]
  obtain ⟨hA, hB⟩ := Twists.handleTwist_aGen (g := g) (k := 0) (NeZero.pos g) i
  obtain ⟨hA', hB'⟩ := Twists.chainTwist_zero_aGen (g := g) (NeZero.pos g) i
  have h0 := Twists.handleTwist_aGen (g := g) (k := 0) (NeZero.pos g) 0
  have h0' := Twists.chainTwist_zero_aGen (g := g) (NeZero.pos g) 0
  rcases eq_or_ne i 0 with rfl | hi
  · simp [h0.1, h0.2, h0'.1, h0'.2, mul_assoc]
  · rw [if_neg hi] at hA hB'
    simp [hA, hB, hA', hB']

/-- The class of the curve of the twist of the handle. -/
theorem classOf_toHandleTwist :
    classOf (toHandleTwist g : MulAut (HandleFree g)) = Pi.single (.inr 0) 1 := by
  ext x
  rw [classOf, baseClass, Matrix.mulVec_single_one, Matrix.col_apply, actMatrix_apply]
  have h0 := Twists.handleTwist_aGen (g := g) (k := 0) (NeZero.pos g) 0
  have h0' := Twists.chainTwist_zero_aGen (g := g) (NeZero.pos g) 0
  have ea : FreeGroup.of (Sum.inl (0 : Fin g)) = Torelli.handleA g 0 := by
    rw [Torelli.handleA, dif_pos (NeZero.pos g)]; rfl
  have eb : Torelli.handleB g 0 = FreeGroup.of (Sum.inr (0 : Fin g)) := by
    rw [Torelli.handleB, dif_pos (NeZero.pos g)]; rfl
  rw [toHandleTwist, Subgroup.coe_mul, MulAut.mul_apply, ea, h0.1, if_pos rfl, map_mul, h0'.1,
    h0'.2, if_pos rfl, ← ea, eb]
  simp [Pi.single_apply, Finsupp.single_apply, eq_comm]

/-- **An odd handle.**  The twist round the first handle has residue one when the quadratic
function is one on both its curves. -/
theorem spinValues_sepTwist_one {S : Matrix (Idx g) (Idx g) ℤ} (hS : IsSeifertForm S)
    (ha : qval S (Pi.single (.inl 0) 1) = 1) (hb : qval S (Pi.single (.inr 0) 1) = 1)
    (hg : 1 ≤ g) :
    ((Torelli.sepTwist 0 1 hg).1, (1 : ZMod 2)) ∈ spinValues S := by
  set k : MulAut (HandleFree g) := (toHandleTwist g).1
  set w : List (MulAut (HandleFree g) × ℤˣ) :=
    [(k, 1), (1, 1), (k, 1), (1, 1), (k, 1), (1, 1), (k, 1),
    (1, 1), (k, 1), (1, 1), (k, 1), (1, 1)]
  have h1 : classOf (1 : MulAut (HandleFree g)) = Pi.single (.inl 0) 1 := by
    rw [classOf, map_one, one_mulVec, baseClass]
  have hw : IsSpinWord S w := by
    intro l hl
    simp only [w, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first
      | exact ⟨(toHandleTwist g).2, by rw [classOf_toHandleTwist]; exact hb⟩
      | exact ⟨one_mem _, by rw [h1]; exact ha⟩
  have hH : letterAut (k, 1) = (Twists.handleTwist g 0).1 := by
    rw [handleTwist_zero_eq_conj]
    simp [letterAut, k, baseTwist]
  have hwa : wordAut w = (Torelli.sepTwist 0 1 hg).1 := by
    rw [Twists.sepTwist_zero_one_eq hg]
    simp [w, wordAut, hH, show letterAut (1, 1) = (Twists.chainTwist g 0).1 by
      simp [letterAut, baseTwist], pow_succ, mul_assoc]
  refine ⟨w, hw, hwa, ?_⟩
  set S' : Matrix (Idx g) (Idx g) ℤ := Matrix.fromBlocks 0 1 0 0 +
    diagonal fun x => if x = .inl 0 ∨ x = .inr 0 then 1 else S x x
  let : LinearOrder (Idx g) := LinearOrder.lift' finSumFinEquiv finSumFinEquiv.injective
  have hc := isClosedWord_of_actMatrix hS (fun l hl => (hw l hl).1) (w := w) <| by
    rw [hwa]; exact actMatrix_eq_one (Johnson.sepTwist_mem_wordTorelli 0 1 hg)
  have hsig := hc.signature_eq_of_seifert (S' := S') (by
    rw [hS, transpose_add, diagonal_transpose, add_sub_add_right_eq_sub]
    simp [Matrix.J, Matrix.fromBlocks_transpose, sub_eq_add_neg, Matrix.fromBlocks_neg,
      Matrix.fromBlocks_add]) fun a => by
      have hodd : ∀ x : Idx g, qval S (Pi.single x 1) = 1 → (2 : ℤ) ∣ 1 - S x x := fun x hx => by
        have : ((S x x : ℤ) : ZMod 2) = 1 := by simpa [qval] using hx
        rw [ZMod.intCast_eq_one_iff_odd] at this
        obtain ⟨t, ht⟩ := this
        exact ⟨-t, by omega⟩
      rcases a with i | i <;> rcases eq_or_ne i 0 with rfl | hi <;>
        simp [S', *]
  have hm : wordMatrix S' (classMatrix w) (signs w) = handleMatrix := by
    ext i j
    have hcl : ∀ a : Fin w.length, (fun x => classMatrix w x a) =
        Pi.single (if Even a.val then (.inr 0 : Idx g) else .inl 0) 1 := fun a => by
      show classOf w[a].1 = _
      fin_cases a <;> simp [w, k, classOf_toHandleTwist, h1, Nat.even_iff]
    have e : ∀ (a b : Fin w.length), ((classMatrix w)ᵀ * S' * classMatrix w) a b =
        if Even a.val ∧ Odd b.val then 0 else 1 := fun a b => by
      rw [Matrix.mul_assoc, Matrix.mul_apply]
      show (fun x => classMatrix w x a) ⬝ᵥ S' *ᵥ (fun x => classMatrix w x b) = _
      rw [hcl, hcl]
      rcases Nat.even_or_odd a.val with ha | ha <;> rcases Nat.even_or_odd b.val with hb | hb <;>
        simp [S', ha, hb, Nat.not_even_iff_odd.2, Nat.not_odd_iff_even.2]
    have hs : ∀ a : Fin w.length, signs w a = 1 := fun a => by fin_cases a <;> rfl
    rcases lt_trichotomy i j with h | h | h
    · simp [wordMatrix, handleMatrix, h, h.ne, e, min_eq_left (Fin.le_def.1 h.le),
        max_eq_right (Fin.le_def.1 h.le)]
    · subst h
      simp [wordMatrix, handleMatrix, e, hs, ← Nat.not_even_iff_odd]
    · simp [wordMatrix, handleMatrix, h, h.not_gt, h.ne', e, min_eq_right (Fin.le_def.1 h.le),
        max_eq_left (Fin.le_def.1 h.le)]
  rw [residue, wordResidue, ← hsig, hm, signature_handleMatrix]
  rfl

end StableMappingClass.BirmanCraggs
