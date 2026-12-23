/-
Tests for the determinants of closed braids.
-/
import Canon.Burau.Alexander
import Canon.Lemmas.Burau.Rep
import Canon.Lemmas.Links3.Burau.ClosedBraid
import Canon.LinkPoly.ConwayPotential.Sanity
import Canon.Published3.Burau.ClosedBraid
import Mathlib.Tactic.FieldSimp

/-!
# Tests for the determinants of closed braids

* The potential of a closed braid is the Conway potential function of its closure diagram.
* Values of the potential: the unknot as the closure of one and of two strands, the two Hopf links,
  the right-handed trefoil, and the unlink, where it vanishes.
* For equal colours the minor is the Alexander polynomial of the closed braid up to a unit. It
  depends only on the braid of the word.
* Values of the minor: the Hopf link, and the chain of three rings, which singles out the middle
  one.
-/

namespace Published3.ClosedBraidTest

open Braid Braid.BraidGroup Diagram LinkPoly

variable {n : ℕ} {R : Type*} [CommRing R] {K : Type*} [Field K]

/-- Property. The components of the closure diagram label the strands at the top: the strand that
arrives at the upper left of a letter lies on the component of the dart there, likewise at the upper
right. With the variables of the components on the strands, the potential is the Conway potential
function of the closure diagram. -/
theorem closedBraidPotential_eq_conwayPotential (w : List (Fin (n + 1 - 1) × Bool)) :
    ∃ lab : Fin (n + 1) → (closureDiagram w).Component,
      (∀ p q, lab p = lab q ↔ (strandPerm w).SameCycle p q) ∧
      (∀ j : Fin w.length,
        lab ((strandPerm (w.take j))⁻¹ (Burau.lo (w.get j).1)) =
            (closureDiagram w).componentOf (j, 2) ∧
          lab ((strandPerm (w.take j))⁻¹ (Burau.hi (w.get j).1)) =
            (closureDiagram w).componentOf (j, 1)) ∧
      ∀ X : (closureDiagram w).Component → Kˣ,
        (X (lab (Fin.last n)) : K) - ((X (lab (Fin.last n)))⁻¹ : Kˣ) ≠ 0 →
          closedBraidPotential (X ∘ lab) w =
            conwayPotential (closureDiagram w) (closureOrientation w) X := by
  obtain ⟨lab, hsurj, hiff, h⟩ := ClosedBraid.exists_label w
  refine ⟨lab, hiff, h, fun X hX => ?_⟩
  obtain ⟨hT, hx⟩ := ClosedBraid.isColouring hiff h X
  obtain ⟨b₀, hb₀⟩ : ∃ b, Sum.elim (closureDiagram w).componentOf
      (closureDiagram w).loopComponent b = lab (Fin.last n) := by
    obtain ⟨d, hd⟩ | ⟨l, hl⟩ :=
      (closureDiagram w).exists_eq_componentOf_or_loopComponent (lab (Fin.last n))
    exacts [⟨.inl d, hd.symm⟩, ⟨.inr l, hl.symm⟩]
  exact (ConwayPotentialSanity.conwayPotential_eq_of_forall b₀ (by rwa [hb₀])
    (ClosedBraid.hasFactor hsurj hT hx hX)).symm

/-- Value. The closure of one strand is the unknot. -/
theorem closedBraidPotential_strand (t : Fin (0 + 1) → Kˣ) :
    closedBraidPotential t [] = 1 / ((t 0 : K) - (t 0 : K)⁻¹) := by
  simp [closedBraidPotential, burauMinor, colouredBurau]

/-- The determinant of the coloured Burau matrix of a word on two strands, and its minor. -/
theorem burauMinor_two (c : Fin 2 → Rˣ) (w : List (Fin (1 + 1 - 1) × Bool)) :
    burauMinor c w = 1 - colouredBurau c w 0 0 := by
  simp [burauMinor]

/-- Value. The closure of a generator on two strands is the unknot. -/
theorem closedBraidPotential_generator (t : Kˣ) :
    closedBraidPotential ![t, t] [(0, true)] = 1 / ((t : K) - (t : K)⁻¹) := by
  have ht := t.ne_zero
  simp [closedBraidPotential, burauMinor_two, colouredBurau, colouredBurauBlock, Burau.blockMat,
    Burau.lo, Burau.hi, Matrix.det_fin_two]
  field_simp

/-- Value. The closure of the square of a generator is the Hopf link with linking number `1`, with
the potential `1`. -/
theorem closedBraidPotential_hopf (s t : Kˣ) (h : (t : K) - (t : K)⁻¹ ≠ 0) :
    closedBraidPotential ![s, t] [(0, true), (0, true)] = 1 := by
  have hs := s.ne_zero
  have ht := t.ne_zero
  simp [closedBraidPotential, burauMinor_two, colouredBurau, colouredBurauBlock, Burau.blockMat,
    Burau.lo, Burau.hi, Matrix.det_fin_two, adjSwap, Matrix.mul_apply, Fin.sum_univ_two]
  rw [div_eq_iff h]
  field_simp
  ring

/-- Value. The Hopf link with linking number `-1` has the potential `-1`. -/
theorem closedBraidPotential_negativeHopf (s t : Kˣ) (h : (t : K) - (t : K)⁻¹ ≠ 0) :
    closedBraidPotential ![s, t] [(0, false), (0, false)] = -1 := by
  have hs := s.ne_zero
  have ht := t.ne_zero
  simp [closedBraidPotential, burauMinor_two, colouredBurau, colouredBurauBlock, Burau.blockMat,
    Burau.lo, Burau.hi, Matrix.det_fin_two, adjSwap, Matrix.mul_apply, Fin.sum_univ_two]
  rw [div_eq_iff h]
  field_simp
  ring

/-- Value. The right-handed trefoil. -/
theorem closedBraidPotential_trefoil (t : Kˣ) :
    closedBraidPotential ![t, t] [(0, true), (0, true), (0, true)] =
      ((t : K) ^ 2 - 1 + (t : K)⁻¹ ^ 2) / ((t : K) - (t : K)⁻¹) := by
  have ht := t.ne_zero
  simp [closedBraidPotential, burauMinor_two, colouredBurau, colouredBurauBlock, Burau.blockMat,
    Burau.lo, Burau.hi, Matrix.det_fin_two, adjSwap, Matrix.mul_apply, Fin.sum_univ_two]
  congr 1
  field_simp
  ring

/-- Value. On two strands without crossings, an unlink, the potential vanishes. -/
theorem closedBraidPotential_unlink (t : Fin 2 → Kˣ) :
    closedBraidPotential t [] = 0 := by
  simp [closedBraidPotential, burauMinor_two, colouredBurau]

/-- Property. For equal colours the minor is the Alexander polynomial of the closed braid, up to a
unit: the quotient of the determinant of the reduced Burau matrix less one by `1 + t + ⋯ + t ^ n`,
times `(-t) ^ n`. -/
theorem burauMinor_const (t : (LaurentPolynomial ℤ)ˣ)
    (ht : (t : LaurentPolynomial ℤ) = LaurentPolynomial.T 1) (w : List (Fin (n + 1 - 1) × Bool)) :
    burauMinor (fun _ : Fin (n + 1) => t) w =
      (-LaurentPolynomial.T 1) ^ n * Burau.alexanderQuotient (mk (n + 1) (FreeGroup.mk w)) := by
  have h : t = Burau.tUnit := Units.ext (ht.trans Burau.tUnit_val.symm)
  have h1 := congrFun (congrFun (Burau.adjugate_one_sub_rep t 1 (mk (n + 1) (FreeGroup.mk w)))
    (Fin.last n)) (Fin.last n)
  have h2 : ((-1 : LaurentPolynomial ℤ)) ^ n * (-1) ^ n = 1 := by
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  rw [Matrix.adjugate_fin_succ_eq_det_submatrix, Fin.succAbove_last, ← colouredBurau_const] at h1
  have h3 : ((-1 : LaurentPolynomial ℤ)) ^ (n + 1 - 1) = (-1) ^ n := rfl
  rw [burauMinor, Burau.alexanderQuotient_eq, neg_pow, h3]
  simp [Matrix.vecMulVec_apply, Burau.fixedVec, ← two_mul] at h1
  rw [h1, ← h, ht]
  linear_combination (-LaurentPolynomial.T 1 ^ n * Burau.alex t 1 (mk (n + 1) (FreeGroup.mk w))) * h2

/-- Property. Words that represent the same braid have the same minor. -/
theorem burauMinor_braid (c : Fin (n + 1) → Rˣ) {v w : List (Fin (n + 1 - 1) × Bool)}
    (h : mk (n + 1) (FreeGroup.mk v) = mk (n + 1) (FreeGroup.mk w)) :
    burauMinor c v = burauMinor c w := by
  rw [burauMinor, burauMinor, colouredBurau_eq_of_mk_eq c h]

/-- Value. The Hopf link as the closure of a full twist of two strands. -/
theorem burauMinor_hopf (s t : Rˣ) :
    burauMinor ![s, t] [(0, true), (0, true)] = (s : R) * (1 - t) := by
  simp [burauMinor_two, colouredBurau, colouredBurauBlock, Burau.blockMat,
    Burau.lo, Burau.hi, adjSwap, Matrix.mul_apply, Fin.sum_univ_two]
  ring

/-- Value. A chain of three rings. -/
theorem burauMinor_chain (r s t : Rˣ) :
    burauMinor ![r, s, t] [(0, true), (0, true), (1, true), (1, true)] =
      (r : R) * s * (1 - s) * (1 - t) := by
  simp [burauMinor, colouredBurau, colouredBurauBlock, Burau.blockMat, Matrix.det_fin_two, 
    Burau.lo, Burau.hi, adjSwap, Matrix.mul_apply, Fin.sum_univ_succ]
  rw [show Equiv.swap (0 : Fin 3) 1 2 = 2 by decide]
  simp
  ring

end Published3.ClosedBraidTest
