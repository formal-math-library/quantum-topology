import Canon.Lemmas.ColoredJones.BlockSum
import Canon.Lemmas.ColoredJones.FigureEightSum
import Canon.Lemmas.LaurentPolynomial.Units
import Canon.VolumeConjecture.Proofs.Counterexample.Cabling
import Mathlib.RingTheory.Localization.FractionRing

/-!
# The coloured Jones polynomials of the cable of the doubled figure-eight knot

The sum of two figure-eight knots is the closure of a braid word on five strands of exponent sum
`0`; its two-strand cable with one half twist is the closure of a word on ten strands.  This file
expresses the coloured Jones polynomials of the cable through those of the figure-eight knot.

## Main definitions

* `ConjectureProofs.VolumeConjecture.Cable.sumWord`: the word of the sum of two figure-eight
  knots.
* `ConjectureProofs.VolumeConjecture.Cable.figureEightPoly`: the figure-eight polynomials.

## Main results

* `ConjectureProofs.VolumeConjecture.Cable.qInt_mul_normalized_cable`: the cabling identity in
  `ℤ[T;T⁻¹]`.
-/

open QuantumGroup QuantumGroup.Sl2RMatrix QuantumGroup.Sl2Weight ColoredJones LaurentPolynomial

noncomputable section

namespace ConjectureProofs.VolumeConjecture.Cable

/-- The word of the sum of two figure-eight knots, on five strands. -/
def sumWord : List (Fin (5 - 1) × Bool) :=
  Braid.blockSum (m := 2) (n := 2) [(0, true), (1, false), (0, true), (1, false)]
    [(0, true), (1, false), (0, true), (1, false)]

/-- The normalised coloured Jones polynomial of the figure-eight knot for the colour `a`. -/
def figureEightPoly (a : ℕ) : LaurentPolynomial ℤ :=
  normalized a 3 [(0, true), (1, false), (0, true), (1, false)]

/-- A colouring of the five strands that the word preserves is constant. -/
theorem colouring_const {α : Type*} (c : Fin 5 → α)
    (hc : ∀ l, c (Braid.strandPerm sumWord l) = c l) (l : Fin 5) : c l = c 0 := by
  obtain ⟨j, rfl⟩ := (by decide : ∀ l : Fin 5, ∃ j : Fin 5,
    (Braid.strandPerm sumWord ^ (j : ℕ)) 0 = l) l
  induction (j : ℕ) with
  | zero => rfl
  | succ i ih => rw [pow_succ', Equiv.Perm.mul_apply, hc, ih]

/-- The unnormalised polynomial of the sum is `[a]` times the square of the figure-eight one. -/
theorem framed_sumWord (a : ℕ) :
    framed a 5 sumWord = qInt v (a : ℤ) * figureEightPoly a ^ 2 := by
  have he : wordExponent sumWord = 0 := by decide
  have h := unnormalized_succ a 4 sumWord
  rw [unnormalized, he, mul_zero, T_zero, one_mul] at h
  rw [h, show normalized a (4 + 1) sumWord = figureEightPoly a ^ 2 from ?_]
  rw [sq]
  exact normalized_blockSum (m := 2) (n := 2) a _ _

/-- **The cabling identity** for the cable of the sum of two figure-eight knots. -/
theorem qInt_mul_normalized_cable (n : ℕ) :
    qInt v ((n : ℤ) + 1) * normalized (n + 1) (5 * 2) (cableWord 5 sumWord) =
      ∑ k ∈ Finset.range (n + 1),
        (-1) ^ (n - k) * T (2 * ((n : ℤ) ^ 2 + 2 * n) - 2 * (k : ℤ) ^ 2 - 2 * k) *
          (qInt v (2 * (k : ℤ) + 1) * figureEightPoly (2 * k + 1) ^ 2) := by
  let φ : LaurentPolynomial ℤ →+* FractionRing (LaurentPolynomial ℤ) := algebraMap _ _
  have hinj : Function.Injective φ := IsFractionRing.injective _ _
  set s := Units.map (φ : LaurentPolynomial ℤ →* FractionRing (LaurentPolynomial ℤ))
    (isUnit_T (R := ℤ) 1).unit
  have hφ : φ (T 1) = s := by simp [s]
  have hu : ∀ a : ℤ, (s ^ 2) ^ a = 1 → a = 0 := by
    intro a ha
    have h1 : φ (T (2 * a)) = φ (T 0) := by
      rw [map_T φ hφ, map_T φ hφ, zpow_zero, zpow_mul, zpow_ofNat, ha]
    have := T_injective (hinj h1)
    omega
  have hne : (((s ^ 2 : _ˣ) : FractionRing (LaurentPolynomial ℤ)) -
      (((s ^ 2)⁻¹ : _ˣ) : FractionRing (LaurentPolynomial ℤ))) ≠ 0 := by
    intro h0
    rw [sub_eq_zero, Units.val_inj] at h0
    have := hu 2 (by rw [zpow_two]; nth_rewrite 2 [h0]; exact mul_inv_cancel _)
    omega
  have key := map_framed_cableWord (φ := φ) hφ rfl hu (inv_mul_cancel₀ hne) n 5 sumWord
    fun c hc => colouring_const c hc
  have he : wordExponent (cableWord 5 sumWord) = 1 := by decide
  have hT : framed (n + 1) (5 * 2) (cableWord 5 sumWord) =
      T (-((n : ℤ) ^ 2 + 2 * n)) *
        (qInt v ((n : ℤ) + 1) * normalized (n + 1) (5 * 2) (cableWord 5 sumWord)) := by
    rw [framed_eq_T_mul_unnormalized, he, unnormalized_of_ne_zero _ (by norm_num), mul_one,
      Nat.cast_succ]
    congr 2
    ring
  refine hinj ?_
  rw [hT, map_mul, map_T φ hφ] at key
  rw [map_sum, ← Fin.sum_univ_eq_sum_range]
  calc φ (qInt v ((n : ℤ) + 1) * normalized (n + 1) (5 * 2) (cableWord 5 sumWord))
      = ((s ^ ((n : ℤ) ^ 2 + 2 * n) : _ˣ) : FractionRing (LaurentPolynomial ℤ)) *
          ∑ k : Fin (n + 1), theta s n k * φ (framed (2 * (k : ℕ) + 1) 5 sumWord) := by
        rw [← key, ← mul_assoc, ← Units.val_mul, ← zpow_add, add_neg_cancel, zpow_zero,
          Units.val_one, one_mul]
    _ = _ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [framed_sumWord, theta, map_mul φ (_ * T _), map_mul φ ((-1) ^ _), map_pow, map_neg,
          map_one, map_T φ hφ, ← mul_assoc, mul_left_comm, ← Units.val_mul, ← zpow_add,
          Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
        congr 4
        ring

end ConjectureProofs.VolumeConjecture.Cable
