/-
Tests for the value of a coloured unknot.
-/
import Canon.Published2.KauffmanBracket.UnknotValue
import Canon.Diagram.Witnesses.Standard
import Canon.Lemmas.LinkPoly.CableBracket
import Canon.Lemmas.WRT.ChebyshevQInt
import Canon.LinkPoly.KauffmanBracket.Sanity
import Canon.LinkPoly.MultiBracket
import Canon.Skein.Algebra.Stacking
import Canon.Topology.ThreeManifold.TuraevViro.ColourWeight
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Tests for the value of a coloured unknot

The value of the unknot is the factor by which a disjoint circle multiplies the bracket, and it is
what the second Reidemeister move asks for.  It is computed at roots of unity.

The values of the coloured unknots are those of the library's Kauffman multi-bracket on the diagram
of the round circle.  The first ones are computed, and in general they are quantum integers up to a
sign, which is the library's weight of a colour for a complex parameter.
-/

namespace Published2.KauffmanBracket.UnknotValueSanity

variable {R : Type*} [CommRing R]

section Unknot

open Diagram LaurentPolynomial LinkPoly

/-- The Kauffman state sum of the round circle is the value of the unknot. -/
theorem bracketAt_unknot (A : Rˣ) :
    LinkPoly.bracketAt A Diagram.Example.unknot = unknotValue A :=
  (LinkPoly.bracketAt_of_numCrossings_eq_zero A _ rfl).trans (pow_one _)

/-- A disjoint circle without crossings multiplies the Kauffman state sum by the value of the
unknot. -/
theorem bracketAt_addLoop (A : Rˣ) (D : PD) :
    bracketAt A D.addLoop = unknotValue A * bracketAt A D := by
  have h := congrArg (eval₂ (Int.castRingHom R) A) (KauffmanBracketSanity.kauffmanBracket_addLoop D)
  rw [map_mul, KauffmanBracketSanity.eval₂_kauffmanBracket,
    KauffmanBracketSanity.eval₂_kauffmanBracket] at h
  rw [h, unknotValue]
  congr 1
  simp [← inv_pow]

/-- Only the value of the unknot is the factor of a disjoint circle for all diagrams. -/
theorem eq_unknotValue_of_forall_addLoop (A : Rˣ) (δ : R)
    (h : ∀ D : PD, bracketAt A D.addLoop = δ * bracketAt A D) : δ = unknotValue A := by
  have h1 := h Example.empty
  rw [bracketAt_addLoop] at h1
  have h2 : bracketAt A Example.empty = 1 := by
    rw [← KauffmanBracketSanity.eval₂_kauffmanBracket,
      KauffmanBracketSanity.kauffmanBracket_empty, map_one]
  rw [h2, mul_one, mul_one] at h1
  exact h1.symm

/-- **The second Reidemeister move.**  Let `e` be the picture of a cup over a cap, `e * e` being
`δ • e` because of the circle that it contains.  The crossing `A + A⁻¹ e` and the opposite crossing
`A⁻¹ + A e` cancel exactly when `δ • e` is the multiple of `e` by the value of the unknot. -/
theorem crossing_mul_crossing_eq_one_iff {B : Type*} [Ring B] [Algebra R B] (A : Rˣ) (δ : R)
    (e : B) (he : e * e = δ • e) :
    ((A : R) • 1 + ((A⁻¹ : Rˣ) : R) • e) * (((A⁻¹ : Rˣ) : R) • 1 + (A : R) • e) = 1 ↔
      δ • e = unknotValue A • e := by
  have h1 : (A : R) * ((A⁻¹ : Rˣ) : R) = 1 := A.mul_inv
  have h2 : ((A : R) • 1 + ((A⁻¹ : Rˣ) : R) • e) * (((A⁻¹ : Rˣ) : R) • 1 + (A : R) • e) =
      1 + (δ • e - unknotValue A • e) := by
    rw [unknotValue, ← sub_smul, add_mul, mul_add, mul_add]
    simp only [smul_mul_smul_comm, mul_one, one_mul, he, smul_smul, h1, one_smul]
    rw [add_assoc, ← add_smul, ← add_smul]
    congr 2
    linear_combination δ * h1
  rw [h2, add_eq_left, sub_eq_zero]

/-- In the Laurent polynomials with the variable `A` the value is `-A ^ 2 - A ^ (-2)`. -/
theorem unknotValue_T : unknotValue (isUnit_T (R := ℤ) 1).unit = -T 2 - T (-2) := by
  rw [← bracketAt_unknot]
  exact KauffmanBracketSanity.kauffmanBracket_unknot

/-- The value at an eighth root of unity `A` with `A ^ 4 = -1` is `0`. -/
theorem unknotValue_of_pow_four_eq_neg_one (A : Rˣ) (h : (A : R) ^ 4 = -1) :
    unknotValue A = 0 := by
  have h2 : ((A⁻¹ : Rˣ) : R) * (A : R) = 1 := A.inv_mul
  rw [unknotValue]
  linear_combination (-((A⁻¹ : Rˣ) : R) ^ 2) * h +
    (A : R) ^ 2 * (((A⁻¹ : Rˣ) : R) * (A : R) + 1) * h2

/-- At the root of unity `A = i e ^ (-π i / (2 r))` of the level `r` the value of the unknot is
`2 cos (π / r)`. -/
theorem unknotValue_level (r : ℕ) (A : ℂˣ)
    (hA : (A : ℂ) = Complex.I * Complex.exp (-(Real.pi / (2 * r)) * Complex.I)) :
    unknotValue A = 2 * Complex.cos (Real.pi / r) := by
  have h1 : (A : ℂ) ^ 2 = -Complex.exp (-(Real.pi / r * Complex.I)) := by
    rw [hA, mul_pow, Complex.I_sq, ← Complex.exp_nat_mul, neg_one_mul]
    congr 2
    rcases eq_or_ne (r : ℂ) 0 with h0 | h0
    · simp [h0]
    · field_simp
      push_cast
      ring
  have h2 : ((A⁻¹ : ℂˣ) : ℂ) ^ 2 = -Complex.exp (Real.pi / r * Complex.I) := by
    rw [Units.val_inv_eq_inv_val, inv_pow, h1, inv_neg, ← Complex.exp_neg, neg_neg]
  rw [unknotValue, h1, h2, Complex.two_cos]
  ring_nf

/-- Replacing `A` by its inverse, as for the mirror image, does not change the value. -/
theorem unknotValue_inv (A : Rˣ) : unknotValue A⁻¹ = unknotValue A := by
  rw [unknotValue, unknotValue, inv_inv]
  ring

/-- Replacing `A` by `-A` does not change the value. -/
theorem unknotValue_neg (A : Rˣ) : unknotValue (-A) = unknotValue A := by
  simp [unknotValue, inv_neg]

/-- Homomorphisms of rings carry the value at `A` to the value at the image of `A`. -/
theorem map_unknotValue {S : Type*} [CommRing S] (f : R →+* S) (A : Rˣ) :
    f (unknotValue A) = unknotValue (Units.map f.toMonoidHom A) := by
  simp [unknotValue, ← map_inv]

/-- The value of the unknot is not the number `A ^ 2 - A ^ (-2)`, which is called `δ` as well: at
`A = 1` they are `-2` and `0`. -/
theorem unknotValue_ne_delta : unknotValue (1 : ℤˣ) ≠ Kauffman.delta (1 : ℤˣ) := by
  decide

/-- At `A = 1` and at `A = -1` the value of the unknot is `-2`. -/
theorem unknotValue_int : unknotValue (1 : ℤˣ) = -2 ∧ unknotValue (-1 : ℤˣ) = -2 := by
  decide

end Unknot

section Colours

open Polynomial

/-- The Kauffman multi-bracket of the round circle with the colour `S_k` is the value of the
coloured unknot. -/
theorem multiBracketAt_unknot (A : Rˣ) (k : ℤ) :
    LinkPoly.multiBracketAt A Diagram.Example.unknot (fun _ => Chebyshev.S R k) =
      colouredUnknotValue A k := by
  unfold LinkPoly.multiBracketAt
  rw [LinkPoly.sum_piFinset_prod_coeff_mul_bracketAt_cable_of_numCrossings_eq_zero A _ rfl,
    Finset.prod_const, Finset.card_univ,
    Diagram.Example.unknot.card_component_of_numCrossings_eq_zero rfl]
  exact pow_one _

/-- The values of the colours `0`, `1` and `2` are `1`, `-A ^ 2 - A ^ (-2)` and
`A ^ 4 + 1 + A ^ (-4)`. -/
theorem colouredUnknotValue_small (A : Rˣ) :
    colouredUnknotValue A 0 = 1 ∧
      colouredUnknotValue A 1 = -(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2 ∧
      colouredUnknotValue A 2 = (A : R) ^ 4 + 1 + ((A⁻¹ : Rˣ) : R) ^ 4 := by
  have h : (A : R) * ((A⁻¹ : Rˣ) : R) = 1 := A.mul_inv
  refine ⟨by simp [colouredUnknotValue], by simp [colouredUnknotValue, unknotValue], ?_⟩
  simp only [colouredUnknotValue, unknotValue, Chebyshev.S_two, eval_sub, eval_pow, eval_X,
    eval_one]
  linear_combination (2 * ((A : R) * ((A⁻¹ : Rˣ) : R)) + 2) * h

/-- The value of the colour `k` is `(-1) ^ k` times the quantum integer `[k + 1]` in `A ^ 2`. -/
theorem colouredUnknotValue_eq_qInt (A : Rˣ) (k : ℕ) :
    colouredUnknotValue A k = (-1) ^ k * QuantumGroup.qInt (A ^ 2) ((k : ℤ) + 1) := by
  rw [← WRT.eval_S_neg_qInt_two, colouredUnknotValue, unknotValue, ← inv_pow,
    Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val]

/-- Multiplied by `A ^ 2 - A ^ (-2)`, the value of the colour `k` is
`(-1) ^ k * (A ^ (2 k + 2) - A ^ (-2 k - 2))`. -/
theorem colouredUnknotValue_mul (A : Rˣ) (k : ℕ) :
    colouredUnknotValue A k * ((A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) =
      (-1) ^ k * ((A : R) ^ (2 * k + 2) - ((A⁻¹ : Rˣ) : R) ^ (2 * k + 2)) := by
  have h : (A : R) * ((A⁻¹ : Rˣ) : R) = 1 := A.mul_inv
  induction k using Nat.twoStepInduction with
  | zero => simp [colouredUnknotValue]
  | one =>
    simp only [Nat.cast_one, (colouredUnknotValue_small A).2.1]
    ring
  | more k ih0 ih1 =>
    have hS : colouredUnknotValue A ((k + 2 : ℕ) : ℤ) =
        unknotValue A * colouredUnknotValue A ((k + 1 : ℕ) : ℤ) - colouredUnknotValue A k := by
      simp only [colouredUnknotValue]
      push_cast
      rw [Chebyshev.S_add_two, eval_sub, eval_mul, eval_X]
    rw [hS, sub_mul, mul_assoc, ih1, ih0, unknotValue]
    have h2 : (A : R) ^ 2 * ((A⁻¹ : Rˣ) : R) ^ 2 = 1 := by rw [← mul_pow, h, one_pow]
    rw [show 2 * (k + 2) + 2 = 2 * k + 2 + 2 + 2 by ring,
      show 2 * (k + 1) + 2 = 2 * k + 2 + 2 by ring,
      pow_add _ (2 * k + 2 + 2), pow_add _ (2 * k + 2), pow_add _ (2 * k + 2 + 2),
      pow_add _ (2 * k + 2)]
    linear_combination ((-1) ^ k * ((A : R) ^ (2 * k + 2) - ((A⁻¹ : Rˣ) : R) ^ (2 * k + 2))) * h2

/-- For a complex parameter with `A ^ 4 ≠ 1` the value of the colour `k` is the library's weight of
the colour at `q = A ^ 2`. -/
theorem colouredUnknotValue_eq_colourWeight (A : ℂˣ) (hA : (A : ℂ) ^ 4 ≠ 1) (k : ℕ) :
    colouredUnknotValue A k = TuraevViro.colourWeight ((A : ℂ) ^ 2) k := by
  have h0 : (A : ℂ) ≠ 0 := A.ne_zero
  have h1 : (A : ℂ) ^ 2 - ((A : ℂ)⁻¹) ^ 2 ≠ 0 := by
    intro h
    apply hA
    field_simp at h
    linear_combination h
  have h2 := colouredUnknotValue_mul A k
  rw [Units.val_inv_eq_inv_val] at h2
  rw [TuraevViro.colourWeight, eq_comm, ← mul_div_assoc, ← inv_pow, div_eq_iff h1, h2]
  ring_nf

/-- At `A = 1` the unknot of colour `k` has the value `(-1) ^ k * (k + 1)`, which is the dimension
`k + 1` of the colour up to a sign. -/
theorem colouredUnknotValue_one (k : ℤ) :
    colouredUnknotValue (1 : ℤˣ) k = k.negOnePow * (k + 1) := by
  have h : unknotValue (1 : ℤˣ) = -2 := unknotValue_int.1
  rw [colouredUnknotValue, h, Chebyshev.S_eval_neg_two]
  push_cast
  ring

end Colours

end Published2.KauffmanBracket.UnknotValueSanity
