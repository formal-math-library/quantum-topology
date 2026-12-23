import Canon.Bridge.Proofs.KnotPolynomial.WhiteheadGrowth

/-!
# The coloured Jones polynomials of twisted Whitehead doubles

A diagram of the companion of any writhe `w`, doubled, is a diagram of a Whitehead double with `w`
full twists.  Its coloured Jones polynomials are combinations of those of the companion in the odd
colours, with the coefficients of the untwisted double times powers of the framing factor
`A^(4c(c+1))`.

## Main result

* `VolumeConjecture.TwistedDouble.coloredJones_eq_sum_twistedCoeff`
-/

noncomputable section

open Finset LaurentPolynomial Canon Canon.WhiteheadDouble Canon.QHolonomicity
open Canon.QHolonomicity.WeightModule

namespace VolumeConjecture.TwistedDouble

variable {D D' : LinkDiagram}

/-- The coloured bracket of a knot diagram in an even colour is its coloured Jones polynomial times
the framing factor of its writhe. -/
theorem coloredBracket_two_mul (D : LinkDiagram) (c : ℕ) :
    (D.coloredBracket fun _ => ((2 * c : ℕ) : ℤ)) =
      T (4 * D.writhe * ((c : ℤ) * (c + 1))) * D.coloredJones ((2 * c + 1 : ℕ) : ℤ) := by
  have h : (((2 * c + 1 : ℕ) : ℤ) - 1) = ((2 * c : ℕ) : ℤ) := by push_cast; ring
  have he : (((2 * c : ℕ) : ℤ) * (1 + D.writhe)).negOnePow = 1 :=
    Int.negOnePow_even _ (Even.mul_right (by simp) _)
  rw [LinkDiagram.coloredJones, h, he, Units.val_one, map_one, one_mul, ← mul_assoc, ← T_add]
  rw [show 4 * D.writhe * ((c : ℤ) * (c + 1)) + -((((2 * c + 1 : ℕ) : ℤ) ^ 2 - 1) * D.writhe) = 0 by
    push_cast; ring, T_zero, one_mul]

/-- Ring homomorphisms from Laurent polynomials carry powers of the variable to powers of its
image, and only the zeroth power of the image is `1` when they are injective. -/
theorem eq_zero_of_zpow_eq_one {F : Type*} [Field F] {φ : ℤ[T;T⁻¹] →+* F}
    (hφ : Function.Injective φ) {A : Fˣ} (hA : φ (T 1) = A) (k : ℤ) (hk : A ^ k = 1) : k = 0 := by
  have h : φ (T k) = φ (T 0) := by
    rw [map_T_eq_zpow hA, hk, T_zero, map_one, Units.val_one]
  have hdeg := congrArg degree (hφ h)
  rw [degree_T, degree_T] at hdeg
  exact_mod_cast hdeg

/-- The coloured brackets of the double of a cut diagram, of either clasp, as combinations of the
even coloured brackets of the companion: no condition on the writhe. -/
theorem coloredBracket_double (hD : D.IsKnotDiagram) (hD' : D'.IsKnotDiagram) (K : CutDiagram)
    (ψ : Fin K.numCrossings ≃ Fin D.numCrossings)
    (hψ : ∀ x, D.edge (Prod.map ψ id x) = Prod.map ψ id (K.closeEdge x)) (σ : Bool)
    (hiso : D'.toUnorientedDiagram.IsIso (K.whiteheadDouble σ)) (n : ℕ) :
    (D'.coloredBracket fun _ => (n : ℤ)) = (-1) ^ n * ∑ c ∈ range (n + 1),
      (if σ then invert else AlgEquiv.refl : ℤ[T;T⁻¹] ≃ₐ[ℤ] ℤ[T;T⁻¹])
        (T (2 * (((n + 1 : ℕ) : ℤ) ^ 2 - 1)) * colourCoeff (n + 1) c) *
      (D.coloredBracket fun _ => ((2 * c : ℕ) : ℤ)) := by
  let φ := algebraMap ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹])
  have hφ : Function.Injective φ := IsFractionRing.injective _ _
  obtain ⟨A, hA⟩ := (isUnit_T (R := ℤ) 1).map φ
  have hloop : φ circleValue = modelLoop A := by
    rw [modelLoop, loopValue_forms, circleValue, map_sub, map_neg, map_T_eq_zpow hA.symm,
      map_T_eq_zpow hA.symm, zpow_neg, ← inv_zpow]
    norm_cast
  have hloop0 : modelLoop A ≠ 0 := by
    rw [← hloop, map_ne_zero_iff φ hφ]
    exact fun h => by simpa [circleValue, T_apply] using congrArg (fun p => p.coeff 2) h
  apply hφ
  rw [coloredBracket_eq_sum A hφ hA.symm hD hD' K ψ hψ σ
    (kauffmanBracket_cable_whiteheadDouble K σ hiso φ hA.symm
      (by rw [map_T_eq_zpow hA.symm, zpow_neg_one]) hloop hloop0) n.lt_succ_self, map_mul, map_sum,
    mul_sum]
  refine sum_congr rfl fun c hc => ?_
  rw [map_mul, ← mul_assoc]
  congr 1
  have hc' : c < n + 1 := mem_range.1 hc
  -- the root of the clasp, with the homomorphism that has it as a value
  obtain ⟨B, θ, hB, hθ, hinj⟩ : ∃ (B : (FractionRing ℤ[T;T⁻¹])ˣ) (θ : ℤ[T;T⁻¹] ≃ₐ[ℤ] ℤ[T;T⁻¹]),
      B = (if σ then A⁻¹ else A) ∧ θ = (if σ then invert else AlgEquiv.refl) ∧
        φ (θ (T 1)) = B := by
    refine ⟨_, _, rfl, rfl, ?_⟩
    cases σ
    · simpa using hA.symm
    · simp [map_T_eq_zpow hA.symm]
  rw [← hB, ← hθ]
  let χ : ℤ[T;T⁻¹] →+* FractionRing ℤ[T;T⁻¹] := φ.comp θ.toRingEquiv.toRingHom
  have hχ : χ (T 1) = B := hinj
  have h0 := eq_zero_of_zpow_eq_one (φ := χ) (hφ.comp θ.injective) hχ
  rw [claspTrace_irreducible_sub h0 le_rfl hc', ← map_colourCoeff hχ h0, ← map_T_eq_zpow hχ]
  rw [map_pow, map_neg, map_one, map_mul, map_mul, ← mul_assoc]
  rfl

/-- **Coloured Jones polynomials of twisted doubles.** If `D'` has the code of the double of a
diagram `D` of the companion, its coloured Jones polynomials are the combinations of those of `D` in
the odd colours with the coefficients of a double with as many full twists as the writhe of `D`,
inverted for the negative clasp. -/
theorem coloredJones_eq_sum_twistedCoeff (hD : D.IsKnotDiagram) (hD' : D'.IsKnotDiagram)
    (K : CutDiagram) (ψ : Fin K.numCrossings ≃ Fin D.numCrossings)
    (hψ : ∀ x, D.edge (Prod.map ψ id x) = Prod.map ψ id (K.closeEdge x)) (σ : Bool)
    (hiso : D'.toUnorientedDiagram.IsIso (K.whiteheadDouble σ))
    (hw : D'.writhe = if σ then -2 else 2) {N : ℕ} (hN : N ≠ 0) :
    D'.coloredJones N = ∑ c ∈ range N,
      (if σ then invert (twistedCoeff (-D.writhe) N c) else twistedCoeff D.writhe N c) *
        D.coloredJones ((2 * c + 1 : ℕ) : ℤ) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN
  have hn : ((n.succ : ℕ) : ℤ) - 1 = n := by push_cast; ring
  have hsign : ((n : ℤ) * (1 + D'.writhe)).negOnePow = (n : ℤ).negOnePow := by
    rw [Int.negOnePow_eq_iff, mul_add, mul_one, add_sub_cancel_left, hw]
    split_ifs <;> exact Even.mul_left (by decide) _
  have hone : (C ((n : ℤ).negOnePow : ℤ) : ℤ[T;T⁻¹]) * (-1) ^ n = 1 := by
    rw [Int.coe_negOnePow_natCast, map_pow, map_neg, map_one, ← mul_pow, neg_one_mul, neg_neg,
      one_pow]
  rw [LinkDiagram.coloredJones, hn, hsign, coloredBracket_double hD hD' K ψ hψ σ hiso, mul_sum,
    mul_sum]
  refine sum_congr rfl fun c _ => ?_
  rw [coloredBracket_two_mul]
  have hT : (T (-((((n.succ : ℕ) : ℤ) ^ 2 - 1) * D'.writhe)) : ℤ[T;T⁻¹]) *
      (if σ then invert else AlgEquiv.refl : ℤ[T;T⁻¹] ≃ₐ[ℤ] ℤ[T;T⁻¹])
        (T (2 * (((n + 1 : ℕ) : ℤ) ^ 2 - 1))) = 1 := by
    cases σ <;> simp only [hw, Bool.false_eq_true, if_true, if_false, invert_T, AlgEquiv.coe_refl,
      id, ← T_add] <;> rw [← T_zero] <;> congr 1 <;> push_cast <;> ring
  rw [show (if σ then invert (twistedCoeff (-D.writhe) n.succ c) else
      twistedCoeff D.writhe n.succ c) = T (4 * D.writhe * ((c : ℤ) * (c + 1))) *
        (if σ then invert else AlgEquiv.refl : ℤ[T;T⁻¹] ≃ₐ[ℤ] ℤ[T;T⁻¹]) (colourCoeff (n + 1) c) by
    cases σ <;> simp [twistedCoeff], map_mul]
  linear_combination (T (4 * D.writhe * ((c : ℤ) * (c + 1))) *
    (if σ then invert else AlgEquiv.refl : ℤ[T;T⁻¹] ≃ₐ[ℤ] ℤ[T;T⁻¹]) (colourCoeff (n + 1) c) *
      D.coloredJones ((2 * c + 1 : ℕ) : ℤ)) *
        (C ((n : ℤ).negOnePow : ℤ) * (-1) ^ n * hT + hone)

end VolumeConjecture.TwistedDouble
