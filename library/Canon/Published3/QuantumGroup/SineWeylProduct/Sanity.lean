import Canon.Published.QuantumGroup.WeylProduct
import Canon.Published3.QuantumGroup.SineWeylProduct
import Canon.Lemmas.RootSystem.LatticeMem
import Canon.Lemmas.RootSystem.PositiveRoots
import Canon.Lemmas.Verlinde.TypeA1
import Canon.Lemmas.Verlinde.TypeA2
import Canon.Lemmas.Verlinde.TypeB2

/-!
# Tests of the product of sines over the positive roots

The product in the types `A₁`, `A₂` and `B₂`; the comparison with Weyl's denominator; its sign
under the simple reflections; its zeros; and the comparison with the entries of the modular
`S`-matrix.
-/

namespace Published3.QuantumGroup.SineWeylProductSanity

open _root_.QuantumGroup QuantumGroup.CartanDatum Verlinde

/-- In type `A₁` the product has one factor. -/
theorem sineWeylProduct_typeA1 (ℓ : ℝ) (y : Fin 1 → ℤ) :
    sineWeylProduct (typeA 1) ℓ y = Real.sin (Real.pi * y 0 / ℓ) := by
  rw [sineWeylProduct, TypeA1.finprod_mem_positiveRoots, TypeA1.form_eq]
  simp

/-- In type `A₂` the factors are those of `α₁ + α₂`, `α₂` and `α₁`. -/
theorem sineWeylProduct_typeA2 (ℓ : ℝ) (y : Fin 2 → ℤ) :
    sineWeylProduct (typeA 2) ℓ y = Real.sin (Real.pi * (y 0 + y 1) / ℓ) *
      Real.sin (Real.pi * y 1 / ℓ) * Real.sin (Real.pi * y 0 / ℓ) := by
  rw [sineWeylProduct, TypeA2.finprod_mem_positiveRoots]
  simp [TypeA2.form_eq]

/-- In type `B₂` the long roots `2 α₁ + α₂` and `α₂` enter with twice their coroots. -/
theorem sineWeylProduct_typeB2 (ℓ : ℝ) (y : Fin 2 → ℤ) :
    sineWeylProduct typeB2 ℓ y = Real.sin (Real.pi * (2 * (y 0 + y 1)) / ℓ) *
      Real.sin (Real.pi * (y 0 + 2 * y 1) / ℓ) * Real.sin (Real.pi * (2 * y 1) / ℓ) *
        Real.sin (Real.pi * y 0 / ℓ) := by
  rw [sineWeylProduct, TypeB2.finprod_mem_positiveRoots]
  simp [TypeB2.form_eq, mul_add]

variable {I : Type*} [Fintype I] {C : CartanDatum I}

/-- The root `β` is given by its coefficients on the simple roots and the weight `y` by its
coordinates in the fundamental weights; their product is the sum of the numbers `β i * d i * y i`. -/
theorem sineWeylProduct_eq_finprod_sum (C : CartanDatum I) (ℓ : ℝ) (y : I → ℤ) :
    sineWeylProduct C ℓ y =
      ∏ᶠ β ∈ C.positiveRoots, Real.sin (Real.pi * (∑ i, β i * C.d i * y i) / ℓ) := by
  simp [sineWeylProduct, CartanDatum.form, mul_assoc]

/-- In finite type the product is a finite product. -/
theorem sineWeylProduct_eq_prod (hC : C.IsFiniteType) (ℓ : ℝ) (y : I → ℤ) :
    sineWeylProduct C ℓ y = ∏ β ∈ hC.finite_positiveRoots.toFinset,
      Real.sin (Real.pi * C.form β y / ℓ) :=
  finprod_mem_eq_finite_toFinset_prod _ _

/-- Up to the factor `(2i) ^ N` the product is the value of Weyl's denominator at the parameter
`q = exp (π i / ℓ)`. -/
theorem weylDenominator_eq (hC : C.IsFiniteType) (ℓ : ℝ) (y : I → ℤ) :
    ∏ᶠ β ∈ C.positiveRoots, (Complex.exp (Real.pi * Complex.I / ℓ) ^ C.form β y -
        Complex.exp (Real.pi * Complex.I / ℓ) ^ (-C.form β y)) =
      (2 * Complex.I) ^ C.positiveRoots.ncard * sineWeylProduct C ℓ y := by
  rw [sineWeylProduct_eq_prod hC, finprod_mem_eq_finite_toFinset_prod _ hC.finite_positiveRoots,
    Set.ncard_eq_toFinset_card _ hC.finite_positiveRoots, Complex.ofReal_prod,
    ← Finset.prod_const, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun β _ => ?_
  rw [← Complex.exp_int_mul, ← Complex.exp_int_mul, Complex.ofReal_sin, Complex.sin]
  push_cast
  have h1 : (C.form β y : ℂ) * (Real.pi * Complex.I / ℓ) =
      Real.pi * C.form β y / ℓ * Complex.I := by ring
  have h2 : -(C.form β y : ℂ) * (Real.pi * Complex.I / ℓ) =
      -(Real.pi * C.form β y / ℓ) * Complex.I := by ring
  rw [h1, h2]
  linear_combination (Complex.exp (Real.pi * C.form β y / ℓ * Complex.I) -
    Complex.exp (-(Real.pi * C.form β y / ℓ) * Complex.I)) * Complex.I_sq

/-- Up to the factor `(2i) ^ N` the product is Weyl's product at the parameter
`q = exp (π i / ℓ)`. -/
theorem weylProduct_eq (hC : C.IsFiniteType) (ℓ : ℝ) (y : I → ℤ) :
    Published.QuantumGroup.weylProduct C
        (Units.mk0 (Complex.exp (Real.pi * Complex.I / ℓ)) (Complex.exp_ne_zero _)) y =
      (2 * Complex.I) ^ C.positiveRoots.ncard * sineWeylProduct C ℓ y := by
  rw [← weylDenominator_eq hC, Published.QuantumGroup.weylProduct]
  simp only [Units.val_zpow_eq_zpow_val, Units.val_mk0]

/-- A simple reflection of the weight changes the sign of the product. -/
theorem sineWeylProduct_simpleReflection [DecidableEq I] (hC : C.IsFiniteType) (ℓ : ℝ) (i : I)
    (y : I → ℤ) :
    sineWeylProduct C ℓ (C.simpleReflection i y) = -sineWeylProduct C ℓ y := by
  have hi : Pi.single i 1 ∈ hC.finite_positiveRoots.toFinset :=
    hC.finite_positiveRoots.mem_toFinset.2
      ⟨C.single_mem_roots i, (Pi.single_nonneg (i := i)).2 zero_le_one⟩
  have hmem : ∀ β ∈ hC.finite_positiveRoots.toFinset.erase (Pi.single i 1),
      C.rootReflection i β ∈ hC.finite_positiveRoots.toFinset.erase (Pi.single i 1) := by
    intro β hβ
    rw [Finset.mem_erase, Set.Finite.mem_toFinset] at hβ ⊢
    refine ⟨fun h => ?_, hC.rootReflection_mem_positiveRoots hβ.2 hβ.1⟩
    have h1 : β = -Pi.single i 1 := by
      rw [← C.rootReflection_rootReflection i β, h, rootReflection_single]
    have h2 := hβ.2.2 i
    rw [h1] at h2
    simp at h2
  rw [sineWeylProduct_eq_prod hC, sineWeylProduct_eq_prod hC, ← Finset.mul_prod_erase _ _ hi,
    ← Finset.mul_prod_erase _ _ hi, ← neg_mul]
  congr 1
  · rw [← form_rootReflection, rootReflection_single, form_neg_left, ← Real.sin_neg]
    push_cast
    ring_nf
  · refine Finset.prod_nbij' (C.rootReflection i) (C.rootReflection i) hmem hmem
      (fun β _ => C.rootReflection_rootReflection i β)
      (fun β _ => C.rootReflection_rootReflection i β) fun β _ => ?_
    rw [form_rootReflection]

/-- For a positive integer `ℓ` the product vanishes if and only if `ℓ` divides `(β, y)` for some
positive root `β`. -/
theorem sineWeylProduct_eq_zero_iff (hC : C.IsFiniteType) {ℓ : ℕ} (hℓ : 0 < ℓ) (y : I → ℤ) :
    sineWeylProduct C ℓ y = 0 ↔ ∃ β ∈ C.positiveRoots, (ℓ : ℤ) ∣ C.form β y := by
  have hℓ' : (ℓ : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hℓ.ne'
  simp only [sineWeylProduct_eq_prod hC, Finset.prod_eq_zero_iff, Set.Finite.mem_toFinset,
    Real.sin_eq_zero_iff]
  refine exists_congr fun β => and_congr_right fun _ => exists_congr fun n => ?_
  rw [eq_div_iff hℓ', mul_comm (n : ℝ), mul_assoc, mul_right_inj' Real.pi_ne_zero, eq_comm,
    mul_comm]
  norm_cast

/-- The entry `S_{0σ}²` of the modular `S`-matrix at level `k` is the square of the product at
`σ + ρ`, up to the factors `4 ^ N` and the constant of Kac and Peterson. -/
theorem projectorTrace_eq [DecidableEq I] (hC : C.IsFiniteType) (k : ℕ) (σ : I → ℤ) :
    projectorTrace C k σ = 4 ^ C.positiveRoots.ncard *
      sineWeylProduct C (C.rootNorm C.highestRoot * (k + C.dualCoxeterNumber) / 2)
        (σ + C.rho) ^ 2 /
      ((k + C.dualCoxeterNumber : ℝ) ^ Fintype.card I * C.cartan.det *
        ∏ i, (C.rootNorm C.highestRoot / (2 * C.d i) : ℝ)) := by
  rw [projectorTrace, sineWeylProduct_eq_prod hC,
    finprod_mem_eq_finite_toFinset_prod _ hC.finite_positiveRoots,
    Set.ncard_eq_toFinset_card _ hC.finite_positiveRoots, ← Finset.prod_const, ← Finset.prod_pow,
    ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun β _ => ?_
  rw [mul_pow, div_div_eq_mul_div]
  norm_num
  ring_nf

end Published3.QuantumGroup.SineWeylProductSanity
