/-
Tests for the square of the Weyl denominator.
-/
import Canon.Lemmas.QuantumInvariant.WeightForm
import Canon.Lemmas.RootSystem.SmallRank
import Canon.Lemmas.RootSystem.WeylDenominator
import Canon.Published.QuantumGroup.WeylProduct
import Canon.Published.RootSystem.WeylDenominator
import Canon.Published3.RootSystem.WeylDenominatorSquare

/-!
# Tests for the square of the Weyl denominator

* In the group ring of the weight lattice it is the square of the Weyl denominator, which is the
  alternating sum `∑ w, sgn(w) e^(w ρ)`.
* If `e^β` is read as the square of `K_β`, it is the square of the product of `K_β⁻¹ - K_β` over the
  positive roots, the denominator of Habiro and Lê.
* At `e^β = ζ ^ (2 (β, y))` it is the square of Weyl's product at the weight `y`.
* For `𝔰𝔩₂` it is `e^α - 2 + e^(-α)`.
* It vanishes at `1`: its coefficients have the sum `0`.
-/

namespace Published3.WeylDenominatorSquareSanity

open _root_.QuantumGroup CartanDatum AddMonoidAlgebra

variable {I k : Type*} [Fintype I] [CommRing k] {C : CartanDatum I}

private theorem weylDenominatorSquare_eq_prod (hC : C.IsFiniteType) :
    weylDenominatorSquare k C =
      ∏ β ∈ hC.finite_positiveRoots.toFinset, (single β 1 - 2 + single (-β) 1) :=
  finprod_mem_eq_finite_toFinset_prod _ _

/-- In the group ring of the weight lattice it is the square of the alternating sum. -/
theorem mapDomain_weylDenominatorSquare [DecidableEq I] (hC : C.IsFiniteType) :
    mapDomain C.toWeight (weylDenominatorSquare ℤ C) = C.weylAlternant C.rho ^ 2 := by
  let ι : AddMonoidAlgebra ℤ (I → ℤ) →+* AddMonoidAlgebra ℤ (I → ℤ) :=
    mapDomainRingHom ℤ (AddMonoidHom.mk' C.toWeight C.toWeight_add)
  have hι : ∀ (γ : I → ℤ) (n : ℤ), ι (single γ n) = single (C.toWeight γ) n :=
    fun γ n => mapDomain_single
  have hsum : ∏ β ∈ hC.finite_positiveRoots.toFinset, single (C.toWeight β) (1 : ℤ) =
      single C.rho 1 ^ 2 := by
    rw [prod_single, Finset.prod_const_one, single_pow, one_pow,
      ← hC.finsum_toWeight_positiveRoots,
      finsum_mem_eq_finite_toFinset_sum _ hC.finite_positiveRoots]
  change ι _ = _
  rw [weylDenominatorSquare_eq_prod hC, map_prod, hC.weylAlternant_rho_eq_prod, mul_pow, ← hsum,
    ← Finset.prod_pow, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun β _ => ?_
  have h1 : single (C.toWeight β) (1 : ℤ) * single (-C.toWeight β) 1 = 1 := by
    rw [single_mul_single, add_neg_cancel, mul_one, one_def]
  rw [map_add, map_sub, hι, hι, toWeight_neg, map_ofNat]
  linear_combination (2 - single (-C.toWeight β) (1 : ℤ)) * h1

/-- In the group ring of the weight lattice it is the square of the Weyl denominator
`e^ρ ∏ (1 - e^(-β))`. -/
theorem mapDomain_weylDenominatorSquare_eq_sq (hC : C.IsFiniteType) :
    mapDomain C.toWeight (weylDenominatorSquare ℤ C) =
      Published.RootSystem.weylDenominator C ^ 2 := by
  classical
  rw [mapDomain_weylDenominatorSquare hC, hC.weylAlternant_rho_eq_weylDenominator]
  rfl

/-- The denominator of Habiro and Lê. -/
theorem map_weylDenominatorSquare {R : Type*} [CommRing R] (hC : C.IsFiniteType)
    (φ : AddMonoidAlgebra k (I → ℤ) →+* R) (K : (I → ℤ) → Rˣ)
    (hK : ∀ β, φ (single β 1) = (K β : R) ^ 2) :
    φ (weylDenominatorSquare k C) =
      (∏ᶠ β ∈ C.positiveRoots, (((K β)⁻¹ : Rˣ) - (K β : R))) ^ 2 := by
  rw [weylDenominatorSquare_eq_prod hC, map_prod,
    finprod_mem_eq_finite_toFinset_prod _ hC.finite_positiveRoots, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun β _ => ?_
  have h1 : φ (single (-β) 1) * (K β : R) ^ 2 = 1 := by
    rw [← hK, ← map_mul, single_mul_single, neg_add_cancel, mul_one, ← one_def, map_one]
  have h2 := (K β).inv_mul
  rw [map_add, map_sub, hK, map_ofNat]
  linear_combination ((K β)⁻¹ : Rˣ) ^ 2 * h1 +
    (2 - φ (single (-β) 1) * (((K β)⁻¹ : Rˣ) * (K β : R) + 1)) * h2

/-- At a weight `y` it is the square of Weyl's product. -/
theorem map_weylDenominatorSquare_eq_weylProduct_sq {K : Type*} [CommRing K] (hC : C.IsFiniteType)
    (ζ : Kˣ) (y : I → ℤ) (φ : AddMonoidAlgebra k (I → ℤ) →+* K)
    (hφ : ∀ β, φ (single β 1) = ((ζ ^ C.form β y : Kˣ) : K) ^ 2) :
    φ (weylDenominatorSquare k C) = Published.QuantumGroup.weylProduct C ζ y ^ 2 := by
  rw [map_weylDenominatorSquare hC φ _ hφ, Published.QuantumGroup.weylProduct,
    finprod_mem_eq_finite_toFinset_prod _ hC.finite_positiveRoots,
    finprod_mem_eq_finite_toFinset_prod _ hC.finite_positiveRoots, ← Finset.prod_pow,
    ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun β _ => ?_
  rw [← zpow_neg, sub_sq_comm]

/-- The value for `𝔰𝔩₂`. -/
theorem weylDenominatorSquare_typeA_one :
    weylDenominatorSquare k (typeA 1) = single ![1] 1 - 2 + single ![-1] 1 := by
  rw [weylDenominatorSquare, positiveRoots_typeA1, finprod_mem_coe_finset, Finset.prod_singleton]
  simp

/-- The sum of the coefficients is zero. -/
theorem lift_one_weylDenominatorSquare [Nonempty I] (hC : C.IsFiniteType) :
    AddMonoidAlgebra.lift k k (I → ℤ) 1 (weylDenominatorSquare k C) = 0 := by
  classical
  obtain ⟨i⟩ := ‹Nonempty I›
  rw [weylDenominatorSquare_eq_prod hC, map_prod]
  refine Finset.prod_eq_zero (i := Pi.single i 1) (hC.finite_positiveRoots.mem_toFinset.2
    ⟨C.single_mem_roots i, Pi.single_nonneg.2 zero_le_one⟩) ?_
  rw [map_add, map_sub, map_ofNat, lift_single, lift_single]
  norm_num

end Published3.WeylDenominatorSquareSanity
