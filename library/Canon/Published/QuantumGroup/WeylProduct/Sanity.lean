/-
Tests for the quantum Weyl product.
-/
import Canon.Published.QuantumGroup.WeylProduct
import Canon.Lemmas.RootSystem.LatticeMem
import Canon.Lemmas.RootSystem.QuantumRatio
import Canon.Lemmas.Tilting.Character.QuantumDimension
import Canon.Lemmas.Tilting.Character.Weyl
import Canon.RootSystem.QuantumDimension
import Mathlib

/-!
# Tests for the quantum Weyl product

* Values in the types `A₁`, `A₂` and `B₂`, and at the parameters `2` and `i`.
* The quotient of the values at `x + ρ` and at `ρ` is the quantum dimension of the simple module of
  dominant highest weight `x`, for a generic parameter. For any parameter, the quantum dimension of
  the Weyl module times the value at `ρ` is the value at `x + ρ`.
* Over a field the product is the alternating sum of the values `ζ ^ (2ρ, w y)` over the Weyl group.
* The product changes its sign under every simple reflection of the weight.
* Over a field it vanishes exactly at the weights `y` for which some positive root `β` has
  `ζ^(2 (β, y)) = 1`, in particular at all weights orthogonal to a root.
-/

namespace Published.QuantumGroup

namespace WeylProductSanity

open _root_.QuantumGroup _root_.QuantumGroup.CartanDatum

/-! ### Values -/

section Values

variable {R : Type*} [CommRing R] (ζ : Rˣ)

/-- Value. In type `A₁` the product at the weight `n` is `ζ^n - ζ^(-n)`. -/
theorem weylProduct_typeA1 (n : ℤ) :
    weylProduct (typeA 1) ζ ![n] = ↑(ζ ^ n) - ↑(ζ ^ (-n)) := by
  have h : (typeA 1).form ![1] ![n] = n := by simp [form, typeA, ofSymm]
  rw [weylProduct, positiveRoots_typeA1, finprod_mem_coe_finset, Finset.prod_singleton, h]

/-- Value. In type `A₂` the product at the weight `(a, b)` has the exponents `a + b`, `b`, `a`. -/
theorem weylProduct_typeA2 (a b : ℤ) :
    weylProduct (typeA 2) ζ ![a, b] =
      (↑(ζ ^ (a + b)) - ↑(ζ ^ (-(a + b)))) *
        ((↑(ζ ^ b) - ↑(ζ ^ (-b))) * (↑(ζ ^ a) - ↑(ζ ^ (-a)))) := by
  have h1 : (typeA 2).form ![1, 1] ![a, b] = a + b := by
    simp [form, typeA, ofSymm, Fin.sum_univ_two]
  have h2 : (typeA 2).form ![0, 1] ![a, b] = b := by
    simp [form, typeA, ofSymm, Fin.sum_univ_two]
  have h3 : (typeA 2).form ![1, 0] ![a, b] = a := by
    simp [form, typeA, ofSymm, Fin.sum_univ_two]
  rw [weylProduct, positiveRoots_typeA2, finprod_mem_coe_finset, Finset.prod_insert (by decide),
    Finset.prod_insert (by decide), Finset.prod_singleton, h1, h2, h3]

/-- Value. In type `B₂`, with the first simple root short, the product at the weight `(a, b)` has
the exponents `2 a + 2 b`, `a + 2 b`, `2 b`, `a`. -/
theorem weylProduct_typeB2 (a b : ℤ) :
    weylProduct typeB2 ζ ![a, b] =
      (↑(ζ ^ (2 * a + 2 * b)) - ↑(ζ ^ (-(2 * a + 2 * b)))) *
        ((↑(ζ ^ (a + 2 * b)) - ↑(ζ ^ (-(a + 2 * b)))) *
          ((↑(ζ ^ (2 * b)) - ↑(ζ ^ (-(2 * b)))) * (↑(ζ ^ a) - ↑(ζ ^ (-a))))) := by
  have h1 : typeB2.form ![2, 1] ![a, b] = 2 * a + 2 * b := by
    simp [form, typeB2, Fin.sum_univ_two]
  have h2 : typeB2.form ![1, 1] ![a, b] = a + 2 * b := by simp [form, typeB2, Fin.sum_univ_two]
  have h3 : typeB2.form ![0, 1] ![a, b] = 2 * b := by simp [form, typeB2, Fin.sum_univ_two]
  have h4 : typeB2.form ![1, 0] ![a, b] = a := by simp [form, typeB2, Fin.sum_univ_two]
  rw [weylProduct, positiveRoots_typeB2, finprod_mem_coe_finset, Finset.prod_insert (by decide),
    Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton,
    h1, h2, h3, h4]

/-- Value. In type `A₁` the product at the weight `3`, for `ζ = 2`, is `8 - 1 / 8`. -/
theorem weylProduct_typeA1_two :
    weylProduct (typeA 1) (Units.mk0 (2 : ℚ) two_ne_zero) ![3] = 63 / 8 := by
  rw [weylProduct_typeA1]
  norm_num [zpow_ofNat]

/-- Value. In type `A₂` the product at `ρ`, for `ζ = 2`, is `(4 - 1 / 4) (2 - 1 / 2)²`. -/
theorem weylProduct_typeA2_two :
    weylProduct (typeA 2) (Units.mk0 (2 : ℚ) two_ne_zero) ![1, 1] = 135 / 16 := by
  rw [weylProduct_typeA2]
  norm_num [zpow_ofNat]

/-- Value. In type `B₂` the product at `ρ`, for `ζ = 2`, is
`(16 - 1 / 16) (8 - 1 / 8) (4 - 1 / 4) (2 - 1 / 2)`. -/
theorem weylProduct_typeB2_two :
    weylProduct typeB2 (Units.mk0 (2 : ℚ) two_ne_zero) ![1, 1] = 722925 / 1024 := by
  rw [weylProduct_typeB2]
  norm_num [zpow_ofNat]

end Values

/-! ### Properties -/

section Properties

variable {I : Type*} [Fintype I] {C : CartanDatum I}

/-- Property. For a generic parameter the quotient of the products at `x + ρ` and at `ρ` is the
quantum dimension of the simple module of dominant highest weight `x`. -/
theorem quantumDimension_eq_weylProduct_div (hC : C.IsSimple) {x : I → ℤ} (hx : C.IsDominant x) :
    C.quantumDimension x =
      weylProduct C (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) (x + C.rho) /
        weylProduct C (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) C.rho := by
  have hfin := hC.1.finite_positiveRoots
  rw [quantumDimension, if_pos ⟨hC, hx⟩, weylProduct, weylProduct,
    finprod_mem_eq_finite_toFinset_prod _ hfin, finprod_mem_eq_finite_toFinset_prod _ hfin,
    finprod_mem_eq_finite_toFinset_prod _ hfin, ← Finset.prod_div_distrib]
  simp only [Units.val_zpow_eq_zpow_val, Units.val_mk0]

/-- Property. For every parameter, the quantum dimension of the Weyl module of dominant highest
weight `x`, the trace of `K_{2ρ}`, times the product at `ρ` is the product at `x + ρ`. -/
theorem trace_mul_weylProduct [DecidableEq I] {k : Type*} [Field k] (ζ : kˣ)
    (hC : C.IsFiniteType) {x : I → ℤ} (hx : C.IsDominant x) :
    LinearMap.trace k (Tilting.WeylModule C k ζ x) (Tilting.WeylModule.action C k ζ x
        (RestrictedUq.K (RootDatum.rootLattice C) k ζ C.twoRho)) *
      weylProduct C ζ C.rho = weylProduct C ζ (x + C.rho) :=
  Tilting.trace_K_twoRho_weylModule_mul_qWeylProduct_of_character_eq C ζ hC hx
    (Tilting.character_weylModule C ζ hC hx)

/-- Property. The product is an alternating sum over the Weyl group. -/
theorem weylProduct_eq_finsum {k : Type*} [Field k] (ζ : kˣ) (hC : C.IsFiniteType) (y : I → ℤ) :
    weylProduct C ζ y = ∑ᶠ w : C.weylGroup,
      (((LinearEquiv.det (w : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)) : ℤˣ) : ℤ) : k) *
        ((ζ ^ C.weight ((w : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)) y) C.twoRho : kˣ) : k) :=
  (C.finsum_weylGroup_zpow_weight_twoRho ζ hC y).symm

/-- Property. The product changes its sign under every simple reflection of the weight. -/
theorem weylProduct_simpleReflection [DecidableEq I] {R : Type*} [CommRing R]
    (hC : C.IsFiniteType) (ζ : Rˣ) (i : I) (y : I → ℤ) :
    weylProduct C ζ (C.simpleReflection i y) = -weylProduct C ζ y := by
  have hfin := hC.finite_positiveRoots
  have hi : Pi.single i 1 ∈ hfin.toFinset :=
    hfin.mem_toFinset.2 ⟨C.single_mem_roots i, fun j => by
      by_cases hj : j = i
      · subst hj
        simp
      · simp [Pi.single_eq_of_ne hj]⟩
  have hmem : ∀ β ∈ hfin.toFinset.erase (Pi.single i 1),
      C.rootReflection i β ∈ hfin.toFinset.erase (Pi.single i 1) := by
    intro β hβ
    rw [Finset.mem_erase, Set.Finite.mem_toFinset] at hβ ⊢
    refine ⟨fun h => ?_, hC.rootReflection_mem_positiveRoots hβ.2 hβ.1⟩
    have h1 : β = -Pi.single i 1 := by
      rw [← C.rootReflection_rootReflection i β, h, rootReflection_single]
    have h2 := hβ.2.2 i
    rw [h1] at h2
    simp at h2
  rw [weylProduct, weylProduct, finprod_mem_eq_finite_toFinset_prod _ hfin,
    finprod_mem_eq_finite_toFinset_prod _ hfin, ← Finset.mul_prod_erase _ _ hi,
    ← Finset.mul_prod_erase _ _ hi, ← neg_mul]
  congr 1
  · rw [← form_rootReflection, rootReflection_single, form_neg_left, neg_neg, neg_sub]
  · exact Finset.prod_nbij' (C.rootReflection i) (C.rootReflection i) hmem hmem
      (fun β _ => C.rootReflection_rootReflection i β)
      (fun β _ => C.rootReflection_rootReflection i β) fun β _ => by rw [form_rootReflection]

/-- Property. Over a field the product vanishes exactly at the weights `y` for which some positive
root `β` has `ζ^(2 (β, y)) = 1`. -/
theorem weylProduct_eq_zero_iff {k : Type*} [Field k] (hC : C.IsFiniteType) (ζ : kˣ)
    (y : I → ℤ) :
    weylProduct C ζ y = 0 ↔ ∃ β ∈ C.positiveRoots, ζ ^ (2 * C.form β y) = 1 := by
  rw [weylProduct, finprod_mem_eq_finite_toFinset_prod _ hC.finite_positiveRoots,
    Finset.prod_eq_zero_iff]
  simp only [Set.Finite.mem_toFinset, sub_eq_zero, Units.val_inj]
  refine exists_congr fun β => and_congr_right fun _ => ?_
  rw [two_mul, zpow_add, zpow_neg, ← mul_eq_one_iff_eq_inv]

/-- Example. The product vanishes at every weight orthogonal to a positive root. -/
theorem weylProduct_eq_zero_of_form_eq_zero {k : Type*} [Field k] (hC : C.IsFiniteType) (ζ : kˣ)
    {β y : I → ℤ} (hβ : β ∈ C.positiveRoots) (h : C.form β y = 0) : weylProduct C ζ y = 0 :=
  (weylProduct_eq_zero_iff hC ζ y).2 ⟨β, hβ, by rw [h, mul_zero, zpow_zero]⟩

/-- Example. In type `A₂` the product at `ρ`, the denominator of Weyl's formula, vanishes for the
fourth root of unity `i`. -/
theorem weylProduct_typeA2_I :
    weylProduct (typeA 2) (Units.mk0 Complex.I Complex.I_ne_zero) ![1, 1] = 0 := by
  rw [weylProduct_typeA2]
  simp

end Properties

end WeylProductSanity

end Published.QuantumGroup
