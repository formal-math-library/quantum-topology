import Canon.RepresentationTheory.QuantumGroup.SlTwo.Braided
import Canon.Lemmas.QuantumSl2.UhRibbon.Formula
import Canon.Models.UhTwoDimRep
import Canon.Models.UhRegular
import Canon.Lemmas.QuantumSl2.RMatrixInverse
import Canon.Lemmas.QuantumSl2.HopfStructureExistence
import Canon.Lemmas.QuantumSl2.TensorPowerFirstOrder
import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.RingTheory.TwoSidedIdeal.Kernel
import Mathlib.RingTheory.TwoSidedIdeal.Operations
import Mathlib.RingTheory.Ideal.Quotient.Defs

noncomputable section

open PowerSeries QuantumSl2 CategoryTheory MonoidalCategory
open QuantumSl2.CompleteModule (hom)

namespace SlTwoBraided.Sanity

/-- `h` in `B_n[[h]]` is the image of `h ∈ ℚ[[h]]`. -/
theorem algebraMap_X (n : ℕ) : algebraMap ℚ⟦X⟧ (Words n)⟦X⟧ X = X := by
  ext k
  simp only [RingHom.algebraMap_toAlgebra', map_X, coeff_X]

/-- Constant scalars commute with the quotient map. -/
theorem mk_C_smul {n : ℕ} (q : ℚ) (w : Words n) :
    (RingQuot.mkAlgHom ℚ⟦X⟧ _ (C (q • w) : (Words n)⟦X⟧) : TensorPower n) =
      (C q : ℚ⟦X⟧) • (RingQuot.mkAlgHom ℚ⟦X⟧ _ (C w : (Words n)⟦X⟧) : TensorPower n) := by
  have hC : (C (algebraMap ℚ (Words n) q) : (Words n)⟦X⟧) = algebraMap ℚ⟦X⟧ _ (C q) := by
    rw [RingHom.algebraMap_toAlgebra', map_C]
  rw [Algebra.smul_def, map_mul, hC, map_mul, AlgHom.commutes, ← Algebra.smul_def]

/-- Every element of `U_h^{⊗̂ n}` coming from `B_n[[h]]` is `c₀ + h c₁ + h² z`. -/
theorem mk_expand {n : ℕ} (f : (Words n)⟦X⟧) : ∃ z : TensorPower n,
    RingQuot.mkAlgHom ℚ⟦X⟧ _ f = RingQuot.mkAlgHom ℚ⟦X⟧ _ (C (coeff 0 f)) +
      (X : ℚ⟦X⟧) • RingQuot.mkAlgHom ℚ⟦X⟧ _ (C (coeff 1 f)) + (X ^ 2 : ℚ⟦X⟧) • z := by
  refine ⟨RingQuot.mkAlgHom ℚ⟦X⟧ _ (mk fun k => coeff (k + 2) f), ?_⟩
  have hf : f = C (coeff 0 f) + algebraMap ℚ⟦X⟧ _ X * C (coeff 1 f) +
      algebraMap ℚ⟦X⟧ _ (X ^ 2) * mk fun k => coeff (k + 2) f := by
    rw [map_pow, algebraMap_X, pow_two, mul_assoc]
    ext k
    rcases k with _ | _ | k <;> simp [coeff_succ_X_mul, coeff_X]
  conv_lhs => rw [hf]
  simp only [map_add, ← Algebra.smul_def, map_smul]

/-- Every element of `U_h^{⊗̂ n}` coming from `B_n[[h]]` is `c₀ + h c₁ + h² c₂ + h³ z`. -/
theorem mk_expand_three {n : ℕ} (f : (Words n)⟦X⟧) : ∃ z : TensorPower n,
    RingQuot.mkAlgHom ℚ⟦X⟧ _ f = RingQuot.mkAlgHom ℚ⟦X⟧ _ (C (coeff 0 f)) +
      (X : ℚ⟦X⟧) • RingQuot.mkAlgHom ℚ⟦X⟧ _ (C (coeff 1 f)) +
      (X ^ 2 : ℚ⟦X⟧) • RingQuot.mkAlgHom ℚ⟦X⟧ _ (C (coeff 2 f)) + (X ^ 3 : ℚ⟦X⟧) • z := by
  refine ⟨RingQuot.mkAlgHom ℚ⟦X⟧ _ (mk fun k => coeff (k + 3) f), ?_⟩
  have hf : f = C (coeff 0 f) + algebraMap ℚ⟦X⟧ _ X * C (coeff 1 f) +
      algebraMap ℚ⟦X⟧ _ (X ^ 2) * C (coeff 2 f) +
      algebraMap ℚ⟦X⟧ _ (X ^ 3) * mk fun k => coeff (k + 3) f := by
    rw [map_pow, map_pow, algebraMap_X]
    ext k
    rcases k with _ | _ | _ | k <;>
      simp [coeff_X_pow_mul', coeff_X]
  conv_lhs => rw [hf]
  simp only [map_add, ← Algebra.smul_def, map_smul]

/-- `(a + h a₁ + h² z)(b + h b₁ + h² z') ≡ ab + h(a₁ b + a b₁)` mod `h²`. -/
theorem mul_expand {A : Type*} [Ring A] [Algebra ℚ⟦X⟧ A] (a a₁ z b b₁ z' : A) :
    ∃ w : A, (a + (X : ℚ⟦X⟧) • a₁ + (X ^ 2 : ℚ⟦X⟧) • z) *
        (b + (X : ℚ⟦X⟧) • b₁ + (X ^ 2 : ℚ⟦X⟧) • z') =
      a * b + (X : ℚ⟦X⟧) • (a₁ * b + a * b₁) + (X ^ 2 : ℚ⟦X⟧) • w :=
  ⟨a₁ * b₁ + z * b + a * z' + (X : ℚ⟦X⟧) • (a₁ * z' + z * b₁) + (X ^ 2 : ℚ⟦X⟧) • (z * z'), by
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_add, pow_two, ← smul_smul]
    abel⟩

/-- `hU_h` as a two-sided ideal; `U_h / hU_h` is where first-order coefficients are reduced. -/
def hIdeal : TwoSidedIdeal Uh :=
  TwoSidedIdeal.mk' {a | ∃ t : Uh, a = (X : ℚ⟦X⟧) • t} ⟨0, by simp⟩
    (fun ⟨s, hs⟩ ⟨t, ht⟩ => ⟨s + t, by rw [hs, ht, smul_add]⟩)
    (fun ⟨s, hs⟩ => ⟨-s, by rw [hs, smul_neg]⟩)
    (fun {x _} ⟨t, ht⟩ => ⟨x * t, by rw [ht, mul_smul_comm]⟩)
    (fun {_ y} ⟨t, ht⟩ => ⟨t * y, by rw [ht, smul_mul_assoc]⟩)

/-- Equality in `U_h / hU_h` is equality modulo `h`. -/
theorem modH_iff {a b : Uh} :
    (a : hIdeal.ringCon.Quotient) = b ↔ ∃ t : Uh, a = b + (X : ℚ⟦X⟧) • t := by
  rw [RingCon.eq, TwoSidedIdeal.rel_iff, hIdeal, TwoSidedIdeal.mem_mk']
  simp only [Set.mem_ofPred_eq, sub_eq_iff_eq_add']

/-- `h t` vanishes modulo `h`. -/
theorem coe_X_smul (t : Uh) : (((X : ℚ⟦X⟧) • t : Uh) : hIdeal.ringCon.Quotient) = 0 := by
  rw [← RingCon.coe_zero, modH_iff]
  exact ⟨t, by rw [zero_add]⟩

/-- `h` acts by zero on `U_h / hU_h`. -/
theorem X_smul_quot (q : hIdeal.ringCon.Quotient) : (X : ℚ⟦X⟧) • q = 0 := by
  induction q using Quotient.inductionOn' with
  | h a => exact coe_X_smul a

/-- An element `b + h c + h² z` is `b` modulo `h`. -/
theorem coe_eq_of_expand {a b c z : Uh} (h : a = b + (X : ℚ⟦X⟧) • c + (X ^ 2 : ℚ⟦X⟧) • z) :
    (a : hIdeal.ringCon.Quotient) = b :=
  modH_iff.2 ⟨c + (X : ℚ⟦X⟧) • z, by rw [h, smul_add, smul_smul, ← pow_two, add_assoc]⟩

/-- `K_i = 1 + h H_i/2 + h² z`. -/
theorem K_expand {n : ℕ} (i : Fin n) : ∃ z, (K i : TensorPower n) = 1 + (X : ℚ⟦X⟧) •
    ((C (1 / 2 : ℚ) : ℚ⟦X⟧) • gen i .H) + (X ^ 2 : ℚ⟦X⟧) • z := by
  obtain ⟨z, hz⟩ := mk_expand (wordExpH i (1 / 2))
  refine ⟨z, ?_⟩
  rw [K, hz]
  have h0 : coeff 0 (wordExpH i (1 / 2)) = 1 := by simp [wordExpH]
  have h1 : coeff 1 (wordExpH i (1 / 2)) = (1 / 2 : ℚ) • FreeAlgebra.ι ℚ (i, Generator.H) := by
    simp [wordExpH]
  rw [h0, h1, mk_C_smul, map_one, map_one]
  rfl

/-- `K_i⁻¹ = 1 - h H_i/2 + h² z`. -/
theorem Kinv_expand {n : ℕ} (i : Fin n) : ∃ z, (Kinv i : TensorPower n) = 1 + (X : ℚ⟦X⟧) •
    ((C (-1 / 2 : ℚ) : ℚ⟦X⟧) • gen i .H) + (X ^ 2 : ℚ⟦X⟧) • z := by
  obtain ⟨z, hz⟩ := mk_expand (wordExpH i (-1 / 2))
  refine ⟨z, ?_⟩
  rw [Kinv, hz]
  have h0 : coeff 0 (wordExpH i (-1 / 2)) = 1 := by simp [wordExpH]
  have h1 : coeff 1 (wordExpH i (-1 / 2)) =
      (-1 / 2 : ℚ) • FreeAlgebra.ι ℚ (i, Generator.H) := by
    simp [wordExpH]
  rw [h0, h1, mk_C_smul, map_one, map_one]
  rfl

/-- The defining relations lie in the relation ideal. -/
theorem mem_relationIdeal {r : (Words 1)⟦X⟧} (hr : r ∈ relations 1) : r ∈ relationIdeal 1 :=
  (le_iInf fun _ => le_sup_left : TwoSidedIdeal.span (relations 1) ≤ relationIdeal 1)
    (TwoSidedIdeal.subset_span hr)

/-- `E F - F E = (K - K⁻¹)/(v - v⁻¹) ≡ H` modulo `h`. -/
theorem E_mul_F_modH : ∃ t : Uh, gen 0 .E * gen 0 .F = gen 0 .F * gen 0 .E + gen 0 .H +
    (X : ℚ⟦X⟧) • t := by
  have hrel : RingQuot.mkAlgHom ℚ⟦X⟧ (fun a b : (Words 1)⟦X⟧ => a - b ∈ relationIdeal 1)
      (wordGen 0 .E * wordGen 0 .F - wordGen 0 .F * wordGen 0 .E) =
      RingQuot.mkAlgHom ℚ⟦X⟧ _ (cartanQuotient 0) :=
    RingQuot.mkAlgHom_rel _ (mem_relationIdeal (Or.inl ⟨0, Or.inr (Or.inr rfl)⟩))
  obtain ⟨z, hz⟩ := mk_expand (cartanQuotient (0 : Fin 1))
  have h0 : coeff 0 (cartanQuotient (0 : Fin 1)) = FreeAlgebra.ι ℚ (0, Generator.H) := by
    have hv : coeff 1 vDiff = 1 := by norm_num [vDiff]
    have hi : coeff 0 (mk fun k => coeff (k + 1) vDiff)⁻¹ = 1 := by
      rw [coeff_zero_eq_constantCoeff_apply, constantCoeff_inv,
        ← coeff_zero_eq_constantCoeff_apply, coeff_mk, zero_add, hv, inv_one]
    rw [cartanQuotient, Algebra.smul_def, RingHom.algebraMap_toAlgebra']
    simp only [coeff_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton, coeff_map, hi,
      map_one, one_mul, coeff_mk, zero_add, map_sub]
    simp [wordExpH]
    rw [← sub_smul]
    norm_num
  refine ⟨RingQuot.mkAlgHom ℚ⟦X⟧ _ (C (coeff 1 (cartanQuotient (0 : Fin 1)))) +
    (X : ℚ⟦X⟧) • z, ?_⟩
  rw [map_sub, hz, h0, sub_eq_iff_eq_add'] at hrel
  rw [map_mul, map_mul] at hrel
  simp only [gen]
  rw [hrel, smul_add, smul_smul, ← pow_two]
  simp only [wordGen]
  abel

/-- `F H - H F = 2F` in `U_h`. -/
theorem F_mul_H_sub :
    (gen 0 .F * gen 0 .H - gen 0 .H * gen 0 .F : Uh) = gen 0 .F + gen 0 .F := by
  have hrel : RingQuot.mkAlgHom ℚ⟦X⟧ (fun a b : (Words 1)⟦X⟧ => a - b ∈ relationIdeal 1)
      (wordGen 0 .H * wordGen 0 .F - wordGen 0 .F * wordGen 0 .H + 2 * wordGen 0 .F) =
      RingQuot.mkAlgHom ℚ⟦X⟧ _ 0 := by
    apply RingQuot.mkAlgHom_rel
    rw [sub_zero]
    exact mem_relationIdeal (Or.inl ⟨0, Or.inr (Or.inl rfl)⟩)
  rw [map_add, map_sub, map_mul, map_mul, map_mul, map_ofNat, map_zero, two_mul] at hrel
  simp only [gen]
  rw [← sub_eq_zero, ← neg_eq_zero.2 hrel]
  abel

/-- Characterisation (classical limit): `R_{ij} ≡ 1 + h (H_i H_j / 4 + F_i E_j)` mod `h²`, the
classical r-matrix of `sl₂` in Habiro's normalisation. Catches `E ⊗ F` for `F ⊗ E`, `D` built
with `h/2` or dropped, and a θ-sum missing its `m = 0` term.
Catalogue: qt-def-universal-r-matrix-2. -/
theorem coeff_rMatrixWord {n : ℕ} (i j : Fin n) : coeff 0 (rMatrixWord i j) = 1 ∧
    coeff 1 (rMatrixWord i j) = (1 / 4 : ℚ) • (FreeAlgebra.ι ℚ (i, Generator.H) *
      FreeAlgebra.ι ℚ (j, Generator.H)) + FreeAlgebra.ι ℚ (i, .F) * FreeAlgebra.ι ℚ (j, .E) := by
  have h0 : balancedFactorial vUnit 0 = 1 := by simp [balancedFactorial]
  have h1 : balancedFactorial vUnit 1 = 1 := by simp [balancedFactorial, balancedInt]
  constructor <;>
    simp [rMatrixWord, cartanWord, thetaWord, thetaCoeff, coeff_mul, h0, h1,
      Finset.Nat.sum_antidiagonal_succ, Finset.sum_range_succ, vDiff, coeff_one,
      Nat.choose_zero_succ, Nat.choose_succ_self]
  norm_num [add_comm]

/-- Characterisation: `R⁻¹_{ij} ≡ 1 - h (H_i H_j / 4 + F_i E_j)` mod `h²`. Catches a missing
`(-1)^m`, and `D` instead of `D⁻¹` in `R⁻¹`. Catalogue: qt-def-universal-r-matrix-2. -/
theorem coeff_rMatrixInvWord {n : ℕ} (i j : Fin n) : coeff 0 (rMatrixInvWord i j) = 1 ∧
    coeff 1 (rMatrixInvWord i j) = -((1 / 4 : ℚ) • (FreeAlgebra.ι ℚ (i, Generator.H) *
      FreeAlgebra.ι ℚ (j, Generator.H)) + FreeAlgebra.ι ℚ (i, .F) * FreeAlgebra.ι ℚ (j, .E)) := by
  have h0 : balancedFactorial vUnit 0 = 1 := by simp [balancedFactorial]
  have h1 : balancedFactorial vUnit 1 = 1 := by simp [balancedFactorial, balancedInt]
  constructor <;>
    simp [rMatrixInvWord, cartanWord, thetaWord, thetaInvCoeff, coeff_mul, h0, h1,
      Finset.Nat.sum_antidiagonal_succ, Finset.sum_range_succ, vDiff, coeff_one,
      Nat.choose_zero_succ, Nat.choose_succ_self, neg_div, neg_smul]
  norm_num [add_comm, neg_div, neg_smul]

/-- Characterisation (q-exponential inversion): the coefficient series of `R` and `R⁻¹` multiply
to `1` in h-degrees `1` and `2`, i.e. `Σ_{i+j=m} c_i c'_j = 0` for `m = 1, 2` (the θ-factors of
`R R⁻¹` commute, `F ⊗ E` being a single variable). Catches `v^{+m(m-1)/2}` in `R⁻¹` (or
`v^{-m(m-1)/2}` in `R`), a missing `(-1)^m`, and the unbalanced factorial `[m]_q!`.
Catalogue: qt-def-universal-r-matrix-2. -/
theorem thetaCoeff_mul_thetaInvCoeff :
    thetaCoeff 0 * thetaInvCoeff 1 + thetaCoeff 1 * thetaInvCoeff 0 = 0 ∧
    thetaCoeff 0 * thetaInvCoeff 2 + thetaCoeff 1 * thetaInvCoeff 1 +
      thetaCoeff 2 * thetaInvCoeff 0 = 0 := by
  have h0 : balancedFactorial vUnit 0 = 1 := by simp [balancedFactorial]
  have h1 : balancedFactorial vUnit 1 = 1 := by simp [balancedFactorial, balancedInt]
  have h2 : balancedFactorial vUnit 2 = (vUnit : ℚ⟦X⟧) + ((vUnit⁻¹ : ℚ⟦X⟧ˣ) : ℚ⟦X⟧) := by
    have ha : Int.natAbs 2 = 2 := rfl
    simp [balancedFactorial, balancedInt, Finset.prod_range_succ, Finset.sum_range_succ,
      ha]
  have hu : constantCoeff ((vUnit : ℚ⟦X⟧) + ((vUnit⁻¹ : ℚ⟦X⟧ˣ) : ℚ⟦X⟧)) ≠ 0 := by
    show constantCoeff (rescale (1 / 2 : ℚ) (exp ℚ) + rescale (-1 / 2 : ℚ) (exp ℚ)) ≠ 0
    rw [map_add, ← coeff_zero_eq_constantCoeff_apply, ← coeff_zero_eq_constantCoeff_apply,
      coeff_rescale, coeff_rescale, coeff_exp]
    norm_num
  have h := PowerSeries.mul_inv_cancel _ hu
  have c0 : Nat.choose 0 2 = 0 := rfl
  have c1 : Nat.choose 1 2 = 0 := rfl
  have c2 : Nat.choose 2 2 = 1 := rfl
  simp only [thetaCoeff, thetaInvCoeff, c0, c1, c2, h0, h1, h2, pow_zero, pow_one, Units.val_one,
    inv_one, mul_one, one_mul]
  constructor
  · ring
  · linear_combination vDiff ^ 2 * h

/-- The first-order expansion of `R_{ij}` in `U_h^{⊗̂ 2}`. -/
theorem rMatrix_expand (i j : Fin 2) : ∃ z, rMatrix i j = 1 + (X : ℚ⟦X⟧) •
    ((C (1 / 4 : ℚ) : ℚ⟦X⟧) • (gen i .H * gen j .H) + gen i .F * gen j .E) +
      (X ^ 2 : ℚ⟦X⟧) • z := by
  obtain ⟨z, hz⟩ := mk_expand (rMatrixWord i j)
  refine ⟨z, ?_⟩
  rw [rMatrix, hz, (coeff_rMatrixWord i j).1, (coeff_rMatrixWord i j).2]
  simp only [map_add, mk_C_smul, map_one, map_mul, gen, wordGen]

/-- The first-order expansion of `R⁻¹_{ij}` in `U_h^{⊗̂ 2}`. -/
theorem rMatrixInv_expand (i j : Fin 2) : ∃ z, rMatrixInv i j = 1 + (X : ℚ⟦X⟧) •
    -((C (1 / 4 : ℚ) : ℚ⟦X⟧) • (gen i .H * gen j .H) + gen i .F * gen j .E) +
      (X ^ 2 : ℚ⟦X⟧) • z := by
  obtain ⟨z, hz⟩ := mk_expand (rMatrixInvWord i j)
  refine ⟨z, ?_⟩
  rw [rMatrixInv, hz, (coeff_rMatrixInvWord i j).1, (coeff_rMatrixInvWord i j).2]
  simp only [map_neg, map_add, mk_C_smul, map_one, map_mul, gen, wordGen]

/-- Characterisation (q-exponential inversion in every degree): the coefficient sequences of `Θ`
and of `Θ⁻¹` are inverse to each other for the convolution product, in both orders:
`Σ_{s ≤ m} c_s c'_{m-s} = δ_{m,0}` for every `m`, not only for `m ≤ 2`. Catches a wrong exponent
of `v` or a wrong sign in any single degree of either sequence.
Catalogue: qt-def-universal-r-matrix-2. -/
theorem sum_thetaCoeff_mul_thetaInvCoeff (m : ℕ) :
    (∑ s ∈ Finset.range (m + 1), thetaCoeff s * thetaInvCoeff (m - s) =
      if m = 0 then 1 else 0) ∧
    ∑ s ∈ Finset.range (m + 1), thetaInvCoeff s * thetaCoeff (m - s) =
      if m = 0 then 1 else 0 :=
  ⟨QuantumSl2.sum_thetaCoeff_mul_thetaInvCoeff m, QuantumSl2.sum_thetaInvCoeff_mul_thetaCoeff m⟩

/-- Characterisation (recursion in every degree): `c_0 = 1` and
`c_{m+1} [m+1] = v^m (v - v⁻¹) c_m`. As `[m+1]` is invertible in `ℚ⟦h⟧` this determines every
`c_m`, and it tells `v^{m(m-1)/2} = v^{0 + 1 + ⋯ + (m-1)}` from `v^{-m(m-1)/2}` and from
`v^{m(m+1)/2}` without reference to `Θ⁻¹`. Catalogue: qt-def-universal-r-matrix-2. -/
theorem thetaCoeff_recursion (m : ℕ) : thetaCoeff 0 = 1 ∧
    thetaCoeff (m + 1) * balancedInt vUnit ((m : ℤ) + 1) =
      (vUnit : ℚ⟦X⟧) ^ m * ((vUnit : ℚ⟦X⟧) - ((vUnit⁻¹ : ℚ⟦X⟧ˣ) : ℚ⟦X⟧)) * thetaCoeff m := by
  rw [← vDiff_eq_sub]
  exact ⟨thetaCoeff_zero, thetaCoeff_succ m⟩

/-- Value (classical limit in every degree): `c_m` starts in degree `m` with `h^m / m!`, so that
`Θ ≡ Σ_m h^m F^m ⊗ E^m / m!`, the exponential of `h F ⊗ E`, to leading order.
Catalogue: qt-def-universal-r-matrix-2. -/
theorem coeff_thetaCoeff (m : ℕ) : (∀ k < m, coeff k (thetaCoeff m) = 0) ∧
    coeff m (thetaCoeff m) = 1 / (m.factorial : ℚ) :=
  ⟨X_pow_dvd_iff.1 (X_pow_dvd_thetaCoeff m), coeff_thetaCoeff_self m⟩

/-- Characterisation (every order in `h`): on two different factors of the completed tensor
power, `R_{ij}` and `R⁻¹_{ij}` are inverse to each other, `R R⁻¹ = 1 = R⁻¹ R`: modulo every
`J + (h^N)` the θ-sums are finite, the two factors commute, the coefficient sequences are inverse
for the convolution, and `exp(h H ⊗ H / 4) exp(-h H ⊗ H / 4) = 1`.
Catalogue: qt-def-universal-r-matrix-2. -/
theorem rMatrix_mul_rMatrixInv {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    rMatrix i j * rMatrixInv i j = 1 ∧ rMatrixInv i j * rMatrix i j = 1 :=
  ⟨QuantumSl2.rMatrix_mul_rMatrixInv hij, QuantumSl2.rMatrixInv_mul_rMatrix hij⟩

/-- The `h²`-coefficient of the `R`-word. -/
theorem coeff_two_rMatrixWord {n : ℕ} (i j : Fin n) :
    coeff 2 (rMatrixWord i j) = (1 / 32 : ℚ) • (FreeAlgebra.ι ℚ (i, Generator.H) *
        FreeAlgebra.ι ℚ (j, Generator.H)) ^ 2 +
      (1 / 4 : ℚ) • (FreeAlgebra.ι ℚ (i, Generator.H) * FreeAlgebra.ι ℚ (j, Generator.H) *
        (FreeAlgebra.ι ℚ (i, .F) * FreeAlgebra.ι ℚ (j, .E))) +
      (1 / 2 : ℚ) • (FreeAlgebra.ι ℚ (i, .F) ^ 2 * FreeAlgebra.ι ℚ (j, .E) ^ 2) := by
  have h0 : balancedFactorial vUnit 0 = 1 := by simp [balancedFactorial]
  have h1 : balancedFactorial vUnit 1 = 1 := by simp [balancedFactorial, balancedInt]
  have c2 : coeff 2 (thetaCoeff 2) = 1 / 2 := by
    rw [QuantumSl2.coeff_thetaCoeff_self]
    norm_num
  have c1 : thetaCoeff 1 = vDiff := by simp [thetaCoeff, h1]
  have c0 : thetaCoeff 0 = 1 := QuantumSl2.thetaCoeff_zero
  simp [rMatrixWord, cartanWord, thetaWord, coeff_mul, c0, c1, c2,
    Finset.Nat.sum_antidiagonal_succ, Finset.sum_range_succ, vDiff, coeff_one]
  have e1 : (((2 : ℚ) ^ 2)⁻¹ - (-1 / 2) ^ 2) / 2 = 0 := by norm_num
  have e2 : ((2 : ℚ)⁻¹ - -1 / 2) = 1 := by norm_num
  have e3 : ((4 : ℚ) ^ 2)⁻¹ / 2 = 32⁻¹ := by norm_num
  rw [e1, e2, e3, zero_smul, one_smul, zero_add]
  abel

/-- The `h²`-coefficient of the `R⁻¹`-word. -/
theorem coeff_two_rMatrixInvWord {n : ℕ} (i j : Fin n) :
    coeff 2 (rMatrixInvWord i j) = (1 / 32 : ℚ) • (FreeAlgebra.ι ℚ (i, Generator.H) *
        FreeAlgebra.ι ℚ (j, Generator.H)) ^ 2 +
      (1 / 4 : ℚ) • (FreeAlgebra.ι ℚ (i, .F) * FreeAlgebra.ι ℚ (j, .E) *
        (FreeAlgebra.ι ℚ (i, Generator.H) * FreeAlgebra.ι ℚ (j, Generator.H))) +
      (1 / 2 : ℚ) • (FreeAlgebra.ι ℚ (i, .F) ^ 2 * FreeAlgebra.ι ℚ (j, .E) ^ 2) := by
  have h0 : balancedFactorial vUnit 0 = 1 := by simp [balancedFactorial]
  have h1 : balancedFactorial vUnit 1 = 1 := by simp [balancedFactorial, balancedInt]
  have c1 : thetaInvCoeff 1 = -vDiff := by simp [thetaInvCoeff, h1]
  have c0 : thetaInvCoeff 0 = 1 := by simp [thetaInvCoeff, h0]
  have c2 : coeff 2 (thetaInvCoeff 2) = 1 / 2 := by
    have d1 : thetaCoeff 1 = vDiff := by simp [thetaCoeff, h1]
    have h := QuantumSl2.sum_thetaCoeff_mul_thetaInvCoeff 2
    rw [if_neg (by norm_num), Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one, QuantumSl2.thetaCoeff_zero, d1, c1, c0] at h
    have h' : thetaInvCoeff 2 = vDiff * vDiff - thetaCoeff 2 := by linear_combination h
    rw [h', map_sub, QuantumSl2.coeff_thetaCoeff_self]
    simp [coeff_mul, Finset.Nat.sum_antidiagonal_succ, vDiff]
    norm_num
  simp [rMatrixInvWord, cartanWord, thetaWord, coeff_mul, c0, c1, c2,
    Finset.Nat.sum_antidiagonal_succ, Finset.sum_range_succ, vDiff, coeff_one]
  have e1 : (((2 : ℚ) ^ 2)⁻¹ - (-1 / 2) ^ 2) / 2 = 0 := by norm_num
  have e2 : (-1 / 4 : ℚ) • ((-1 / 2 : ℚ) - 2⁻¹) • (FreeAlgebra.ι ℚ (i, Generator.F) *
      FreeAlgebra.ι ℚ (j, Generator.E) * (FreeAlgebra.ι ℚ (i, Generator.H) *
        FreeAlgebra.ι ℚ (j, Generator.H))) = (4⁻¹ : ℚ) • (FreeAlgebra.ι ℚ (i, Generator.F) *
      FreeAlgebra.ι ℚ (j, Generator.E) * (FreeAlgebra.ι ℚ (i, Generator.H) *
        FreeAlgebra.ι ℚ (j, Generator.H))) := by
    rw [smul_smul]
    norm_num
  have e3 : ((-1 / 4 : ℚ)) ^ 2 / 2 = 32⁻¹ := by norm_num
  rw [e1, e2, e3, zero_smul, neg_zero, zero_add, add_assoc]

/-- Characterisation (second order in `h`): `R_{ij} = 1 + h r₁ + h² r₂ + h³ z` with
`r₁ = H_i H_j / 4 + F_i E_j` and
`r₂ = (H_i H_j)² / 32 + (H_i H_j)(F_i E_j) / 4 + F_i² E_j² / 2`. The first term of `r₂` is the
`h²`-term `(H_i H_j / 4)² / 2!` of the exponential `D`, the second has the Cartan factor to the
left of the `θ`-factor, and the third is the leading term `h² / 2` of `c_2`.
Catalogue: qt-def-universal-r-matrix-2. -/
theorem rMatrix_expand_two (i j : Fin 2) : ∃ z, rMatrix i j = 1 + (X : ℚ⟦X⟧) •
    ((C (1 / 4 : ℚ) : ℚ⟦X⟧) • (gen i .H * gen j .H) + gen i .F * gen j .E) +
    (X ^ 2 : ℚ⟦X⟧) • ((C (1 / 32 : ℚ) : ℚ⟦X⟧) • (gen i .H * gen j .H) ^ 2 +
      (C (1 / 4 : ℚ) : ℚ⟦X⟧) • (gen i .H * gen j .H * (gen i .F * gen j .E)) +
      (C (1 / 2 : ℚ) : ℚ⟦X⟧) • (gen i .F ^ 2 * gen j .E ^ 2)) + (X ^ 3 : ℚ⟦X⟧) • z := by
  obtain ⟨z, hz⟩ := mk_expand_three (rMatrixWord i j)
  refine ⟨z, ?_⟩
  rw [rMatrix, hz, (coeff_rMatrixWord i j).1, (coeff_rMatrixWord i j).2, coeff_two_rMatrixWord]
  simp only [map_add, mk_C_smul, map_one, map_mul, map_pow, gen, wordGen]

/-- Characterisation (second order in `h`): `R⁻¹_{ij} = 1 - h r₁ + h² r₂' + h³ z` with
`r₂' = (H_i H_j)² / 32 + (F_i E_j)(H_i H_j) / 4 + F_i² E_j² / 2`: here the Cartan factor stands to
the right of the `θ`-factor. Catalogue: qt-def-universal-r-matrix-2. -/
theorem rMatrixInv_expand_two (i j : Fin 2) : ∃ z, rMatrixInv i j = 1 + (X : ℚ⟦X⟧) •
    -((C (1 / 4 : ℚ) : ℚ⟦X⟧) • (gen i .H * gen j .H) + gen i .F * gen j .E) +
    (X ^ 2 : ℚ⟦X⟧) • ((C (1 / 32 : ℚ) : ℚ⟦X⟧) • (gen i .H * gen j .H) ^ 2 +
      (C (1 / 4 : ℚ) : ℚ⟦X⟧) • (gen i .F * gen j .E * (gen i .H * gen j .H)) +
      (C (1 / 2 : ℚ) : ℚ⟦X⟧) • (gen i .F ^ 2 * gen j .E ^ 2)) + (X ^ 3 : ℚ⟦X⟧) • z := by
  obtain ⟨z, hz⟩ := mk_expand_three (rMatrixInvWord i j)
  refine ⟨z, ?_⟩
  rw [rMatrixInv, hz, (coeff_rMatrixInvWord i j).1, (coeff_rMatrixInvWord i j).2,
    coeff_two_rMatrixInvWord]
  simp only [map_neg, map_add, mk_C_smul, map_one, map_mul, map_pow, gen, wordGen]

/-- The scalar `1/4`. -/
abbrev q4 : ℚ⟦X⟧ := C (1 / 4 : ℚ)

/-- Characterisation: `r ≡ K - h(H K H/4 + E K F K)` mod `h²` (so `r ≡ 1 + h(H/2 - H²/4 - EF)`,
acting on the highest weight vector of `V_n` by `1 - h n(n+2)/4`). Catches `K⁻¹` for `K`, and
`R` for `R_{21}` (which gives `-F K K⁻¹ E`). Catalogue: qt-def-ribbon-element-3. -/
theorem ribbonElement_expand (S : HopfStructure) : ∃ z : Uh, S.ribbonElement = K 0 +
    (X : ℚ⟦X⟧) • (q4 • (gen 0 .H * K 0 * -gen 0 .H) + gen 0 .E * K 0 * -(gen 0 .F * K 0)) +
      (X ^ 2 : ℚ⟦X⟧) • z := by
  obtain ⟨z, hz⟩ := rMatrix_expand 1 0
  refine ⟨S.bimod z (K 0), ?_⟩
  rw [HopfStructure.ribbonElement, hz]
  simp only [map_add, map_one, map_smul, map_mul, LinearMap.add_apply, LinearMap.smul_apply,
    Module.End.one_apply, Module.End.mul_apply, S.bimod_left, S.bimod_right, S.antipode_H,
    S.antipode_F, LinearMap.mulLeft_apply, LinearMap.mulRight_apply, MulOpposite.unop_op, q4]

/-- Characterisation: `r⁻¹ ≡ K + h(H K H/4 + F K K⁻¹ E)` mod `h²`. Catches `R` for `R⁻¹`.
Catalogue: qt-def-ribbon-element-3. -/
theorem ribbonElementInv_expand (S : HopfStructure) : ∃ z : Uh, S.ribbonElementInv = K 0 +
    (X : ℚ⟦X⟧) • -(q4 • (gen 0 .H * (K 0 * -gen 0 .H)) + gen 0 .F * (K 0 * -(Kinv 0 * gen 0 .E))) +
      (X ^ 2 : ℚ⟦X⟧) • z := by
  obtain ⟨z, hz⟩ := rMatrixInv_expand 0 1
  refine ⟨S.bimod z (K 0), ?_⟩
  rw [HopfStructure.ribbonElementInv, hz]
  simp only [map_add, map_one, map_smul, map_mul, map_neg, LinearMap.add_apply,
    LinearMap.smul_apply, LinearMap.neg_apply, Module.End.one_apply, Module.End.mul_apply,
    S.bimod_left, S.bimod_right, S.antipode_H, S.antipode_E, LinearMap.mulLeft_apply,
    LinearMap.mulRight_apply, MulOpposite.unop_op, q4]

/-- Characterisation: `κ = u r⁻¹ ≡ K + h(u₁ K + r⁻¹₁)` mod `h²` with
`u₁ = -H²/4 - K⁻¹E S(K⁻¹) F K` the first-order term of `u = Σ S(β)α`, written as it arises
(reduced to `κ ≡ K⁻¹` by `ribbonGrouplike_eq_Kinv_modSq`). Catches `κ = u r`.
Catalogue: qt-def-ribbon-element-3. -/
theorem ribbonGrouplike_expand (S : HopfStructure) : ∃ z : Uh, S.ribbonGrouplike = K 0 +
    (X : ℚ⟦X⟧) • ((-(q4 • (-gen 0 .H * -gen 0 .H)) +
      -(-(Kinv 0 * gen 0 .E) * (S.antipode (Kinv 0)).unop * -(gen 0 .F * K 0))) * K 0 +
      -(q4 • (gen 0 .H * (K 0 * -gen 0 .H)) + gen 0 .F * (K 0 * -(Kinv 0 * gen 0 .E)))) +
      (X ^ 2 : ℚ⟦X⟧) • z := by
  obtain ⟨z, hz⟩ := rMatrix_expand 0 1
  obtain ⟨z', hz'⟩ := ribbonElementInv_expand S
  have hu : (S.antipode (S.bimod (rMatrix 0 1) 1)).unop = 1 + (X : ℚ⟦X⟧) •
      (-(q4 • (-gen 0 .H * -gen 0 .H)) + -(-(Kinv 0 * gen 0 .E) *
        (S.antipode (Kinv 0)).unop * -(gen 0 .F * K 0))) +
      (X ^ 2 : ℚ⟦X⟧) • (S.antipode (S.bimod z 1)).unop := by
    rw [hz]
    simp only [map_add, map_one, map_smul, map_mul, map_neg, LinearMap.add_apply,
      LinearMap.smul_apply, Module.End.one_apply, Module.End.mul_apply, S.bimod_left,
      S.bimod_right, S.antipode_H, S.antipode_E, S.antipode_F, LinearMap.mulLeft_apply,
      LinearMap.mulRight_apply, MulOpposite.unop_op, MulOpposite.unop_add, MulOpposite.unop_one,
      MulOpposite.unop_smul, MulOpposite.unop_mul, MulOpposite.unop_neg, MulOpposite.op_neg,
      one_mul, q4]
    simp only [smul_add, smul_neg, pow_two, ← smul_smul]
  rw [HopfStructure.ribbonGrouplike, hu, hz']
  obtain ⟨w, hw⟩ := mul_expand (1 : Uh) ((-(q4 • (-gen 0 .H * -gen 0 .H)) +
      -(-(Kinv 0 * gen 0 .E) * (S.antipode (Kinv 0)).unop * -(gen 0 .F * K 0))))
    (S.antipode (S.bimod z 1)).unop (K 0)
    (-(q4 • (gen 0 .H * (K 0 * -gen 0 .H)) + gen 0 .F * (K 0 * -(Kinv 0 * gen 0 .E)))) z'
  exact ⟨w, by rw [hw, one_mul, one_mul]⟩

/-- `κ ≡ K⁻¹` mod `h²` (the source's `κ = K⁻¹` to first order). The first-order term of
`ribbonGrouplike_expand` reduces modulo `h` to `F E - E F = -H` (using `K ≡ K⁻¹ ≡ S(K⁻¹) ≡ 1`
and `[E, F] ≡ H`), and `K - hH ≡ K⁻¹`. Catches `κ = u r` and `r` built with `K⁻¹`.
Catalogue: qt-def-ribbon-element-3. -/
theorem ribbonGrouplike_eq_Kinv_modSq (S : HopfStructure) :
    ∃ z : Uh, S.ribbonGrouplike = Kinv 0 + (X ^ 2 : ℚ⟦X⟧) • z := by
  obtain ⟨z, hz⟩ := ribbonGrouplike_expand S
  obtain ⟨kr, hK⟩ := K_expand (0 : Fin 1)
  obtain ⟨ki, hKi⟩ := Kinv_expand (0 : Fin 1)
  have hSKi : (S.antipode (Kinv 0)).unop = 1 + (X : ℚ⟦X⟧) •
      ((C (-1 / 2 : ℚ) : ℚ⟦X⟧) • -gen 0 .H) + (X ^ 2 : ℚ⟦X⟧) • (S.antipode ki).unop := by
    rw [hKi]
    simp only [map_add, map_one, map_smul, S.antipode_H, MulOpposite.unop_add,
      MulOpposite.unop_one, MulOpposite.unop_smul, MulOpposite.unop_op]
  have hEF : ((gen 0 .E * gen 0 .F : Uh) : hIdeal.ringCon.Quotient) =
      ((gen 0 .F * gen 0 .E + gen 0 .H : Uh) : hIdeal.ringCon.Quotient) :=
    modH_iff.2 E_mul_F_modH
  obtain ⟨t, ht⟩ : ∃ t : Uh, ((-(q4 • (-gen 0 .H * -gen 0 .H)) +
      -(-(Kinv 0 * gen 0 .E) * (S.antipode (Kinv 0)).unop * -(gen 0 .F * K 0))) * K 0 +
      -(q4 • (gen 0 .H * (K 0 * -gen 0 .H)) + gen 0 .F * (K 0 * -(Kinv 0 * gen 0 .E)))) =
      -gen 0 .H + (X : ℚ⟦X⟧) • t := by
    rw [← modH_iff]
    push_cast [coe_eq_of_expand hK, coe_eq_of_expand hKi, coe_eq_of_expand hSKi] at hEF ⊢
    simp only [mul_one, one_mul, neg_mul, mul_neg, neg_neg, smul_neg, hEF]
    abel
  refine ⟨kr - ki + t + z, ?_⟩
  rw [hz, ht, hK, hKi, show (C (-1 / 2 : ℚ) : ℚ⟦X⟧) = C (1 / 2) - 1 by
    rw [← map_one C, ← map_sub]; norm_num]
  simp only [smul_add, smul_neg, smul_sub, smul_smul, mul_sub, mul_one, sub_smul, pow_two]
  abel

/-- Example: Hopf structure maps exist, so the ribbon element and `κ` are elements of `U_h`; for
the standard maps neither is trivial, `r` and `κ` acting on the two-dimensional representation
with the `h`-coefficients `-3/4` and `-1/2` on the highest weight vector.
Catalogue: qt-def-ribbon-element-3. -/
theorem standard_ribbon_firstOrder :
    UhTensorPowerRep.firstOrder 1 HopfStructure.standard.ribbonElement 0 0 = -3 / 4 ∧
      UhTensorPowerRep.firstOrder 1 HopfStructure.standard.ribbonGrouplike 0 0 = -1 / 2 := by
  obtain ⟨z, hz⟩ := ribbonElement_expand HopfStructure.standard
  obtain ⟨w, hw⟩ := ribbonGrouplike_eq_Kinv_modSq HopfStructure.standard
  constructor
  · rw [hz]
    simp [q4, UhTensorPowerRep.firstOrder_add, UhTensorPowerRep.firstOrder_K,
      UhTensorPowerRep.firstOrder_X_smul, UhTensorPowerRep.firstOrder_X_sq_smul,
      UhTensorPowerRep.tensorRepModH_smul, UhTensorPowerRep.tensorRepModH_gen,
      UhTensorPowerRep.tensorRepModH_K, UhTensorPowerRep.genMatrix, UhTwoDimRep.genMatrix]
    norm_num
  · rw [hw]
    simp [UhTensorPowerRep.firstOrder_add, UhTensorPowerRep.firstOrder_Kinv,
      UhTensorPowerRep.firstOrder_X_sq_smul, UhTensorPowerRep.genMatrix, UhTwoDimRep.genMatrix]

/-- Characterisation: the transmuted antipode fixes `1` mod `h²` (`S̲(1) = Σ β ε(α) = 1`); the
first-order terms of `u⁻¹` and of `R_{21}` cancel. Catches `R` for `R_{21}` and `u` for `u⁻¹`.
Catalogue: qt-def-transmuted-antipode-of-uh-sl2. -/
theorem twistedAntipode_one_expand (S : HopfStructure) :
    ∃ z : Uh, S.twistedAntipode 1 = 1 + (X ^ 2 : ℚ⟦X⟧) • z := by
  obtain ⟨z, hz⟩ := rMatrix_expand 1 0
  obtain ⟨z₁, hz₁⟩ := rMatrixInv_expand 1 0
  let P : Uh →ₗ[ℚ⟦X⟧] Uh :=
    q4 • (LinearMap.mulLeft ℚ⟦X⟧ (gen 0 .H : Uh) ∘ₗ LinearMap.mulRight ℚ⟦X⟧ (-gen 0 .H : Uh)) +
      LinearMap.mulLeft ℚ⟦X⟧ (gen 0 .E : Uh) ∘ₗ LinearMap.mulRight ℚ⟦X⟧ (-(gen 0 .F * K 0) : Uh)
  have hR (y : Uh) : S.bimod (rMatrix 1 0) y =
      y + (X : ℚ⟦X⟧) • P y + (X ^ 2 : ℚ⟦X⟧) • S.bimod z y := by
    rw [hz]
    simp only [map_add, map_one, map_smul, map_mul, LinearMap.add_apply, LinearMap.smul_apply,
      Module.End.one_apply, Module.End.mul_apply, S.bimod_left, S.bimod_right, S.antipode_H,
      S.antipode_F, LinearMap.mulLeft_apply, LinearMap.mulRight_apply, MulOpposite.unop_op, P,
      q4, LinearMap.comp_apply, mul_assoc]
  have hu : S.bimod (rMatrixInv 1 0) 1 =
      1 + (X : ℚ⟦X⟧) • -P 1 + (X ^ 2 : ℚ⟦X⟧) • S.bimod z₁ 1 := by
    rw [hz₁]
    simp only [map_add, map_one, map_smul, map_mul, map_neg, LinearMap.add_apply,
      LinearMap.smul_apply, LinearMap.neg_apply, Module.End.one_apply, Module.End.mul_apply,
      S.bimod_left, S.bimod_right, S.antipode_H, S.antipode_F, LinearMap.mulLeft_apply,
      LinearMap.mulRight_apply, MulOpposite.unop_op, P, q4, LinearMap.comp_apply, mul_assoc]
  refine ⟨S.bimod z₁ 1 + -P (P 1) + (X : ℚ⟦X⟧) • P (S.bimod z₁ 1) +
    S.bimod z (S.bimod (rMatrixInv 1 0) 1), ?_⟩
  rw [HopfStructure.twistedAntipode, map_one S.antipode, MulOpposite.unop_one, mul_one, hR, hu]
  simp only [map_add, map_smul, map_neg, smul_add, smul_neg, smul_smul, pow_two, mul_assoc]
  abel

/-! ### The ribbon element in every order of `h` -/

/-- Property: the structure maps exist and are unique, so a quantity that takes them as an
argument is one element of `U_h`. -/
theorem hopfStructure_unique : Nonempty (Unique HopfStructure) :=
  ⟨{ default := HopfStructure.standard
     uniq := fun S => UhRibbon.hopfStructure_eq S _ }⟩

/-- Property: `R` intertwines the coproduct of each generator with the opposite one. -/
theorem rMatrix_intertwines :
    (gen 0 .E + K 0 * gen 1 .E : TensorPower 2) * rMatrix 1 0 =
        rMatrix 1 0 * (gen 1 .E + K 1 * gen 0 .E) ∧
      Commute (gen 0 .H + gen 1 .H : TensorPower 2) (rMatrix 0 1) :=
  ⟨UhRibbon.rMatrix_intertwine_E (by decide), UhRibbon.commute_rMatrix_H (by decide)⟩

/-- Property: `(S ⊗ S) R = R`. -/
theorem antipode_antipode_rMatrix (S : HopfStructure) :
    UhRibbon.antipodePow S (rMatrix 0 1 : TensorPower 2) = MulOpposite.op (rMatrix 0 1) :=
  UhRibbon.antipodePow_rMatrix S (by decide)

/-- Every element coming from `B_n[[h]]` is congruent modulo `h ^ N` to its truncation. -/
theorem mk_truncate {n : ℕ} (f : (Words n)⟦X⟧) (N : ℕ) : ∃ z : TensorPower n,
    RingQuot.mkAlgHom ℚ⟦X⟧ _ f = ∑ k ∈ Finset.range N, (X ^ k : ℚ⟦X⟧) •
      RingQuot.mkAlgHom ℚ⟦X⟧ _ (C (coeff k f)) + (X ^ N : ℚ⟦X⟧) • z := by
  refine ⟨RingQuot.mkAlgHom ℚ⟦X⟧ _ (mk fun k => coeff (k + N) f), ?_⟩
  have hf : f = (∑ k ∈ Finset.range N, algebraMap ℚ⟦X⟧ _ (X ^ k) * C (coeff k f)) +
      algebraMap ℚ⟦X⟧ _ (X ^ N) * mk fun k => coeff (k + N) f := by
    simp only [map_pow, algebraMap_X]
    ext m
    simp only [map_add, map_sum, coeff_X_pow_mul', coeff_C, coeff_mk]
    rcases lt_or_ge m N with h | h
    · rw [Finset.sum_eq_single m, if_pos le_rfl, Nat.sub_self, if_pos rfl, if_neg (by omega),
        add_zero]
      · intro b _ hb
        split_ifs <;> first | rfl | omega
      · exact fun hm => absurd (Finset.mem_range.2 h) hm
    · rw [if_pos h, Nat.sub_add_cancel h, Finset.sum_eq_zero, zero_add]
      intro b hb
      rw [Finset.mem_range] at hb
      split_ifs <;> first | rfl | omega
  conv_lhs => rw [hf]
  simp only [map_add, map_sum, ← Algebra.smul_def, map_smul]

/-- Characterisation (every order in `h`): `r` is the h-adic sum `∑ β K S(α)` of the formal
series `R = ∑ α ⊗ β`, whose terms are `α = H ^ l F ^ m` and `β = H ^ l E ^ m` with the
coefficients `(1/4) ^ l h ^ l / l! · c_m`: modulo every `h ^ N` it is that finite sum, for any
structure maps. Thus the value on the infinite series is fixed by the values on generators. -/
theorem ribbonElement_formalSum (S : HopfStructure) (N : ℕ) : ∃ z : Uh, S.ribbonElement =
    ∑ k ∈ Finset.range N, (X ^ k : ℚ⟦X⟧) • ∑ p ∈ Finset.HasAntidiagonal.antidiagonal k,
      ∑ m ∈ Finset.range (p.2 + 1),
        (C ((1 / 4 : ℚ) ^ p.1 / p.1.factorial * coeff p.2 (thetaCoeff m)) : ℚ⟦X⟧) •
          (gen 0 .H ^ p.1 * gen 0 .E ^ m * K 0 *
            (S.antipode (gen 0 .H ^ p.1 * gen 0 .F ^ m)).unop) +
      (X ^ N : ℚ⟦X⟧) • z := by
  obtain ⟨z, hz⟩ := mk_truncate (rMatrixWord (1 : Fin 2) 0) N
  refine ⟨S.bimod z (K 0), ?_⟩
  rw [HopfStructure.ribbonElement, rMatrix, hz, map_add, map_smul, map_sum, LinearMap.add_apply,
    LinearMap.smul_apply, LinearMap.sum_apply]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul, LinearMap.smul_apply, rMatrixWord, coeff_mul, map_sum, map_sum, map_sum,
    LinearMap.sum_apply]
  congr 1
  refine Finset.sum_congr rfl fun p _ => ?_
  simp only [cartanWord, thetaWord, coeff_mk, Finset.mul_sum, smul_mul_assoc, mul_smul_comm,
    smul_smul, map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [mk_C_smul, map_smul, LinearMap.smul_apply, mul_comm (coeff p.2 (thetaCoeff m))]
  congr 1
  simp only [map_mul, map_pow, MulOpposite.unop_mul, MulOpposite.unop_pow]
  change ((S.bimod (gen 1 .H) * S.bimod (gen 0 .H)) ^ p.1 *
    (S.bimod (gen 1 .F) ^ m * S.bimod (gen 0 .E) ^ m)) (K 0) = _
  have hc : ∀ a b : Uh, Commute (LinearMap.mulRight ℚ⟦X⟧ a) (LinearMap.mulLeft ℚ⟦X⟧ b) :=
    fun a b => (LinearMap.commute_mulLeft_right (R := ℚ⟦X⟧) b a).symm
  simp only [S.bimod_left, S.bimod_right, (hc _ _).mul_pow, LinearMap.pow_mulLeft,
    LinearMap.pow_mulRight, Module.End.mul_apply, LinearMap.mulLeft_apply,
    LinearMap.mulRight_apply, mul_assoc]

/-- Property: the ribbon element is central. -/
theorem ribbonElement_central (S : HopfStructure) (x : Uh) : Commute S.ribbonElement x :=
  UhRibbon.commute_ribbonElement S x

/-- Property: the ribbon element is invertible with inverse `∑ ᾱ K S(β̄)`, where
`R⁻¹ = ∑ ᾱ ⊗ β̄`, exactly. -/
theorem ribbonElement_inverse (S : HopfStructure) :
    S.ribbonElement * S.bimod (rMatrixInv 0 1) (K 0) = 1 ∧
      S.bimod (rMatrixInv 0 1) (K 0) * S.ribbonElement = 1 :=
  UhRibbon.ribbonElement_mul_inv S

/-- Property: the antipode fixes the ribbon element. -/
theorem ribbonElement_antipode (S : HopfStructure) :
    (S.antipode S.ribbonElement).unop = S.ribbonElement :=
  UhRibbon.antipode_ribbonElement S

/-- The map `a ⊗ b ↦ (y ↦ S(a) y b)` used below has these values on the generators. -/
theorem reverseAction_values (S : HopfStructure) (g : Generator) (y : Uh) :
    (UhRibbon.reverseAction S (gen 0 g)).unop y = (S.antipode (gen 0 g)).unop * y ∧
      (UhRibbon.reverseAction S (gen 1 g)).unop y = y * gen 0 g :=
  UhRibbon.reverseAction_gen S g y

/-- Characterisation: the two formulas `∑ β K S(α)` and `∑ S(α) K⁻¹ β` agree, exactly. -/
theorem ribbonElement_two_formulas (S : HopfStructure) :
    S.ribbonElement = (UhRibbon.reverseAction S (rMatrix 0 1)).unop (Kinv 0) :=
  UhRibbon.ribbonElement_eq_reverse S

/-- Characterisation: `κ = (∑ S(β) α) r⁻¹`, exactly, with `∑ S(β) α` read off `R₂₁`. -/
theorem ribbonGrouplike_formula (S : HopfStructure) :
    S.ribbonGrouplike =
      (UhRibbon.reverseAction S (rMatrix 1 0)).unop 1 * S.bimod (rMatrixInv 0 1) (K 0) :=
  (UhRibbon.ribbonGrouplike_eq_reverse S).2

/-- Value: `κ = K⁻¹`, exactly, and it differs from `1` and from `K`. -/
theorem ribbonGrouplike_value (S : HopfStructure) :
    S.ribbonGrouplike = Kinv 0 ∧ S.ribbonGrouplike ≠ 1 ∧ S.ribbonGrouplike ≠ K 0 := by
  refine ⟨UhRibbon.ribbonGrouplike_eq_Kinv S, ?_, ?_⟩ <;>
    rw [UhRibbon.ribbonGrouplike_eq_Kinv S] <;> intro h <;>
    have h' := congrArg (fun x => UhTensorPowerRep.firstOrder 1 x 0 0) h <;>
    simp [UhTensorPowerRep.firstOrder_K, UhTensorPowerRep.firstOrder_Kinv,
      UhTensorPowerRep.firstOrder_one, UhTensorPowerRep.genMatrix,
      UhTwoDimRep.genMatrix] at h' <;>
    norm_num at h'

namespace UnitModulePrep

/-- `B₁ → ℚ`, every generator `H, E, F` to `0` (the counit on the free algebra). -/
def genZeroPrep : Words 1 →ₐ[ℚ] ℚ := FreeAlgebra.lift ℚ fun _ : Fin 1 × Generator => (0 : ℚ)

/-- Every letter of `B₁` goes to `0`. -/
@[simp] theorem genZeroPrep_ι (x : Fin 1 × Generator) :
    genZeroPrep (FreeAlgebra.ι ℚ x) = 0 := by
  rw [genZeroPrep, FreeAlgebra.lift_ι_apply]

/-- The coefficientwise extension `B₁⟦h⟧ → ℚ⟦h⟧` of `genZeroPrep`, a `ℚ⟦h⟧`-algebra map. -/
def wordCounitPrep : (Words 1)⟦X⟧ →ₐ[ℚ⟦X⟧] ℚ⟦X⟧ :=
  AlgHom.mk (PowerSeries.map genZeroPrep.toRingHom) fun c => by
    show PowerSeries.map genZeroPrep.toRingHom (algebraMap ℚ⟦X⟧ (Words 1)⟦X⟧ c) = c
    ext k
    simp [RingHom.algebraMap_toAlgebra', coeff_map]

/-- `wordCounitPrep` is the coefficientwise map. -/
theorem wordCounitPrep_apply (f : (Words 1)⟦X⟧) :
    wordCounitPrep f = PowerSeries.map genZeroPrep.toRingHom f := rfl

/-- The counit fixes `h`. -/
@[simp] theorem wordCounitPrep_X : wordCounitPrep X = X := by
  rw [wordCounitPrep_apply, map_X]

/-- The counit kills every generator. -/
@[simp] theorem wordCounitPrep_wordGen (i : Fin 1) (g : Generator) :
    wordCounitPrep (wordGen i g) = 0 := by
  simp [wordGen, wordCounitPrep_apply]

/-- `(K - K⁻¹)/(v - v⁻¹)` has no constant term in `H`, so the counit kills it. -/
theorem wordCounitPrep_cartanQuotient (i : Fin 1) : wordCounitPrep (cartanQuotient i) = 0 := by
  have h : wordCounitPrep
      (mk fun k => coeff (k + 1) (wordExpH i (1 / 2) - wordExpH i (-1 / 2))) = 0 := by
    ext k
    simp [wordCounitPrep_apply, wordExpH, pow_succ]
  rw [cartanQuotient, map_smul, h, smul_zero]

/-- The counit kills every defining relation of `U_h`. -/
theorem wordCounitPrep_relations {r : (Words 1)⟦X⟧} (hr : r ∈ relations 1) :
    wordCounitPrep r = 0 := by
  rcases hr with ⟨i, rfl | rfl | rfl⟩ | ⟨i, j, g, g', -, rfl⟩
  · simp
  · simp
  · simp [wordCounitPrep_cartanQuotient]
  · simp

/-- `J + (h^m)` is killed by the counit followed by reduction modulo `h^m`. -/
theorem span_relations_sup_le_ker_prep (m : ℕ) :
    TwoSidedIdeal.span (relations 1) ⊔ TwoSidedIdeal.span {(X : (Words 1)⟦X⟧) ^ m} ≤
      TwoSidedIdeal.ker ((Ideal.Quotient.mk (Ideal.span {(X : ℚ⟦X⟧) ^ m})).comp
        (wordCounitPrep : (Words 1)⟦X⟧ →+* ℚ⟦X⟧)) := by
  refine sup_le (TwoSidedIdeal.span_le.2 fun r hr => ?_) (TwoSidedIdeal.span_le.2 ?_)
  · rw [SetLike.mem_coe, TwoSidedIdeal.mem_ker, RingHom.comp_apply, RingHom.coe_coe,
      wordCounitPrep_relations hr, map_zero]
  · rw [Set.singleton_subset_iff, SetLike.mem_coe, TwoSidedIdeal.mem_ker, RingHom.comp_apply,
      RingHom.coe_coe, map_pow, wordCounitPrep_X, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_span_singleton_self _

/-- The counit kills the h-adic closure `⋂ₘ (J + h^m)` of the relation ideal. -/
theorem wordCounitPrep_eq_zero_of_mem {f : (Words 1)⟦X⟧} (hf : f ∈ relationIdeal 1) :
    wordCounitPrep f = 0 := by
  have hf' : f ∈ ⨅ m : ℕ, TwoSidedIdeal.span (relations 1) ⊔
      TwoSidedIdeal.span {(X : (Words 1)⟦X⟧) ^ m} := hf
  have hm : ∀ m : ℕ, (X : ℚ⟦X⟧) ^ m ∣ wordCounitPrep f := fun m => by
    have h := span_relations_sup_le_ker_prep m ((TwoSidedIdeal.mem_iInf _).1 hf' m)
    rw [TwoSidedIdeal.mem_ker, RingHom.comp_apply, RingHom.coe_coe,
      Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at h
    exact h
  ext k
  rw [map_zero]
  exact X_pow_dvd_iff.1 (hm (k + 1)) k (Nat.lt_succ_self k)

/-- The counit `ε : U_h → ℚ⟦h⟧` (`H, E, F ↦ 0`), descended from the presentation. -/
def uhCounitPrep : Uh →ₐ[ℚ⟦X⟧] ℚ⟦X⟧ :=
  RingQuot.liftAlgHom ℚ⟦X⟧ ⟨wordCounitPrep, fun a b h => by
    rw [← sub_eq_zero, ← map_sub]
    exact wordCounitPrep_eq_zero_of_mem h⟩

/-- Habiro's table (p. 8, not quoted): `ε(H) = ε(E) = ε(F) = 0`. -/
theorem uhCounitPrep_gen (g : Generator) : uhCounitPrep (gen (0 : Fin 1) g) = 0 := by
  rw [gen, uhCounitPrep, RingQuot.liftAlgHom_mkAlgHom_apply, wordCounitPrep_wordGen]

/-- `ℚ⟦h⟧` as a `U_h`-module through the counit (a local instance only). -/
abbrev counitModulePrep : Module Uh ℚ⟦X⟧ := Module.compHom ℚ⟦X⟧ (uhCounitPrep : Uh →+* ℚ⟦X⟧)

section

attribute [local instance] counitModulePrep

/-- `x ∈ U_h` acts on `ℚ⟦h⟧` by multiplication with `ε(x)`. -/
theorem counitPrep_smul (x : Uh) (c : ℚ⟦X⟧) : x • c = uhCounitPrep x * c := rfl

/-- The scalar tower `(c • x) • y = c • (x • y)` for the counit action. -/
theorem counitTowerPrep : IsScalarTower ℚ⟦X⟧ Uh ℚ⟦X⟧ :=
  ⟨fun a x c => by simp only [counitPrep_smul, map_smul, smul_eq_mul, mul_assoc]⟩

end

end UnitModulePrep

open UnitModulePrep in
/-- The unit object `𝟙 = ℚ⟦h⟧` of `Mod_{U_h}`, `U_h` acting through the counit `ε`: an h-adically
complete `U_h`-module on the carrier `ℚ⟦X⟧`, the degenerate example (`H, E, F` act by `0`).
See more: habiro-unified-wrt, §3.2, unnumbered (p. 12).
Catalogue: qt-def-complete-module-over-uh-sl2. -/
def unitModule_prepWitness : CompleteModule.{0} where
  carrier := ℚ⟦X⟧
  isModule := counitModulePrep
  isScalarTower := counitTowerPrep
  isAdicComplete := inferInstance

/-- The witness is not a subsingleton: its carrier `ℚ⟦h⟧` has `0 ≠ 1`.
Catalogue: qt-def-complete-module-over-uh-sl2. -/
theorem unitModule_prepWitness_nontrivial : Nontrivial unitModule_prepWitness :=
  inferInstanceAs (Nontrivial ℚ⟦X⟧)

/-- The generators `H, E, F` act on the witness by `0` (the counit, Habiro's table, p. 8, not
quoted).
Catalogue: qt-def-complete-module-over-uh-sl2. -/
theorem unitModule_prepWitness_gen_smul (g : Generator) (c : unitModule_prepWitness) :
    (gen (0 : Fin 1) g : Uh) • c = 0 :=
  show UnitModulePrep.uhCounitPrep (gen (0 : Fin 1) g) * (show ℚ⟦X⟧ from c) = 0 by
    rw [UnitModulePrep.uhCounitPrep_gen, zero_mul]

/-- The two-dimensional complete `U_h`-module `V₁`: the carrier `ℚ⟦h⟧²` (`Fin 2 → ℚ⟦X⟧`), with
`H, E, F` acting by `diag(1, -1)`, `e₁₂`, `e₂₁`, is an object of `Mod_{U_h}`, the category of
h-adically complete `U_h`-modules. It answers the source's description of `Vn` at `n = 1` (free
of rank 2, generated by a highest weight vector of weight 1; irreducibility is not proved here),
with highest weight vector `e₀ = (1, 0)` and `e₁ = F e₀`. Completeness holds by finite rank.
See more: habiro-unified-wrt, §3.2, unnumbered (printed p. 12, pdf p. 12).
See more: habiro-unified-wrt, §5.1, unnumbered (printed p. 18, pdf p. 18).
Catalogue: qt-def-complete-module-over-uh-sl2. -/
def twoDimModule : CompleteModule.{0} where
  carrier := Fin 2 → ℚ⟦X⟧
  isModule := UhTwoDimRep.vecModule
  isScalarTower := UhTwoDimRep.vecTower
  isAdicComplete := UhTwoDimRep.isAdicComplete_vec

/-- `H` acts on `V₁` by `(w₀, w₁) ↦ (w₀, -w₁)`.
Catalogue: qt-def-complete-module-over-uh-sl2. -/
theorem twoDimModule_H_smul (w : twoDimModule) :
    (gen (0 : Fin 1) .H : Uh) • w = (![w 0, -w 1] : Fin 2 → ℚ⟦X⟧) :=
  UhTwoDimRep.gen_H_smul w

/-- `E` acts on `V₁` by `(w₀, w₁) ↦ (w₁, 0)`.
Catalogue: qt-def-complete-module-over-uh-sl2. -/
theorem twoDimModule_E_smul (w : twoDimModule) :
    (gen (0 : Fin 1) .E : Uh) • w = (![w 1, 0] : Fin 2 → ℚ⟦X⟧) :=
  UhTwoDimRep.gen_E_smul w

/-- `F` acts on `V₁` by `(w₀, w₁) ↦ (0, w₀)`.
Catalogue: qt-def-complete-module-over-uh-sl2. -/
theorem twoDimModule_F_smul (w : twoDimModule) :
    (gen (0 : Fin 1) .F : Uh) • w = (![0, w 0] : Fin 2 → ℚ⟦X⟧) :=
  UhTwoDimRep.gen_F_smul w

/-- The standard basis vector `eᵢ` of `V₁ = ℚ⟦h⟧²`.
Catalogue: qt-def-complete-module-over-uh-sl2. -/
def twoDimBasis (i : Fin 2) : twoDimModule := (Pi.single i 1 : Fin 2 → ℚ⟦X⟧)

/-- The source's description of `Vn` (§5.1) at `n = 1`, a theorem about the example and not about
`Mod_{U_h}`; uniqueness and irreducibility are not proved here: `e₀ = (1, 0)` is a highest weight
vector (`E e₀ = 0`, `H e₀ = e₀`), it generates `V₁` as a `U_h`-module, and the action of `K^{±1}`
from (5.1), with the exponent read as `v^{±(n - 2i)}` and with
`vᵢ` taken to be `eᵢ`:
`K e₀ = v e₀`, `K e₁ = v⁻¹ e₁`, `K⁻¹ e₀ = v⁻¹ e₀`, `K⁻¹ e₁ = v e₁`.
See more: habiro-unified-wrt, §5.1, unnumbered (printed p. 18, pdf p. 18).
See more: habiro-unified-wrt, §5.1, eq. (5.1) (printed p. 19, pdf p. 19).
Catalogue: qt-def-complete-module-over-uh-sl2. -/
theorem twoDimModule_highestWeight :
    (gen (0 : Fin 1) .E : Uh) • twoDimBasis 0 = 0 ∧
    (gen (0 : Fin 1) .H : Uh) • twoDimBasis 0 = twoDimBasis 0 ∧
    (∀ w : twoDimModule, ∃ x : Uh, x • twoDimBasis 0 = w) ∧
    (K 0 : Uh) • twoDimBasis 0 = (vUnit : ℚ⟦X⟧) • twoDimBasis 0 ∧
    (K 0 : Uh) • twoDimBasis 1 = ((vUnit⁻¹ : ℚ⟦X⟧ˣ) : ℚ⟦X⟧) • twoDimBasis 1 ∧
    (Kinv 0 : Uh) • twoDimBasis 0 = ((vUnit⁻¹ : ℚ⟦X⟧ˣ) : ℚ⟦X⟧) • twoDimBasis 0 ∧
    (Kinv 0 : Uh) • twoDimBasis 1 = (vUnit : ℚ⟦X⟧) • twoDimBasis 1 :=
  ⟨UhTwoDimRep.highest_single.1, UhTwoDimRep.highest_single.2.1,
    fun w => ⟨_, UhTwoDimRep.cyclic_single w⟩, UhTwoDimRep.K_single⟩

/-- No evidence of nondegeneracy: this holds on every `U_h`-module with a scalar tower (it is
`K - K⁻¹ = (v - v⁻¹)(EF - FE)` in `U_h`) and reads `0 = 0` on `unitModule_prepWitness`. On
`V₁`: `K - K⁻¹` acts as `v - v⁻¹` times `EF - FE` (which acts as `H`).
Catalogue: qt-def-complete-module-over-uh-sl2. -/
theorem twoDimModule_cartan (w : twoDimModule) : (K 0 - Kinv 0 : Uh) • w =
    ((vUnit : ℚ⟦X⟧) - ((vUnit⁻¹ : ℚ⟦X⟧ˣ) : ℚ⟦X⟧)) •
      ((gen (0 : Fin 1) .E * gen 0 .F - gen 0 .F * gen 0 .E : Uh) • w) :=
  UhTwoDimRep.K_sub_Kinv_smul w

/-- The counit sends `K` to `1`: every coefficient of `exp(hH/2)` past the constant one
carries a power of `H`, which `ε` sends to `0`. -/
theorem uhCounitPrep_K : UnitModulePrep.uhCounitPrep (K (0 : Fin 1)) = 1 := by
  rw [K, UnitModulePrep.uhCounitPrep, RingQuot.liftAlgHom_mkAlgHom_apply]
  ext k
  rcases k with _ | k <;> simp [UnitModulePrep.wordCounitPrep_apply, wordExpH, pow_succ]

/-- The counit sends `K⁻¹` to `1`. -/
theorem uhCounitPrep_Kinv : UnitModulePrep.uhCounitPrep (Kinv (0 : Fin 1)) = 1 := by
  rw [Kinv, UnitModulePrep.uhCounitPrep, RingQuot.liftAlgHom_mkAlgHom_apply]
  ext k
  rcases k with _ | k <;> simp [UnitModulePrep.wordCounitPrep_apply, wordExpH, pow_succ]

/-- `K - K⁻¹` acts by `0` on the degenerate term `unitModule_prepWitness`, since
`ε(K) = ε(K⁻¹) = 1`.
Catalogue: qt-def-complete-module-over-uh-sl2. -/
theorem unitModule_prepWitness_cartan_eq_zero (c : unitModule_prepWitness) :
    (K 0 - Kinv 0 : Uh) • c = 0 :=
  show UnitModulePrep.uhCounitPrep (K 0 - Kinv 0) * (show ℚ⟦X⟧ from c) = 0 by
    rw [map_sub, uhCounitPrep_K, uhCounitPrep_Kinv, sub_self, zero_mul]

/-- `K - K⁻¹` does not kill the highest weight vector `e₀` of `V₁`: it acts there by
`v - v⁻¹ = h + O(h³)`, which is not `0`. This fails on `unitModule_prepWitness`, where
`K - K⁻¹` acts by `ε(K - K⁻¹) = 0` (`unitModule_prepWitness_cartan_eq_zero`).
Catalogue: qt-def-complete-module-over-uh-sl2. -/
theorem twoDimModule_cartan_ne_zero : (K 0 - Kinv 0 : Uh) • twoDimBasis 0 ≠ 0 := by
  let _ : Module Uh (Fin 2 → ℚ⟦X⟧) := UhTwoDimRep.vecModule
  intro h
  have h1 : (K 0 - Kinv 0 : Uh) • (Pi.single 0 1 : Fin 2 → ℚ⟦X⟧) = 0 := h
  rw [sub_smul, UhTwoDimRep.K_smul, UhTwoDimRep.Kinv_smul] at h1
  have h2 := congrArg (coeff 1) (congrFun h1 0)
  simp [coeff_rescale, coeff_exp] at h2
  norm_num at h2

/-- Separation from the degenerate term `unitModule_prepWitness` (where `H, E, F` act by `0`):
`V₁` is not isomorphic to it in `Mod_{U_h}`, since `E` does not act by `0` on `V₁`.
Catalogue: qt-def-complete-module-over-uh-sl2. -/
theorem twoDimModule_not_iso_unitModule (e : twoDimModule ≅ unitModule_prepWitness) : False := by
  have h1 : CompleteModule.hom e.inv (CompleteModule.hom e.hom (twoDimBasis 0)) =
      twoDimBasis 0 :=
    LinearMap.congr_fun e.hom_inv_id _
  have h0 : CompleteModule.hom e.hom (twoDimBasis 0) = 0 := by
    rw [show twoDimBasis 0 = (gen (0 : Fin 1) .E : Uh) • twoDimBasis 1 from
      UhTwoDimRep.highest_single.2.2.symm, LinearMap.map_smul, unitModule_prepWitness_gen_smul]
  rw [h0, map_zero] at h1
  have h2 : (0 : Fin 2 → ℚ⟦X⟧) 0 = (Pi.single 0 1 : Fin 2 → ℚ⟦X⟧) 0 := congrFun h1 0
  simp at h2

/-- The conclusion of Schur's lemma at `V₁` in `Mod_{U_h}` (`V₁` is not simple there: `h V₁` is
a proper submodule; not quoted from the source): every endomorphism `f : V₁ ⟶ V₁` is a scalar
`c ∈ ℚ⟦h⟧`. `E f(e₀) = f(E e₀) = 0` forces `f(e₀) = c e₀`, then `f(e₁) = f(F e₀) = c e₁`.
It does not separate `V₁` from `unitModule_prepWitness`, whose endomorphisms are scalars too;
it is a statement about `V₁` as an object of `Mod_{U_h}`.
Catalogue: qt-def-complete-module-over-uh-sl2. -/
theorem twoDimModule_endo_scalar (f : twoDimModule ⟶ twoDimModule) :
    ∃ c : ℚ⟦X⟧, ∀ w : twoDimModule, CompleteModule.hom f w = c • w := by
  set v : Fin 2 → ℚ⟦X⟧ := CompleteModule.hom f (twoDimBasis 0) with hv
  have hE : v 1 = 0 := by
    have h := congrArg (CompleteModule.hom f) twoDimModule_highestWeight.1
    rw [LinearMap.map_smul, map_zero, twoDimModule_E_smul] at h
    exact congrFun h 0
  have h0 : CompleteModule.hom f (twoDimBasis 0) = v 0 • twoDimBasis 0 := by
    show v = v 0 • (Pi.single 0 1 : Fin 2 → ℚ⟦X⟧)
    ext i : 1
    fin_cases i <;> simp [hE]
  have hF : twoDimBasis 1 = (gen (0 : Fin 1) .F : Uh) • twoDimBasis 0 := by
    rw [twoDimModule_F_smul]
    refine funext fun i => ?_
    fin_cases i <;> simp [twoDimBasis]
  have h1 : CompleteModule.hom f (twoDimBasis 1) = v 0 • twoDimBasis 1 := by
    rw [hF, LinearMap.map_smul, h0, twoDimModule_F_smul, twoDimModule_F_smul]
    show @Eq (Fin 2 → ℚ⟦X⟧) ![0, (v 0 • (Pi.single 0 1 : Fin 2 → ℚ⟦X⟧)) 0]
      (v 0 • ![0, (Pi.single 0 1 : Fin 2 → ℚ⟦X⟧) 0])
    refine funext fun i => ?_
    fin_cases i <;> simp
  refine ⟨v 0, fun w => ?_⟩
  have hw : w = w 0 • twoDimBasis 0 + w 1 • twoDimBasis 1 := by
    show @Eq (Fin 2 → ℚ⟦X⟧) w
      (w 0 • (Pi.single 0 1 : Fin 2 → ℚ⟦X⟧) + w 1 • (Pi.single 1 1 : Fin 2 → ℚ⟦X⟧))
    refine funext fun i => ?_
    fin_cases i <;> simp
  rw [hw, map_add, (CompleteModule.hom f).map_smul_of_tower,
    (CompleteModule.hom f).map_smul_of_tower, h0, h1, smul_add, smul_comm (w 0),
    smul_comm (w 1)]

/-- The competitor `ℚ((h))` as a `U_h`-module through the counit `ε`
(an abbrev, never registered as an instance).
Catalogue: qt-def-complete-module-over-uh-sl2. -/
abbrev laurentCounitModule : Module Uh (LaurentSeries ℚ) :=
  Module.compHom _ ((algebraMap ℚ⟦X⟧ (LaurentSeries ℚ)).comp
    (UnitModulePrep.uhCounitPrep : Uh →+* ℚ⟦X⟧))

/-- The counit action on `ℚ((h))` is compatible with `ℚ⟦h⟧`: a scalar tower.
Catalogue: qt-def-complete-module-over-uh-sl2. -/
theorem laurentCounitTower :
    @IsScalarTower ℚ⟦X⟧ Uh (LaurentSeries ℚ) _ laurentCounitModule.toSMul _ := by
  let _ := laurentCounitModule
  exact ⟨fun c x y => by
    show algebraMap ℚ⟦X⟧ (LaurentSeries ℚ) (UnitModulePrep.uhCounitPrep (c • x)) * y =
      c • (algebraMap ℚ⟦X⟧ (LaurentSeries ℚ) (UnitModulePrep.uhCounitPrep x) * y)
    rw [map_smul, smul_eq_mul, map_mul, Algebra.smul_def, mul_assoc]⟩

/-- The last field fails at the competitor. The statement is about Mathlib's `LaurentSeries ℚ`
alone; the other fields are `laurentCounitModule`, `laurentCounitTower`. Only separatedness
fails; precompleteness is not tested: `1 = h^n · h^{-n}` for all `n`, so it is not
separated.
Catalogue: qt-def-complete-module-over-uh-sl2. -/
theorem laurent_not_isAdicComplete :
    ¬ IsAdicComplete (Ideal.span {X} : Ideal ℚ⟦X⟧) (LaurentSeries ℚ) :=
  UhTwoDimRep.not_isAdicComplete_laurent

/-- The competitor restated over the structure: no `CompleteModule` is `ℚ⟦h⟧`-linearly
isomorphic to `ℚ((h))`. The preimage of `1 = h^n · h^{-n}` lies in `h^n M` for every `n`, so it
is `0` since `M` is h-adically separated, and then `1 = 0`.
Catalogue: qt-def-complete-module-over-uh-sl2. -/
theorem laurent_not_completeModule (M : CompleteModule.{0})
    (e : M ≃ₗ[ℚ⟦X⟧] LaurentSeries ℚ) : False := by
  have h1 : e.symm 1 = 0 := M.isAdicComplete.toIsHausdorff.haus _ fun n => by
    rw [SModEq.sub_mem, sub_zero]
    have hx : ((X : ℚ⟦X⟧) ^ n) • (HahnSeries.single (-(n : ℤ)) (1 : ℚ) : LaurentSeries ℚ) =
        1 := by
      rw [Algebra.smul_def, map_pow, HahnSeries.algebraMap_apply', Algebra.algebraMap_self,
        RingHom.id_apply, HahnSeries.ofPowerSeries_X,
        HahnSeries.single_pow, HahnSeries.single_mul_single]
      simp
    rw [← hx, map_smul]
    exact Submodule.smul_mem_smul (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self X) n)
      Submodule.mem_top
  exact one_ne_zero (by simpa using congrArg e h1 : (1 : LaurentSeries ℚ) = 0)

/-- The competitor `ℕ →₀ ℚ⟦h⟧` as a `U_h`-module through the counit `ε`
(an abbrev, never registered as an instance).
Catalogue: qt-def-complete-module-over-uh-sl2. -/
abbrev finsuppCounitModule : Module Uh (ℕ →₀ ℚ⟦X⟧) :=
  Module.compHom _ (UnitModulePrep.uhCounitPrep : Uh →+* ℚ⟦X⟧)

/-- The counit action on `ℕ →₀ ℚ⟦h⟧` is compatible with `ℚ⟦h⟧`: a scalar tower.
Catalogue: qt-def-complete-module-over-uh-sl2. -/
theorem finsuppCounitTower :
    @IsScalarTower ℚ⟦X⟧ Uh (ℕ →₀ ℚ⟦X⟧) _ finsuppCounitModule.toSMul _ := by
  let _ := finsuppCounitModule
  exact ⟨fun c x y => by
    show UnitModulePrep.uhCounitPrep (c • x) • y = c • (UnitModulePrep.uhCounitPrep x • y)
    rw [map_smul, smul_eq_mul, mul_smul]⟩

/-- A coordinate of a finitely supported sequence in `h^n (ℕ →₀ ℚ⟦h⟧)` lies in `(h)^n`. -/
theorem finsupp_apply_mem_of_mem {n : ℕ} {x : ℕ →₀ ℚ⟦X⟧}
    (hx : x ∈ ((Ideal.span {X} : Ideal ℚ⟦X⟧) ^ n • ⊤ : Submodule ℚ⟦X⟧ (ℕ →₀ ℚ⟦X⟧)))
    (k : ℕ) :
    X ^ n ∣ x k := by
  have h := Submodule.mem_map_of_mem (f := Finsupp.lapply (R := ℚ⟦X⟧) (M := ℚ⟦X⟧) k) hx
  rw [Submodule.map_smul''] at h
  have h' := Submodule.smul_mono le_rfl le_top h
  rw [smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at h'
  simpa using h'

/-- The competitor `ℕ →₀ ℚ⟦h⟧` (finitely supported sequences) is h-adically separated: each
coordinate of an element of every `h^n (ℕ →₀ ℚ⟦h⟧)` is divisible by every `h^n`, hence `0`.
The statement is about Mathlib's `ℕ →₀ ℚ⟦X⟧` alone; the other fields are `finsuppCounitModule`,
`finsuppCounitTower`; over the structure see `finsupp_not_completeModule`.
Catalogue: qt-def-complete-module-over-uh-sl2. -/
theorem finsupp_isHausdorff : IsHausdorff (Ideal.span {X} : Ideal ℚ⟦X⟧) (ℕ →₀ ℚ⟦X⟧) :=
  ⟨fun x hx => by
    ext k j
    rw [Finsupp.coe_zero, Pi.zero_apply, map_zero]
    exact X_pow_dvd_iff.1 (finsupp_apply_mem_of_mem ((SModEq.zero).1 (hx (j + 1))) k) j
      (Nat.lt_succ_self j)⟩

/-- The last field fails at the competitor `ℕ →₀ ℚ⟦h⟧`, by precompleteness. The statement is
about Mathlib's `ℕ →₀ ℚ⟦X⟧` alone; the other fields are `finsuppCounitModule`,
`finsuppCounitTower`: the partial sums
`Σ_{k < n} h^k eₖ` are h-adically Cauchy, but a limit would have infinite support.
Over the structure see `finsupp_not_completeModule`.
Catalogue: qt-def-complete-module-over-uh-sl2. -/
theorem finsupp_not_isPrecomplete :
    ¬ IsPrecomplete (Ideal.span {X} : Ideal ℚ⟦X⟧) (ℕ →₀ ℚ⟦X⟧) := by
  intro hP
  let f : ℕ → ℕ →₀ ℚ⟦X⟧ := fun n => ∑ k ∈ Finset.range n, Finsupp.single k ((X : ℚ⟦X⟧) ^ k)
  have hf : ∀ {m n}, m ≤ n → f m ≡ f n
      [SMOD ((Ideal.span {X} : Ideal ℚ⟦X⟧) ^ m • ⊤ : Submodule ℚ⟦X⟧ (ℕ →₀ ℚ⟦X⟧))] := by
    intro m n hmn
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
    rw [SModEq.sub_mem, ← neg_mem_iff, neg_sub]
    show ∑ k ∈ Finset.range (m + d), Finsupp.single k ((X : ℚ⟦X⟧) ^ k) -
      ∑ k ∈ Finset.range m, Finsupp.single k ((X : ℚ⟦X⟧) ^ k) ∈ _
    rw [Finset.sum_range_add_sub_sum_range]
    refine Submodule.sum_mem _ fun k _ => ?_
    have hs : Finsupp.single (m + k) ((X : ℚ⟦X⟧) ^ (m + k)) =
        ((X : ℚ⟦X⟧) ^ m) • Finsupp.single (m + k) ((X : ℚ⟦X⟧) ^ k) := by
      rw [Finsupp.smul_single, smul_eq_mul, pow_add]
    rw [hs]
    exact Submodule.smul_mem_smul (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self X) m)
      Submodule.mem_top
  obtain ⟨L, hL⟩ := hP.prec hf
  obtain ⟨k, hk⟩ := L.support.exists_nat_subset_range
  have hkk : k ∉ L.support := fun h => by simpa using hk h
  have h1 := finsupp_apply_mem_of_mem ((SModEq.sub_mem).1 (hL (k + 1))) k
  have hfk : f (k + 1) k = (X : ℚ⟦X⟧) ^ k := by
    simp [f, Finsupp.finsetSum_apply, Finsupp.single_apply, Finset.sum_ite_eq']
  rw [Finsupp.sub_apply, hfk, Finsupp.notMem_support_iff.1 hkk, sub_zero] at h1
  exact absurd (X_pow_dvd_iff.1 h1 k (Nat.lt_succ_self k)) (by simp)

/-- A `ℚ⟦h⟧`-linear map keeps congruences modulo `h^n`. -/
theorem smodEq_pow_smul_top_map {A B : Type*} [AddCommGroup A] [Module ℚ⟦X⟧ A]
    [AddCommGroup B] [Module ℚ⟦X⟧ B] (g : A →ₗ[ℚ⟦X⟧] B) {n : ℕ} {x y : A}
    (h : x ≡ y [SMOD ((Ideal.span {X} : Ideal ℚ⟦X⟧) ^ n • ⊤ : Submodule ℚ⟦X⟧ A)]) :
    g x ≡ g y [SMOD ((Ideal.span {X} : Ideal ℚ⟦X⟧) ^ n • ⊤ : Submodule ℚ⟦X⟧ B)] := by
  have h' := h.map g
  rw [Submodule.map_smul''] at h'
  exact h'.mono (Submodule.smul_mono le_rfl le_top)

/-- The separated, not precomplete competitor `ℕ →₀ ℚ⟦h⟧` restated over the structure: no
`CompleteModule` is `ℚ⟦h⟧`-linearly isomorphic to it, since precompleteness would transport along
the isomorphism.
Catalogue: qt-def-complete-module-over-uh-sl2. -/
theorem finsupp_not_completeModule (M : CompleteModule.{0})
    (e : M ≃ₗ[ℚ⟦X⟧] (ℕ →₀ ℚ⟦X⟧)) : False := by
  refine finsupp_not_isPrecomplete ⟨fun {f} hf => ?_⟩
  obtain ⟨L, hL⟩ := M.isAdicComplete.toIsPrecomplete.prec (f := fun n => e.symm (f n))
    fun hmn => smodEq_pow_smul_top_map e.symm.toLinearMap (hf hmn)
  exact ⟨e L, fun n => by simpa using smodEq_pow_smul_top_map e.toLinearMap (hL n)⟩

/-- The complete `U_h`-module of all sequences `ℕ → V₁` in `V₁ = ℚ⟦h⟧²`, `U_h` acting on each
term (`H, E, F` by `diag(1, -1)`, `e₁₂`, `e₂₁`). It is not finitely generated over `ℚ⟦h⟧`
(`seqTwoDimModule_not_finite`), and it is h-adically complete and separated by a
coordinatewise argument (`UhTwoDimRep.isAdicComplete_seq`).
Catalogue: qt-def-complete-module-over-uh-sl2. -/
def seqTwoDimModule : CompleteModule.{0} where
  carrier := ℕ → Fin 2 → ℚ⟦X⟧
  isModule := UhTwoDimRep.seqModule
  isScalarTower := UhTwoDimRep.seqTower
  isAdicComplete := UhTwoDimRep.isAdicComplete_seq

/-- The sequence with `e₀ = (1, 0)` at place `k` and `0` elsewhere.
Catalogue: qt-def-complete-module-over-uh-sl2. -/
def seqBasis (k : ℕ) : seqTwoDimModule :=
  (Pi.single k (Pi.single 0 1 : Fin 2 → ℚ⟦X⟧) : ℕ → Fin 2 → ℚ⟦X⟧)

/-- The sequences `seqBasis k` are linearly independent over `ℚ⟦h⟧`.
Catalogue: qt-def-complete-module-over-uh-sl2. -/
theorem seqBasis_linearIndependent : LinearIndependent ℚ⟦X⟧ seqBasis := by
  rw [linearIndependent_iff']
  intro s g hg k hk
  have hg' : (∑ i ∈ s, g i • (Pi.single i (Pi.single 0 1 : Fin 2 → ℚ⟦X⟧) :
      ℕ → Fin 2 → ℚ⟦X⟧)) = 0 := hg
  have h := congrFun (congrFun hg' k) 0
  rw [Finset.sum_apply, Finset.sum_apply, Finset.sum_eq_single k
    (fun j _ hjk => by rw [Pi.smul_apply, Pi.single_eq_of_ne (Ne.symm hjk), smul_zero,
      Pi.zero_apply]) (fun h' => absurd hk h')] at h
  simpa using h

/-- `seqTwoDimModule` is not finitely generated over `ℚ⟦h⟧`: it holds the infinite linearly
independent family `seqBasis`.
Catalogue: qt-def-complete-module-over-uh-sl2. -/
theorem seqTwoDimModule_not_finite : ¬ Module.Finite ℚ⟦X⟧ seqTwoDimModule := fun _ =>
  @not_finite ℕ _ seqBasis_linearIndependent.finite

/-- `K - K⁻¹` does not kill `seqBasis 0`: its term at place `0` is `(v - v⁻¹) e₀ ≠ 0`, as in
`twoDimModule_cartan_ne_zero`; on `unitModule_prepWitness` it acts by `0`
(`unitModule_prepWitness_cartan_eq_zero`).
Catalogue: qt-def-complete-module-over-uh-sl2. -/
theorem seqTwoDimModule_cartan_ne_zero : (K 0 - Kinv 0 : Uh) • seqBasis 0 ≠ 0 := fun h =>
  twoDimModule_cartan_ne_zero (by exact congrFun h 0)

/-- On the bare type `ℕ → ℚ⟦h⟧²`: `Σ_{j < n} h^j e₀ δⱼ ≡ (h^k e₀)ₖ` modulo `h^n`. -/
theorem seq_partialSums_smodEq (n : ℕ) :
    (∑ j ∈ Finset.range n, ((X : ℚ⟦X⟧) ^ j) •
        (Pi.single j (Pi.single 0 1 : Fin 2 → ℚ⟦X⟧) : ℕ → Fin 2 → ℚ⟦X⟧)) ≡
      (fun k => ((X : ℚ⟦X⟧) ^ k) • (Pi.single 0 1 : Fin 2 → ℚ⟦X⟧))
      [SMOD ((Ideal.span {X} : Ideal ℚ⟦X⟧) ^ n • ⊤ :
        Submodule ℚ⟦X⟧ (ℕ → Fin 2 → ℚ⟦X⟧))] := by
  refine UhTwoDimRep.smodEq_seq_iff.2 fun k i => UhTwoDimRep.smodEq_pow_iff_dvd.2 ?_
  by_cases hk : k < n
  · have h1 : (∑ j ∈ Finset.range n, ((X : ℚ⟦X⟧) ^ j) •
        (Pi.single j (Pi.single 0 1 : Fin 2 → ℚ⟦X⟧) : ℕ → Fin 2 → ℚ⟦X⟧)) k =
        ((X : ℚ⟦X⟧) ^ k) • (Pi.single 0 1 : Fin 2 → ℚ⟦X⟧) := by
      rw [Finset.sum_apply, Finset.sum_eq_single k
        (fun j _ hjk => by rw [Pi.smul_apply, Pi.single_eq_of_ne (Ne.symm hjk), smul_zero])
        (fun h => absurd (Finset.mem_range.2 hk) h), Pi.smul_apply, Pi.single_eq_same]
    rw [h1, sub_self]
    exact dvd_zero _
  · have h0 : (∑ j ∈ Finset.range n, ((X : ℚ⟦X⟧) ^ j) •
        (Pi.single j (Pi.single 0 1 : Fin 2 → ℚ⟦X⟧) : ℕ → Fin 2 → ℚ⟦X⟧)) k = 0 := by
      rw [Finset.sum_apply]
      exact Finset.sum_eq_zero fun j hj => by
        rw [Pi.smul_apply, Pi.single_eq_of_ne (by rintro rfl; exact hk (Finset.mem_range.1 hj)),
          smul_zero]
    rw [h0, Pi.zero_apply, zero_sub, dvd_neg]
    exact Dvd.dvd.mul_right (pow_dvd_pow X (not_lt.1 hk)) _

/-- A limit (not proved here); the field is not used: the partial sums
`Σ_{k < n} h^k · seqBasis k` (the sequence with no limit in `ℕ →₀ ℚ⟦h⟧`) converge h-adically to
the sequence `(h^k e₀)ₖ`,
which has no zero term (`seqTwoDimModule_limit_ne_zero`).
Catalogue: qt-def-complete-module-over-uh-sl2. -/
theorem seqTwoDimModule_partialSums_tendsto (n : ℕ) :
    (∑ k ∈ Finset.range n, ((X : ℚ⟦X⟧) ^ k) • seqBasis k : seqTwoDimModule) ≡
      ((fun k => ((X : ℚ⟦X⟧) ^ k) • (Pi.single 0 1 : Fin 2 → ℚ⟦X⟧) :
        ℕ → Fin 2 → ℚ⟦X⟧) : seqTwoDimModule)
      [SMOD ((Ideal.span {X} : Ideal ℚ⟦X⟧) ^ n • ⊤ : Submodule ℚ⟦X⟧ seqTwoDimModule)] :=
  seq_partialSums_smodEq n

/-- Each term `h^k e₀` of the limit in `seqTwoDimModule_partialSums_tendsto` is nonzero, so the
limit lies outside the finitely supported sequences. The statement is about `Fin 2 → ℚ⟦X⟧` alone.
Catalogue: qt-def-complete-module-over-uh-sl2. -/
theorem seqTwoDimModule_limit_ne_zero (k : ℕ) :
    ((X : ℚ⟦X⟧) ^ k) • (Pi.single 0 1 : Fin 2 → ℚ⟦X⟧) ≠ 0 := fun h => by
  have h0 := congrFun h 0
  simp at h0

/-- `U_h` as a left module over itself, an object of `Mod_{U_h}`: h-adically complete and
separated by `UhRegular.isAdicComplete_uh`, which uses that the relation ideal is the h-adic
closure of the relations. Not finitely generated (not proved here).
Catalogue: qt-def-complete-module-over-uh-sl2. -/
def regularModule : CompleteModule.{0} where
  carrier := Uh
  isModule := inferInstance
  isScalarTower := inferInstance
  isAdicComplete := UhRegular.isAdicComplete_uh

/-- `E` does not kill `1` in `regularModule`: its image `E` is not `0` in `U_h`, since it acts by
`e₁₂ ≠ 0` on `V₁`. On `unitModule_prepWitness`, `E` acts by `0`.
Catalogue: qt-def-complete-module-over-uh-sl2. -/
theorem regularModule_E_smul_one_ne_zero :
    (gen (0 : Fin 1) .E : Uh) • (1 : Uh) ≠ (0 : regularModule) := fun h => by
  have h' : (gen (0 : Fin 1) .E : Uh) * 1 = 0 := h
  rw [mul_one] at h'
  have h2 := congrArg (fun M => M 0 1) (congrArg UhTwoDimRep.uhRep h')
  simp [UhTwoDimRep.uhRep_gen, UhTwoDimRep.genMatrix] at h2

/-- `K - K⁻¹` does not kill `1` in `regularModule`: it acts on `e₀ ∈ V₁` by `v - v⁻¹ ≠ 0`
(`twoDimModule_cartan_ne_zero`); on `unitModule_prepWitness` it acts by `0`.
Catalogue: qt-def-complete-module-over-uh-sl2. -/
theorem regularModule_cartan_ne_zero :
    (K 0 - Kinv 0 : Uh) • (1 : Uh) ≠ (0 : regularModule) := fun h => by
  have h' : (K 0 - Kinv 0 : Uh) * 1 = 0 := h
  rw [mul_one] at h'
  refine twoDimModule_cartan_ne_zero ?_
  let _ : Module Uh (Fin 2 → ℚ⟦X⟧) := UhTwoDimRep.vecModule
  show (K 0 - Kinv 0 : Uh) • (Pi.single 0 1 : Fin 2 → ℚ⟦X⟧) = 0
  rw [h', zero_smul]

end SlTwoBraided.Sanity

end
