import Canon.RingTheory.WittVector.Big.Basic
import Mathlib.Data.Nat.Cast.Field
import Mathlib.RingTheory.WittVector.Teichmuller
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

universe v
open CategoryTheory MvPolynomial

/-- The logarithm `∑_{i ≥ 1} X^i / i` of the multiplicative formal group law `X + Y − XY`. -/
noncomputable def logGm : PowerSeries ℚ := PowerSeries.mk fun i : ℕ ↦ (i : ℚ)⁻¹

private theorem bigWittPolynomial_one' (R : Type*) [CommRing R] : bigWittPolynomial R 1 = X 1 := by
  show ∑ d ∈ Nat.divisors 1, C (d : R) * X d.toPNat' ^ (1 / d) = X 1
  have h1 : Nat.toPNat' 1 = 1 := rfl
  simp [h1]

private theorem bigWittPolynomial_two' (R : Type*) [CommRing R] :
    bigWittPolynomial R 2 = X 1 ^ 2 + 2 * X 2 := by
  show ∑ d ∈ Nat.divisors 2, C (d : R) * X d.toPNat' ^ (2 / d) = X 1 ^ 2 + 2 * X 2
  have h1 : Nat.toPNat' 1 = 1 := rfl
  have h2 : Nat.toPNat' 2 = 2 := rfl
  rw [Nat.prime_two.divisors, Finset.sum_pair (by decide)]
  simp [h1, h2]
  exact map_ofNat _ 2

private theorem C_half_mul_two {σ : Type*} : (C (2⁻¹ : ℚ) : MvPolynomial σ ℚ) * 2 = 1 := by
  rw [← map_ofNat (C (σ := σ)) 2, ← C_mul]
  norm_num

open scoped Classical in
private theorem coeff_preimageCoeffs {A K σ : Type*} [CommRing A] [CommRing K] [Algebra A K]
    (P : MvPolynomial σ K) (m : σ →₀ ℕ) : coeff m (P.preimageCoeffs A) =
      if coeff m P = 0 then 0 else Function.invFun (algebraMap A K) (coeff m P) := rfl

private theorem preimageCoeffs_map {A K σ : Type*} [CommRing A] [CommRing K] [Algebra A K]
    (h : Function.Injective (algebraMap A K)) (Q : MvPolynomial σ A) :
    (map (algebraMap A K) Q).preimageCoeffs A = Q := by
  ext m
  rw [coeff_preimageCoeffs, coeff_map]
  split_ifs with h0
  · exact (h (h0.trans (map_zero _).symm)).symm
  · exact Function.leftInverse_invFun h _

private theorem preimageCoeffs_eq_of_eq_map {A K σ : Type*} [CommRing A] [CommRing K]
    [Algebra A K] (h : Function.Injective (algebraMap A K)) {P : MvPolynomial σ K}
    {Q : MvPolynomial σ A} (hPQ : P = map (algebraMap A K) Q) : P.preimageCoeffs A = Q :=
  hPQ ▸ preimageCoeffs_map h Q

private theorem bigWittStructureRat_eq {idx : Type*} (Φ : MvPolynomial idx ℚ) (m : ℕ+) :
    bigWittStructureRat Φ m = C (((m : ℕ) : ℚ)⁻¹) *
      (bind₁ (fun i ↦ rename (Prod.mk i) (bigWittPolynomial ℚ m)) Φ -
        ∑ d ∈ (m : ℕ).properDivisors,
          C (d : ℚ) * bigWittStructureRat Φ d.toPNat' ^ ((m : ℕ) / d)) := by
  conv_lhs => rw [bigWittStructureRat]
  congr 2
  exact Finset.sum_attach _
    (fun d : ℕ ↦ C (d : ℚ) * bigWittStructureRat Φ d.toPNat' ^ ((m : ℕ) / d))

private theorem bigWittStructureRat_one' {idx : Type*} (Φ : MvPolynomial idx ℚ) :
    bigWittStructureRat Φ 1 = bind₁ (fun i ↦ X (i, 1)) Φ := by
  rw [bigWittStructureRat_eq]
  simp [bigWittPolynomial_one']

private theorem bigWittStructureRat_two' {idx : Type*} (Φ : MvPolynomial idx ℚ) :
    bigWittStructureRat Φ 2 = C (2⁻¹ : ℚ) *
      (bind₁ (fun i ↦ rename (Prod.mk i) (X 1 ^ 2 + 2 * X 2)) Φ -
        bind₁ (fun i ↦ X (i, 1)) Φ ^ 2) := by
  rw [bigWittStructureRat_eq, bigWittPolynomial_two']
  have h1 : Nat.toPNat' 1 = 1 := rfl
  simp only [PNat.val_ofNat, Nat.prime_two.properDivisors, Finset.sum_singleton, h1,
    bigWittStructureRat_one', Nat.cast_one, C_1, one_mul, Nat.div_one, Nat.cast_ofNat]

private theorem bigWittGhostInv_eq {σ : Type*} (g : ℕ+ → MvPolynomial σ ℚ) (m : ℕ+) :
    bigWittGhostInv g m = C (((m : ℕ) : ℚ)⁻¹) * (g m - ∑ d ∈ (m : ℕ).properDivisors,
      C (d : ℚ) * bigWittGhostInv g d.toPNat' ^ ((m : ℕ) / d)) := by
  conv_lhs => rw [bigWittGhostInv]
  congr 2
  exact Finset.sum_attach _
    (fun d : ℕ ↦ C (d : ℚ) * bigWittGhostInv g d.toPNat' ^ ((m : ℕ) / d))

private theorem bigWittGhostInv_one {σ : Type*} (g : ℕ+ → MvPolynomial σ ℚ) :
    bigWittGhostInv g 1 = g 1 := by
  rw [bigWittGhostInv_eq]
  simp

private theorem add_coeff' {R B : Type*} [CommRing R] [CommRing B] [Algebra R B]
    {S : ℕ+ → MvPolynomial (Fin 2 × ℕ+) R} (x y : GenWittVector S B) (n : ℕ+) :
    (x + y).coeff n = aeval (Function.uncurry ![x.coeff, y.coeff]) (S n) := rfl

private theorem unscaledWittPolynomial_X {K : Type*} [CommRing K] (n : ℕ+) :
    (PowerSeries.X : PowerSeries K).unscaledWittPolynomial n = X n := by
  unfold PowerSeries.unscaledWittPolynomial
  rw [Finset.sum_eq_single (n : ℕ)]
  · simp [PowerSeries.coeff_X, Nat.div_self n.pos, PNat.coe_toPNat']
  · intro d hd hne
    have h : (n : ℕ) / d ≠ 1 := fun h ↦
      hne (Nat.eq_of_dvd_of_div_eq_one (Nat.dvd_of_mem_divisors hd) h)
    simp [PowerSeries.coeff_X, h]
  · intro h
    exact absurd (Nat.mem_divisors_self _ n.ne_zero) h

private theorem wittPolynomial_X (n : ℕ+) :
    (PowerSeries.X : PowerSeries ℚ).wittPolynomial n = C ((n : ℕ) : ℚ) * X n := by
  unfold PowerSeries.wittPolynomial
  rw [Finset.sum_eq_single (n : ℕ)]
  · simp [PowerSeries.coeff_X, Nat.div_self n.pos, PNat.coe_toPNat']
  · intro d hd hne
    have h : (n : ℕ) / d ≠ 1 := fun h ↦
      hne (Nat.eq_of_dvd_of_div_eq_one (Nat.dvd_of_mem_divisors hd) h)
    simp [PowerSeries.coeff_X, h]
  · intro h
    exact absurd (Nat.mem_divisors_self _ n.ne_zero) h

private theorem div_ne_one_of_mem_properDivisors {n d : ℕ} (hd : d ∈ n.properDivisors) :
    n / d ≠ 1 := fun h ↦
  (Nat.mem_properDivisors.1 hd).2.ne (Nat.eq_of_dvd_of_div_eq_one (Nat.mem_properDivisors.1 hd).1 h)

private theorem unscaledWittAdd_eq {K : Type*} [CommRing K] (f : PowerSeries K) (n : ℕ+) :
    f.unscaledWittAdd n = rename (Prod.mk (0 : Fin 2)) (f.unscaledWittPolynomial n) +
      rename (Prod.mk (1 : Fin 2)) (f.unscaledWittPolynomial n) -
      ∑ d ∈ (n : ℕ).properDivisors,
        C (PowerSeries.coeff ((n : ℕ) / d) f) * f.unscaledWittAdd d.toPNat' ^ ((n : ℕ) / d) := by
  conv_lhs => rw [PowerSeries.unscaledWittAdd]
  congr 1
  exact Finset.sum_attach _ (fun d : ℕ ↦
    C (PowerSeries.coeff ((n : ℕ) / d) f) * f.unscaledWittAdd d.toPNat' ^ ((n : ℕ) / d))

private theorem wittAdd_eq (f : PowerSeries ℚ) (n : ℕ+) :
    f.wittAdd n = C (algebraMap ℚ ℚ ((n : ℕ) : ℚ)⁻¹) *
      (rename (Prod.mk (0 : Fin 2)) (f.wittPolynomial n) +
        rename (Prod.mk (1 : Fin 2)) (f.wittPolynomial n) -
        ∑ d ∈ (n : ℕ).properDivisors, C (((n : ℕ) : ℚ) * PowerSeries.coeff ((n : ℕ) / d) f) *
          f.wittAdd d.toPNat' ^ ((n : ℕ) / d)) := by
  conv_lhs => rw [PowerSeries.wittAdd]
  congr 2
  exact Finset.sum_attach _ (fun d : ℕ ↦ C (((n : ℕ) : ℚ) * PowerSeries.coeff ((n : ℕ) / d) f) *
    f.wittAdd d.toPNat' ^ ((n : ℕ) / d))

private theorem unscaledWittAdd_X {K : Type*} [CommRing K] (n : ℕ+) :
    (PowerSeries.X : PowerSeries K).unscaledWittAdd n = X (0, n) + X (1, n) := by
  rw [unscaledWittAdd_eq, unscaledWittPolynomial_X, rename_X, rename_X, Finset.sum_eq_zero,
    sub_zero]
  intro d hd
  simp [PowerSeries.coeff_X, div_ne_one_of_mem_properDivisors hd]

private theorem wittAdd_X (n : ℕ+) :
    (PowerSeries.X : PowerSeries ℚ).wittAdd n = X (0, n) + X (1, n) := by
  rw [wittAdd_eq, wittPolynomial_X, Finset.sum_eq_zero, sub_zero]
  · have hn : ((n : ℕ) : ℚ) ≠ 0 := by exact_mod_cast n.ne_zero
    simp only [map_mul, rename_C, rename_X, Algebra.algebraMap_self_apply]
    rw [← mul_add, ← mul_assoc, ← C_mul, inv_mul_cancel₀ hn, C_1, one_mul]
  · intro d hd
    simp [PowerSeries.coeff_X, div_ne_one_of_mem_properDivisors hd]

private theorem unscaledWittPolynomial_logGm_one : logGm.unscaledWittPolynomial 1 = X 1 := by
  unfold PowerSeries.unscaledWittPolynomial
  have h1 : Nat.toPNat' 1 = 1 := rfl
  simp [h1, logGm]

private theorem unscaledWittPolynomial_logGm_two :
    logGm.unscaledWittPolynomial 2 = C (2⁻¹ : ℚ) * X 1 ^ 2 + X 2 := by
  unfold PowerSeries.unscaledWittPolynomial
  have h1 : Nat.toPNat' 1 = 1 := rfl
  have h2 : Nat.toPNat' 2 = 2 := rfl
  simp only [PNat.val_ofNat]
  rw [Nat.prime_two.divisors, Finset.sum_pair (by decide)]
  simp [h1, h2, logGm]

private theorem unscaledWittAdd_logGm_one : logGm.unscaledWittAdd 1 = X (0, 1) + X (1, 1) := by
  rw [unscaledWittAdd_eq, unscaledWittPolynomial_logGm_one]
  simp

private theorem unscaledWittAdd_logGm_two : logGm.unscaledWittAdd 2 =
    map (algebraMap ℤ ℚ) (X (0, 2) + X (1, 2) - X (0, 1) * X (1, 1)) := by
  rw [unscaledWittAdd_eq, unscaledWittPolynomial_logGm_two]
  have h1 : Nat.toPNat' 1 = 1 := rfl
  simp only [PNat.val_ofNat, Nat.prime_two.properDivisors, Finset.sum_singleton, h1]
  rw [unscaledWittAdd_logGm_one]
  simp only [logGm, PowerSeries.coeff_mk, Nat.div_one, Nat.cast_ofNat, map_add, map_sub, map_mul,
    map_pow, rename_C, rename_X, map_X]
  linear_combination (-(X (0, 1) * X (1, 1)) : MvPolynomial (Fin 2 × ℕ+) ℚ) * C_half_mul_two

private theorem wittPolynomial_logGm (n : ℕ+) : logGm.wittPolynomial n = bigWittPolynomial ℚ n := by
  unfold PowerSeries.wittPolynomial bigWittPolynomial
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hd0 : (d : ℚ) ≠ 0 := by exact_mod_cast (Nat.pos_of_mem_divisors hd).ne'
  have hn0 : ((n : ℕ) : ℚ) ≠ 0 := by exact_mod_cast n.ne_zero
  simp only [logGm, PowerSeries.coeff_mk]
  rw [Nat.cast_div (Nat.dvd_of_mem_divisors hd) hd0,
    show ((n : ℕ) : ℚ) * (((n : ℕ) : ℚ) / d)⁻¹ = d by field_simp]

private theorem wittAdd_logGm_one : logGm.wittAdd 1 = X (0, 1) + X (1, 1) := by
  rw [wittAdd_eq, wittPolynomial_logGm, bigWittPolynomial_one']
  simp

private theorem wittAdd_logGm_two :
    logGm.wittAdd 2 = map (algebraMap ℤ ℚ) (X (0, 2) + X (1, 2) - X (0, 1) * X (1, 1)) := by
  rw [wittAdd_eq, wittPolynomial_logGm, bigWittPolynomial_two']
  have h1 : Nat.toPNat' 1 = 1 := rfl
  simp only [PNat.val_ofNat, Nat.prime_two.properDivisors, Finset.sum_singleton, h1]
  rw [wittAdd_logGm_one]
  simp only [logGm, PowerSeries.coeff_mk, Nat.div_one, Nat.cast_ofNat,
    Algebra.algebraMap_self_apply, map_add, map_sub, map_mul, map_pow, map_ofNat, rename_X, map_X]
  linear_combination (X (0, 2) + X (1, 2) - X (0, 1) * X (1, 1) -
    C (2⁻¹ : ℚ) * (X (0, 1) + X (1, 1)) ^ 2 : MvPolynomial (Fin 2 × ℕ+) ℚ) * C_half_mul_two

private theorem unscaledWittPolynomial_logGm_three :
    logGm.unscaledWittPolynomial 3 = C (3⁻¹ : ℚ) * X 1 ^ 3 + X 3 := by
  unfold PowerSeries.unscaledWittPolynomial
  have h1 : Nat.toPNat' 1 = 1 := rfl
  have h3 : Nat.toPNat' 3 = 3 := rfl
  simp only [PNat.val_ofNat]
  rw [Nat.prime_three.divisors, Finset.sum_pair (by decide)]
  simp [h1, h3, logGm]

private theorem coeff_subst_eq_sum {R : Type*} [CommRing R] {a : PowerSeries R}
    (ha : PowerSeries.constantCoeff a = 0) (f : PowerSeries R) (n : ℕ) :
    PowerSeries.coeff n (f.subst a) =
      ∑ d ∈ Finset.range (n + 1), PowerSeries.coeff d f * PowerSeries.coeff n (a ^ d) := by
  rw [PowerSeries.coeff_subst' (PowerSeries.HasSubst.of_constantCoeff_zero' ha),
    finsum_eq_sum_of_support_subset (s := Finset.range (n + 1))]
  · rfl
  · intro d hd
    rw [Function.mem_support] at hd
    rw [Finset.coe_range, Set.mem_Iio]
    by_contra hlt
    apply hd
    obtain ⟨b, rfl⟩ := PowerSeries.X_dvd_iff.mpr ha
    rw [mul_pow, PowerSeries.coeff_X_pow_mul', if_neg (by omega), smul_zero]

private theorem coeff_subst_one {R : Type*} [CommRing R] {a : PowerSeries R}
    (ha : PowerSeries.constantCoeff a = 0) (f : PowerSeries R) :
    PowerSeries.coeff 1 (f.subst a) = PowerSeries.coeff 1 f * PowerSeries.coeff 1 a := by
  rw [coeff_subst_eq_sum ha]
  simp only [Nat.reduceAdd, Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton,
    PowerSeries.coeff_zero_eq_constantCoeff, pow_zero, PowerSeries.coeff_one, one_ne_zero,
    ↓reduceIte, mul_zero, pow_one, zero_add]

private theorem coeff_subst_two {R : Type*} [CommRing R] {a : PowerSeries R}
    (ha : PowerSeries.constantCoeff a = 0) (f : PowerSeries R) :
    PowerSeries.coeff 2 (f.subst a) = PowerSeries.coeff 1 f * PowerSeries.coeff 2 a +
      PowerSeries.coeff 2 f * PowerSeries.coeff 1 a ^ 2 := by
  rw [coeff_subst_eq_sum ha]
  simp only [Nat.reduceAdd, Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton,
    PowerSeries.coeff_zero_eq_constantCoeff, pow_zero, PowerSeries.coeff_one, OfNat.ofNat_ne_zero,
    ↓reduceIte, mul_zero, pow_succ, one_mul, zero_add, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_succ, ha, zero_mul, Finset.HasAntidiagonal.antidiagonal_zero,
    add_zero]

private theorem coeff_subst_three {R : Type*} [CommRing R] {a : PowerSeries R}
    (ha : PowerSeries.constantCoeff a = 0) (f : PowerSeries R) :
    PowerSeries.coeff 3 (f.subst a) = PowerSeries.coeff 1 f * PowerSeries.coeff 3 a +
      2 * PowerSeries.coeff 2 f * PowerSeries.coeff 1 a * PowerSeries.coeff 2 a +
      PowerSeries.coeff 3 f * PowerSeries.coeff 1 a ^ 3 := by
  rw [coeff_subst_eq_sum ha]
  simp only [Nat.reduceAdd, Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton,
    PowerSeries.coeff_zero_eq_constantCoeff, pow_zero, PowerSeries.coeff_one, OfNat.ofNat_ne_zero,
    ↓reduceIte, mul_zero, pow_succ, one_mul, zero_add, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_succ, ha, zero_mul, Finset.HasAntidiagonal.antidiagonal_zero,
    add_zero, add_left_inj, add_right_inj]
  ring

/-- The second Witt addition polynomial over `ℤ` is `L_2 = X_2 + Y_2 − X_1 Y_1`.
See more: Hazewinkel, Formal Groups and Applications, §17.1, formula (17.1.12).
Catalogue: ht-con-addition-and-multiplication-polynomials-for-witt-vectors. -/
theorem BigWittVector.wittAdd_two :
    BigWittVector.wittAdd 2 = X (0, 2) + X (1, 2) - X (0, 1) * X (1, 1) := by
  have h : bigWittStructureRat (X 0 + X 1 : MvPolynomial (Fin 2) ℚ) 2 =
      map (algebraMap ℤ ℚ) (X (0, 2) + X (1, 2) - X (0, 1) * X (1, 1)) := by
    rw [bigWittStructureRat_two']
    simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, bind₁_X_right, rename_X, map_X]
    linear_combination (X (0, 2) + X (1, 2) - X (0, 1) * X (1, 1) : MvPolynomial (Fin 2 × ℕ+) ℚ) *
      C_half_mul_two
  rw [BigWittVector.wittAdd, h, preimageCoeffs_map (RingHom.injective_int _)]

/-- The first Witt multiplication polynomial is `Π_1 = X_1 Y_1`.
See more: Hazewinkel, Formal Groups and Applications, §17.1, formula (17.1.12).
Catalogue: ht-con-addition-and-multiplication-polynomials-for-witt-vectors. -/
theorem BigWittVector.wittMul_one : BigWittVector.wittMul 1 = X (0, 1) * X (1, 1) := by
  have h : bigWittStructureRat (X 0 * X 1 : MvPolynomial (Fin 2) ℚ) 1 =
      map (algebraMap ℤ ℚ) (X (0, 1) * X (1, 1)) := by
    rw [bigWittStructureRat_one']
    simp only [map_mul, bind₁_X_right, map_X]
  rw [BigWittVector.wittMul, h, preimageCoeffs_map (RingHom.injective_int _)]

/-- The second Witt negation polynomial is `ι_2 = −X_2 − X_1^2`, not `−X_2`.
See more: Hazewinkel, Formal Groups and Applications, §17.1, formula (17.1.12).
Catalogue: ht-con-addition-and-multiplication-polynomials-for-witt-vectors. -/
theorem BigWittVector.wittNeg_two : BigWittVector.wittNeg 2 = -X (0, 2) - X (0, 1) ^ 2 := by
  have h : bigWittStructureRat (-X 0 : MvPolynomial (Fin 1) ℚ) 2 =
      map (algebraMap ℤ ℚ) (-X (0, 2) - X (0, 1) ^ 2) := by
    rw [bigWittStructureRat_two']
    simp only [map_neg, map_add, map_sub, map_mul, map_pow, map_ofNat, bind₁_X_right, rename_X,
      map_X]
    linear_combination (-X (0, 2) - X (0, 1) ^ 2 : MvPolynomial (Fin 1 × ℕ+) ℚ) * C_half_mul_two
  rw [BigWittVector.wittNeg, h, preimageCoeffs_map (RingHom.injective_int _)]

/-- In `W(ℤ)`, `1 + 1 = (2, −1, …)`: its second coordinate is `L_2(1, 0; 1, 0) = −1`.
See more: Hazewinkel, Formal Groups and Applications, §17.1, Construction (17.1.13).
Catalogue: ht-con-ring-of-big-witt-vectors. -/
theorem BigWittVector.one_add_one_coeff_two : (1 + 1 : BigWittVector ℤ).coeff 2 = -1 := by
  show aeval (Function.uncurry ![(1 : BigWittVector ℤ).coeff, (1 : BigWittVector ℤ).coeff])
    (BigWittVector.wittAdd 2) = -1
  have h1 : ∀ n, (1 : BigWittVector ℤ).coeff n = if n = 1 then 1 else 0 := fun _ ↦ rfl
  rw [BigWittVector.wittAdd_two]
  simp [h1]

/-- Characterisation: the unit `1` of `W(ℤ)` has second ghost component `w_2(1) = 1`.
See more: Hazewinkel, Formal Groups and Applications, §17.1, Construction (17.1.13).
Catalogue: ht-con-ring-of-big-witt-vectors. -/
theorem BigWittVector.aeval_one_bigWittPolynomial_two :
    aeval (1 : BigWittVector ℤ).coeff (bigWittPolynomial ℤ 2) = 1 := by
  have h1 : ∀ n, (1 : BigWittVector ℤ).coeff n = if n = 1 then 1 else 0 := fun _ ↦ rfl
  rw [bigWittPolynomial_two']
  simp [h1]

/-- In `W(ℤ)`, `−1 = (−1, −1, …)`: its second coordinate is `ι_2(1, 0) = −1`.
See more: Hazewinkel, Formal Groups and Applications, §17.1, Construction (17.1.13).
Catalogue: ht-con-ring-of-big-witt-vectors. -/
theorem BigWittVector.neg_one_coeff_two : (-1 : BigWittVector ℤ).coeff 2 = -1 := by
  show aeval (fun i ↦ (1 : BigWittVector ℤ).coeff i.2) (BigWittVector.wittNeg 2) = -1
  have h1 : ∀ n, (1 : BigWittVector ℤ).coeff n = if n = 1 then 1 else 0 := fun _ ↦ rfl
  rw [BigWittVector.wittNeg_two]
  simp [h1]

/-- Characterisation: the second ghost component is multiplicative on `W(A)`,
`w_2(a b) = w_2(a) w_2(b)`, i.e. `Π_2 = X_1^2 Y_2 + X_2 Y_1^2 + 2 X_2 Y_2` and `Π_1 = X_1 Y_1`.
See more: Hazewinkel, Formal Groups and Applications, §17.1, Construction (17.1.13).
Catalogue: ht-con-ring-of-big-witt-vectors. -/
theorem BigWittVector.aeval_mul_bigWittPolynomial_two {A : Type*} [CommRing A]
    (a b : BigWittVector A) :
    aeval (a * b).coeff (bigWittPolynomial ℤ 2) =
      aeval a.coeff (bigWittPolynomial ℤ 2) * aeval b.coeff (bigWittPolynomial ℤ 2) := by
  have h : bigWittStructureRat (X 0 * X 1 : MvPolynomial (Fin 2) ℚ) 2 =
      map (algebraMap ℤ ℚ) (X (0, 1) ^ 2 * X (1, 2) + X (0, 2) * X (1, 1) ^ 2 +
        2 * X (0, 2) * X (1, 2)) := by
    rw [bigWittStructureRat_two']
    simp only [map_add, map_mul, map_pow, map_ofNat, bind₁_X_right, rename_X, map_X]
    linear_combination (X (0, 1) ^ 2 * X (1, 2) + X (0, 2) * X (1, 1) ^ 2 +
      2 * X (0, 2) * X (1, 2) : MvPolynomial (Fin 2 × ℕ+) ℚ) * C_half_mul_two
  have hc : ∀ n, (a * b).coeff n =
      aeval (Function.uncurry ![a.coeff, b.coeff]) (BigWittVector.wittMul n) := fun _ ↦ rfl
  rw [bigWittPolynomial_two']
  simp only [map_add, map_mul, map_pow, map_ofNat, aeval_X]
  rw [hc, hc, BigWittVector.wittMul_one, BigWittVector.wittMul, h,
    preimageCoeffs_map (RingHom.injective_int _)]
  simp [Function.uncurry]
  ring

/-- `ι(γ_W(t)) = γ_{W,p}(t)`: substituting the curve `γ_W(t) = (t, 0, 0, …)` into `ι`
gives the Teichmüller curve `(t, 0, 0, …)` of `W_{p∞}`.
See more: Hazewinkel, Formal Groups and Applications, (27.7.4).
Catalogue: ht-con-the-formal-group-law-w-p-x-y-and-the-maps-x-e-p-x. -/
theorem BigWittVector.pTypicalQuotient_curve (p : ℕ) [hp : Fact p.Prime] (i : ℕ) :
    aeval (fun d : ℕ+ ↦ if d = 1 then (PowerSeries.X : PowerSeries ℤ) else 0)
      (BigWittVector.pTypicalQuotient p i) =
      (WittVector.teichmuller p (PowerSeries.X : PowerSeries ℤ)).coeff i := by
  rw [BigWittVector.pTypicalQuotient, aeval_X]
  rcases i with _ | i
  · have h1 : (p ^ 0).toPNat' = 1 := rfl
    rw [if_pos h1, WittVector.teichmuller_coeff_zero]
  · have hne : (p ^ (i + 1)).toPNat' ≠ 1 := by
      intro h
      have h' := congrArg PNat.val h
      rw [PNat.toPNat'_coe (pow_pos hp.out.pos _)] at h'
      exact (Nat.one_lt_pow (Nat.succ_ne_zero i) hp.out.one_lt).ne' h'
    rw [if_neg hne, WittVector.teichmuller_coeff_pos (p := p) _ (i + 1) (Nat.succ_pos i)]

/-- Characterisation: `ι_{p}(X) = X_{p}`: for `p = 3` the component of index `1` is `X_3`.
See more: Hazewinkel, Formal Groups and Applications, (27.7.4).
Catalogue: ht-con-the-formal-group-law-w-p-x-y-and-the-maps-x-e-p-x. -/
theorem BigWittVector.pTypicalQuotient_three_one : BigWittVector.pTypicalQuotient 3 1 = X 3 := rfl

/-- Characterisation: `ι ∘ e_p = id` at `p = 2`, index `2`: the `2`-nd component of `e_2(X)`
over `ℤ_(2)` is `X_1` (Mathlib's index for `X_2`).
See more: Hazewinkel, Formal Groups and Applications, (27.7.4).
Catalogue: ht-con-the-formal-group-law-w-p-x-y-and-the-maps-x-e-p-x. -/
theorem BigWittVector.pTypicalSection_two_two [Fact (Nat.Prime 2)] :
    BigWittVector.pTypicalSection 2 2 = X 1 := by
  have hlog1 : Nat.log 2 1 = 0 := Nat.log_one_right 2
  have hlog2 : Nat.log 2 2 = 1 := Nat.log_eq_of_pow_le_of_lt_pow (by norm_num) (by norm_num)
  have h1 : Nat.toPNat' 1 = 1 := rfl
  unfold BigWittVector.pTypicalSection
  apply preimageCoeffs_eq_of_eq_map Subtype.val_injective
  rw [bigWittGhostInv_eq, map_X]
  simp only [PNat.val_ofNat, Nat.prime_two.properDivisors, Finset.sum_singleton, h1,
    bigWittGhostInv_one, Nat.cast_one, C_1, one_mul, Nat.div_one, Nat.cast_ofNat,
    hlog1, hlog2, pow_zero, pow_one, ↓reduceIte, wittPolynomial_zero, wittPolynomial_one,
    map_ofNat]
  linear_combination (X 1 : MvPolynomial ℕ ℚ) * C_half_mul_two

/-- Test (the ghost component of `e_p` vanishes off powers of `p`, and `e_p` is not integral):
for `p = 2` the third component of `e_2(X)` is `−X_1^3 / 3`, with `1/3 ∈ ℤ_(2)`.
See more: Hazewinkel, Formal Groups and Applications, (27.7.4).
Catalogue: ht-con-the-formal-group-law-w-p-x-y-and-the-maps-x-e-p-x. -/
theorem BigWittVector.pTypicalSection_two_three [Fact (Nat.Prime 2)] :
    BigWittVector.pTypicalSection 2 3 =
      -(C (⟨3⁻¹, by rw [Valuation.mem_integer_iff, Rat.padicValuation_le_one_iff,
        Rat.inv_ofNat_den]; decide⟩ : (Rat.padicValuation 2).integer) * X 0 ^ 3) := by
  have hlog1 : Nat.log 2 1 = 0 := Nat.log_one_right 2
  have hlog3 : Nat.log 2 3 = 1 := Nat.log_eq_of_pow_le_of_lt_pow (by norm_num) (by norm_num)
  have h32 : (3 : ℕ) ≠ 2 := by decide
  have h1 : Nat.toPNat' 1 = 1 := rfl
  unfold BigWittVector.pTypicalSection
  apply preimageCoeffs_eq_of_eq_map Subtype.val_injective
  rw [bigWittGhostInv_eq]
  simp only [PNat.val_ofNat, Nat.prime_three.properDivisors, Finset.sum_singleton, h1,
    bigWittGhostInv_one, Nat.cast_one, C_1, one_mul, Nat.div_one, Nat.cast_ofNat,
    hlog1, hlog3, pow_zero, pow_one, h32, ↓reduceIte, wittPolynomial_zero, map_neg, map_mul,
    map_pow, map_C, map_X]
  show _ = -(C (3⁻¹ : ℚ) * X 0 ^ 3)
  ring

/-- Degenerate case: for the additive formal group law (`log = X`), the addition of `W_F(ℤ)` is
coordinatewise.
See more: Hazewinkel, Formal Groups and Applications, §15.3, unnumbered (after (15.3.5)).
Catalogue: ht-con-generalized-witt-vectors-associated-to-a-formal-group-law. -/
theorem generalizedWittVector_X_add_coeff
    (x y : (PowerSeries.X : PowerSeries ℚ).GeneralizedWittVector ℤ) (n : ℕ+) :
    (x + y).coeff n = x.coeff n + y.coeff n := by
  rw [add_coeff', unscaledWittAdd_X, show (X (0, n) + X (1, n) : MvPolynomial (Fin 2 × ℕ+) ℚ) =
    map (algebraMap ℤ ℚ) (X (0, n) + X (1, n)) by simp,
    preimageCoeffs_map (RingHom.injective_int _)]
  simp

/-- For `G_m(X, Y) = X + Y − XY`, `W_F(ℤ)` is the classical `W(ℤ)`:
`(1, 0, …) + (1, 0, …)` has second coordinate `−1`.
See more: Hazewinkel, Formal Groups and Applications, §15.3, unnumbered (after (15.3.5)).
Catalogue: ht-con-generalized-witt-vectors-associated-to-a-formal-group-law. -/
theorem generalizedWittVector_logGm_coeff_two :
    ((⟨fun n ↦ if n = 1 then 1 else 0⟩ + ⟨fun n ↦ if n = 1 then 1 else 0⟩ :
      logGm.GeneralizedWittVector ℤ)).coeff 2 = -1 := by
  rw [add_coeff', unscaledWittAdd_logGm_two, preimageCoeffs_map (RingHom.injective_int _)]
  simp

/-- Degenerate case: for the additive formal group law, `𝒲_F` is the additive
infinite-dimensional law, `Σ_F^n(X; Y) = X_n + Y_n`.
See more: Hazewinkel, Formal Groups and Applications, Addendum (25.1.13).
Catalogue: ht-def-infinite-dimensional-formal-group-law-attached-to-a-formal-g. -/
theorem wittFormalGroup_X (n : ℕ+) :
    (PowerSeries.X : PowerSeries ℚ).wittFormalGroup (RingHom.id ℤ) n = X (0, n) + X (1, n) := by
  rw [PowerSeries.wittFormalGroup, wittAdd_X,
    show (X (0, n) + X (1, n) : MvPolynomial (Fin 2 × ℕ+) ℚ) =
      map (algebraMap ℤ ℚ) (X (0, n) + X (1, n)) by simp,
    preimageCoeffs_map (RingHom.injective_int _), map_id]

/-- For `G_m(X, Y) = X + Y − XY`, `Σ_F^2` is the classical Witt addition polynomial `L_2`.
See more: Hazewinkel, Formal Groups and Applications, Addendum (25.1.13).
Catalogue: ht-def-infinite-dimensional-formal-group-law-attached-to-a-formal-g. -/
theorem wittFormalGroup_logGm_two :
    logGm.wittFormalGroup (RingHom.id ℤ) 2 = BigWittVector.wittAdd 2 := by
  rw [PowerSeries.wittFormalGroup, wittAdd_logGm_two, preimageCoeffs_map (RingHom.injective_int _),
    map_id, BigWittVector.wittAdd_two]

/-- Degenerate case: in `W_F(B)` for the additive formal group law, `0 = (0, 0, …)` is neutral.
See more: Hazewinkel, Formal Groups and Applications, (25.1.10).
Catalogue: ht-def-witt-vector-functor-attached-to-a-formal-group-law. -/
theorem wittVectorFunctor_X_zero_add (B : Type*) [CommRing B]
    (x : GenWittVector ((PowerSeries.X : PowerSeries ℚ).wittFormalGroup (RingHom.id ℤ)) B)
    (n : ℕ+) : (0 + x).coeff n = x.coeff n := by
  have h0 : (0 : GenWittVector
      ((PowerSeries.X : PowerSeries ℚ).wittFormalGroup (RingHom.id ℤ)) B).coeff = 0 := rfl
  rw [add_coeff', wittFormalGroup_X]
  simp [h0]

/-- Test (Hazewinkel (25.1.14)): for `G_m(X, Y) = X + Y − XY`, `W_F(ℤ)` is the classical Witt
group: `(1, 0, …) + (1, 0, …)` has second coordinate `−1`.
See more: Hazewinkel, Formal Groups and Applications, (25.1.10).
Catalogue: ht-def-witt-vector-functor-attached-to-a-formal-group-law. -/
theorem wittVectorFunctor_logGm_coeff_two :
    ((⟨fun n ↦ if n = 1 then 1 else 0⟩ + ⟨fun n ↦ if n = 1 then 1 else 0⟩ :
      GenWittVector (logGm.wittFormalGroup (RingHom.id ℤ)) ℤ)).coeff 2 = -1 := by
  rw [add_coeff', wittFormalGroup_logGm_two, BigWittVector.wittAdd_two]
  simp

/-- Test (Hazewinkel (25.1.14)) on the values of the functor: for `G_m(X, Y) = X + Y − XY` and
every commutative ring `B`, `x + y` in `W_F(B)` has second coordinate `x_2 + y_2 − x_1 y_1`, as in
the classical Witt vectors.
See more: Hazewinkel, Formal Groups and Applications, (25.1.10).
Catalogue: ht-def-witt-vector-functor-attached-to-a-formal-group-law. -/
theorem wittVectorFunctor_logGm_add_coeff_two (B : CommAlgCat.{v} ℤ)
    (x y : (logGm.wittVectorFunctor (RingHom.id ℤ)).obj B) :
    (x + y).coeff 2 = x.coeff 2 + y.coeff 2 - x.coeff 1 * y.coeff 1 := by
  rw [add_coeff', wittFormalGroup_logGm_two, BigWittVector.wittAdd_two]
  simp [Function.uncurry]

/-- Characterisation: `W_F` acts on maps by homomorphisms of the `Σ_F` addition: for an
`A`-algebra map `g : B → C`, `W_F(g)(x + y) = W_F(g)(x) + W_F(g)(y)`.
See more: Hazewinkel, Formal Groups and Applications, (25.1.10).
Catalogue: ht-def-witt-vector-functor-attached-to-a-formal-group-law. -/
theorem wittVectorFunctor_map_add {K : Type*} [CommRing K] [Algebra ℚ K] {A₀ A : Type*}
    [CommRing A₀] [CommRing A] [Algebra A₀ K] (φ : A₀ →+* A) (f : PowerSeries K)
    {B C : CommAlgCat.{v} A} (g : B ⟶ C) (x y : (f.wittVectorFunctor φ).obj B) :
    (f.wittVectorFunctor φ).map g (x + y) =
      (f.wittVectorFunctor φ).map g x + (f.wittVectorFunctor φ).map g y := by
  change (⟨fun n ↦ g.hom (aeval (Function.uncurry ![x.coeff, y.coeff])
      (f.wittFormalGroup φ n))⟩ : GenWittVector (f.wittFormalGroup φ) C) =
    ⟨fun n ↦ aeval (Function.uncurry ![fun m ↦ g.hom (x.coeff m), fun m ↦ g.hom (y.coeff m)])
      (f.wittFormalGroup φ n)⟩
  congr 1
  funext n
  rw [MvPolynomial.comp_aeval_apply]
  congr 2
  funext ⟨i, m⟩
  fin_cases i <;> rfl

/-- Degenerate case: for the additive formal group law, `E_F(x, t) = ∑_{n ≥ 1} x_n t^n`.
See more: Hazewinkel, Formal Groups and Applications, §15.3, (15.3.6).
Catalogue: ht-def-artin-hasse-exponential-2. -/
theorem artinHasseExp_X_coeff (n : ℕ+) :
    PowerSeries.coeff (n : ℕ) ((PowerSeries.X : PowerSeries ℚ).artinHasseExp
      (by rw [PowerSeries.coeff_X, if_pos rfl]; exact isUnit_one)) = X n := by
  have hQ : ∀ (P : PowerSeries (MvPolynomial ℕ+ ℚ)) (hP : P = PowerSeries.X)
      (h : IsUnit (PowerSeries.coeff 1 P)), P.substInvOfIsUnit h = PowerSeries.X := by
    rintro P rfl h
    have := PowerSeries.subst_substInvOfIsUnit_right PowerSeries.X PowerSeries.constantCoeff_X h
    rwa [PowerSeries.subst_X (PowerSeries.HasSubst.substInvOfIsUnit _ h)] at this
  rw [PowerSeries.artinHasseExp, hQ _ (PowerSeries.map_X _),
    PowerSeries.subst_X (PowerSeries.HasSubst.of_constantCoeff_zero' (by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk, dif_neg
        (lt_irrefl 0)])), PowerSeries.coeff_mk, dif_pos n.pos]
  exact unscaledWittPolynomial_X n

/-- For `G_m(X, Y) = X + Y − XY`, `E(x, t) = 1 − ∏_d (1 − x_d t^d)`, whose coefficient of
`t^3` is `x_3 − x_1 x_2`.
See more: Hazewinkel, Formal Groups and Applications, §15.3, (15.3.6).
Catalogue: ht-def-artin-hasse-exponential-2. -/
theorem artinHasseExp_logGm_coeff_three :
    PowerSeries.coeff 3 (logGm.artinHasseExp (by simp [logGm])) = X 3 - X 1 * X 2 := by
  rw [PowerSeries.artinHasseExp]
  generalize_proofs hP
  have hP0 : PowerSeries.constantCoeff (logGm.map (C (σ := ℕ+))) = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map]
    simp [logGm]
  have hQ0 := PowerSeries.constantCoeff_substInvOfIsUnit _ hP
  have hPQ := PowerSeries.subst_substInvOfIsUnit_right _ hP0 hP
  set Q := (logGm.map (C (σ := ℕ+))).substInvOfIsUnit hP
  have e1 := congrArg (PowerSeries.coeff 1) hPQ
  have e2 := congrArg (PowerSeries.coeff 2) hPQ
  have e3 := congrArg (PowerSeries.coeff 3) hPQ
  rw [coeff_subst_one hQ0] at e1
  rw [coeff_subst_two hQ0] at e2
  rw [coeff_subst_three hQ0] at e3
  have hg0 : PowerSeries.constantCoeff (PowerSeries.mk fun n ↦
      if h : 0 < n then logGm.unscaledWittPolynomial ⟨n, h⟩ else 0) = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk,
      dif_neg (lt_irrefl 0)]
  rw [coeff_subst_three hg0]
  simp only [PowerSeries.coeff_map, PowerSeries.coeff_X, logGm, PowerSeries.coeff_mk] at e1 e2 e3
  simp only [PowerSeries.coeff_mk, dif_pos Nat.one_pos, dif_pos Nat.two_pos,
    dif_pos (by norm_num : 0 < 3)]
  change _ * logGm.unscaledWittPolynomial 3 + 2 * _ * logGm.unscaledWittPolynomial 1 *
    logGm.unscaledWittPolynomial 2 + _ * logGm.unscaledWittPolynomial 1 ^ 3 = _
  rw [unscaledWittPolynomial_logGm_one, unscaledWittPolynomial_logGm_two,
    unscaledWittPolynomial_logGm_three]
  norm_num at e1 e2 e3
  simp only [one_div] at e2 e3
  rw [e1] at e2 e3 ⊢
  linear_combination (X 1 ^ 3 : MvPolynomial ℕ+ ℚ) * e3 + 2 * X 1 * X 2 * e2 -
    X 1 * X 2 * C_half_mul_two

noncomputable section

/-- The element `2 = 1 + 1` of the ring `W(ℤ)` of big Witt vectors of `ℤ`, the sum taken with the
Witt addition polynomials `L_n`; its coordinates are `(2, −1, …)`.
See more: Hazewinkel, Formal Groups and Applications, §17.1, Construction (17.1.13).
Catalogue: ht-con-ring-of-big-witt-vectors. -/
def bigWittTwo_prepWitness : BigWittVector ℤ := 1 + 1

/-- The second coordinate of `2 ∈ W(ℤ)` is `L_2(1, 0; 1, 0) = −1`: `2` is not the coordinatewise
sum `(2, 0, …)`.
See more: Hazewinkel, Formal Groups and Applications, §17.1, Construction (17.1.13).
Catalogue: ht-con-ring-of-big-witt-vectors. -/
theorem bigWittTwo_prepWitness_coeff_two : bigWittTwo_prepWitness.coeff 2 = -1 :=
  BigWittVector.one_add_one_coeff_two

/-- The element `(1, 0, …) + (1, 0, …)` of the Witt vector group `W_F(ℤ)` of the multiplicative
formal group law `G_m(X, Y) = X + Y − XY` over `ℤ` (logarithm `logGm`), the sum taken with `Σ_F`;
its coordinates are `(2, −1, …)`, as in the classical `W(ℤ)` (Hazewinkel (25.1.14)).
See more: Hazewinkel, Formal Groups and Applications, (25.1.10).
Catalogue: ht-def-witt-vector-functor-attached-to-a-formal-group-law. -/
def gmWittTwo_prepWitness : GenWittVector (logGm.wittFormalGroup (RingHom.id ℤ)) ℤ :=
  ⟨fun n ↦ if n = 1 then 1 else 0⟩ + ⟨fun n ↦ if n = 1 then 1 else 0⟩

/-- The second coordinate of `(1, 0, …) + (1, 0, …)` in `W_{G_m}(ℤ)` is `−1`, as in `W(ℤ)`.
See more: Hazewinkel, Formal Groups and Applications, (25.1.10).
Catalogue: ht-def-witt-vector-functor-attached-to-a-formal-group-law. -/
theorem gmWittTwo_prepWitness_coeff_two : gmWittTwo_prepWitness.coeff 2 = -1 :=
  wittVectorFunctor_logGm_coeff_two

end

/-- Test (catches a coordinatewise product on `W(A)`): in `W(ℤ)`, `(1, 1, …) · (1, 1, …)` has
second coordinate `Π_2(1, 1; 1, 1) = 1 + 1 + 2 = 4`, not `1 · 1 = 1`; read off from
`w_2(a b) = w_2(a) w_2(b)` with `w_2(1, 1, …) = 3` and `Π_1 = X_1 Y_1`.
See more: Hazewinkel, Formal Groups and Applications, §17.1, Construction (17.1.13).
Catalogue: ht-con-ring-of-big-witt-vectors. -/
theorem BigWittVector.mul_coeff_two_prepKill :
    ((⟨fun _ ↦ 1⟩ * ⟨fun _ ↦ 1⟩ : BigWittVector ℤ)).coeff 2 = 4 := by
  have h := BigWittVector.aeval_mul_bigWittPolynomial_two (⟨fun _ ↦ 1⟩ : BigWittVector ℤ)
    ⟨fun _ ↦ 1⟩
  have h1 : ((⟨fun _ ↦ 1⟩ * ⟨fun _ ↦ 1⟩ : BigWittVector ℤ)).coeff 1 = 1 := by
    show aeval (Function.uncurry ![fun _ ↦ (1 : ℤ), fun _ ↦ 1]) (BigWittVector.wittMul 1) = 1
    rw [BigWittVector.wittMul_one]
    simp [Function.uncurry]
  rw [bigWittPolynomial_two'] at h
  simp only [map_add, map_mul, map_pow, map_ofNat, aeval_X, h1] at h
  linarith

/-- Test (Hazewinkel (25.1.14)) on a value of the functor itself (catches a functor whose values
forget `Σ_F`): for `G_m(X, Y) = X + Y − XY`, `(1, 0, …) + (1, 0, …)` in `W_F(ℤ)` has second
coordinate `−1`, not the coordinatewise `0`.
See more: Hazewinkel, Formal Groups and Applications, (25.1.10).
Catalogue: ht-def-witt-vector-functor-attached-to-a-formal-group-law. -/
theorem wittVectorFunctor_logGm_obj_coeff_two_prepKill :
    ((⟨fun n ↦ if n = 1 then 1 else 0⟩ + ⟨fun n ↦ if n = 1 then 1 else 0⟩ :
      (logGm.wittVectorFunctor (RingHom.id ℤ)).obj (CommAlgCat.of ℤ ℤ))).coeff 2 = -1 :=
  wittVectorFunctor_logGm_coeff_two

/-- Characterisation: the coordinates of a sum in `W_F(B)` are `S_n(x; y)`,
`(x + y)_n = S_n(x_1, x_2, …; y_1, y_2, …)`.
See more: Hazewinkel, Formal Groups and Applications, (25.1.10).
Catalogue: ht-def-witt-vector-functor-attached-to-a-formal-group-law. -/
@[simp] theorem GenWittVector.add_coeff {R B : Type*} [CommRing R] [CommRing B] [Algebra R B]
    {S : ℕ+ → MvPolynomial (Fin 2 × ℕ+) R} (x y : GenWittVector S B) (n : ℕ+) :
    (x + y).coeff n = aeval (Function.uncurry ![x.coeff, y.coeff]) (S n) := rfl

/-- Test (Hazewinkel (25.1.14)) on a value of the functor itself (catches a functor whose values
forget `Σ_F`): for `G_m(X, Y) = X + Y − XY`, `(1, 1, …) + (1, 1, …)` in `W_F(ℤ)` has second
coordinate `1 + 1 − 1 · 1 = 1`, not the coordinatewise `2`.
See more: Hazewinkel, Formal Groups and Applications, (25.1.10).
Catalogue: ht-def-witt-vector-functor-attached-to-a-formal-group-law. -/
theorem wittVectorFunctor_logGm_obj_ones_coeff_two :
    ((⟨fun _ ↦ 1⟩ + ⟨fun _ ↦ 1⟩ :
      (logGm.wittVectorFunctor (RingHom.id ℤ)).obj (CommAlgCat.of ℤ ℤ))).coeff 2 = 1 := by
  rw [wittVectorFunctor_logGm_add_coeff_two]
  norm_num
