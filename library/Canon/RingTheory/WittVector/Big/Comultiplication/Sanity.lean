import Canon.RingTheory.WittVector.Big.Comultiplication
import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.RingTheory.MvPolynomial.Ideal
import Mathlib.RingTheory.MvPolynomial.Tower
import Mathlib.Tactic.LinearCombination

open MvPolynomial BigWittVector SupernaturalWittVector
open scoped PowerSeries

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

private theorem bigWittPolynomial_four' :
    bigWittPolynomial ℚ 4 = X 1 ^ 4 + 2 * X 2 ^ 2 + 4 * X 4 := by
  show ∑ d ∈ Nat.divisors 4, C (d : ℚ) * X d.toPNat' ^ (4 / d) = X 1 ^ 4 + 2 * X 2 ^ 2 + 4 * X 4
  have hd : Nat.divisors 4 = {1, 2, 4} := by decide
  have h1 : Nat.toPNat' 1 = 1 := rfl
  have h2 : Nat.toPNat' 2 = 2 := rfl
  have h4 : Nat.toPNat' 4 = 4 := rfl
  rw [hd, Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
  simp only [h1, h2, h4, Nat.cast_one, C_1, one_mul, Nat.cast_ofNat, map_ofNat, Nat.reduceDiv,
    pow_one]
  ring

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

private theorem bigWittGhostInv_two {σ : Type*} (g : ℕ+ → MvPolynomial σ ℚ) :
    bigWittGhostInv g 2 = C (2⁻¹ : ℚ) * (g 2 - g 1 ^ 2) := by
  rw [bigWittGhostInv_eq]
  have h1 : Nat.toPNat' 1 = 1 := rfl
  simp only [PNat.val_ofNat, Nat.prime_two.properDivisors, Finset.sum_singleton, h1,
    bigWittGhostInv_one, Nat.cast_one, C_1, one_mul, Nat.div_one, Nat.cast_ofNat]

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

private theorem wittMul_one' : BigWittVector.wittMul 1 = X (0, 1) * X (1, 1) := by
  have h : bigWittStructureRat (X 0 * X 1 : MvPolynomial (Fin 2) ℚ) 1 =
      map (algebraMap ℤ ℚ) (X (0, 1) * X (1, 1)) := by
    rw [bigWittStructureRat_one']
    simp only [map_mul, bind₁_X_right, map_X]
  rw [BigWittVector.wittMul, h, preimageCoeffs_map (RingHom.injective_int _)]

/-- Test (counit law `Δ^{(1)}(X) = X`, from `w_1(Δ^{(1)}) = f_1 X = X`): the second coordinate of
`Δ^{(1)}(X)` is `X_2`.
Catalogue: ht-con-the-witt-vector-comultiplication-map-a. -/
theorem comulPoly_one_coeff_two : (comulPoly 1).coeff 2 = X 2 := by
  have h : bigWittGhostInv (fun m ↦ bigWittGhostInv
      (fun d ↦ bigWittPolynomial ℚ (m * d)) 1) 2 = map (algebraMap ℤ ℚ) (X 2) := by
    simp only [bigWittGhostInv_one, mul_one, bigWittGhostInv_two, bigWittPolynomial_one',
      bigWittPolynomial_two', map_X]
    linear_combination (X 2 : MvPolynomial ℕ+ ℚ) * C_half_mul_two
  show (bigWittGhostInv (fun m ↦ bigWittGhostInv
      (fun d ↦ bigWittPolynomial ℚ (m * d)) 1) 2).preimageCoeffs ℤ = X 2
  rw [h, preimageCoeffs_map (RingHom.injective_int _)]

/-- Test (the other counit law, `w_1 ∘ Δ = id` coordinatewise, from `w_2 ∘ Δ = f_2`): the first
coordinate of `Δ^{(2)}(X)` is `X_2`.
Catalogue: ht-con-the-witt-vector-comultiplication-map-a. -/
theorem comulPoly_two_coeff_one : (comulPoly 2).coeff 1 = X 2 := by
  have h : bigWittGhostInv (fun m ↦ bigWittGhostInv
      (fun d ↦ bigWittPolynomial ℚ (m * d)) 2) 1 = map (algebraMap ℤ ℚ) (X 2) := by
    simp only [bigWittGhostInv_one, one_mul, mul_one, bigWittGhostInv_two,
      bigWittPolynomial_one', bigWittPolynomial_two', map_X]
    linear_combination (X 2 : MvPolynomial ℕ+ ℚ) * C_half_mul_two
  show (bigWittGhostInv (fun m ↦ bigWittGhostInv
      (fun d ↦ bigWittPolynomial ℚ (m * d)) 2) 1).preimageCoeffs ℤ = X 2
  rw [h, preimageCoeffs_map (RingHom.injective_int _)]

/-- Test (computed from `w_2(Δ^{(1)}, Δ^{(2)}) = f_2 X`): the second coordinate of `Δ^{(2)}(X)`
is `X_4 - X_2^2 - X_1^2 X_2`, with integer coefficients.
Catalogue: ht-con-the-witt-vector-comultiplication-map-a. -/
theorem comulPoly_two_coeff_two : (comulPoly 2).coeff 2 = X 4 - X 2 ^ 2 - X 1 ^ 2 * X 2 := by
  have h22 : (2 : ℕ+) * 2 = 4 := rfl
  have h : bigWittGhostInv (fun m ↦ bigWittGhostInv
      (fun d ↦ bigWittPolynomial ℚ (m * d)) 2) 2 =
      map (algebraMap ℤ ℚ) (X 4 - X 2 ^ 2 - X 1 ^ 2 * X 2) := by
    simp only [bigWittGhostInv_two, mul_one, one_mul, h22, bigWittPolynomial_one',
      bigWittPolynomial_two', bigWittPolynomial_four', map_sub, map_mul, map_pow, map_X]
    linear_combination ((2 * C (2⁻¹ : ℚ) + 1) * (X 4 - X 2 ^ 2 - X 1 ^ 2 * X 2) -
      2 * C (2⁻¹ : ℚ) ^ 2 * X 2 ^ 2 : MvPolynomial ℕ+ ℚ) * C_half_mul_two
  show (bigWittGhostInv (fun m ↦ bigWittGhostInv
      (fun d ↦ bigWittPolynomial ℚ (m * d)) 2) 2).preimageCoeffs ℤ = _
  rw [h, preimageCoeffs_map (RingHom.injective_int _)]

/-- Characterisation in its easiest instance (both counit laws on a general ring): the second
coordinate of the first component of `Δ_A(a)`, and the first coordinate of its second component,
are `a_2`.
Catalogue: ht-con-the-witt-vector-comultiplication-map-a. -/
theorem comul_coeff_counit {A : Type*} [CommRing A] (a : BigWittVector A) :
    ((comul a).coeff 1).coeff 2 = a.coeff 2 ∧ ((comul a).coeff 2).coeff 1 = a.coeff 2 := by
  constructor
  · show aeval a.coeff ((comulPoly 1).coeff 2) = a.coeff 2
    rw [comulPoly_one_coeff_two, aeval_X]
  · show aeval a.coeff ((comulPoly 2).coeff 1) = a.coeff 2
    rw [comulPoly_two_coeff_one, aeval_X]

private theorem two_mem_divisors_ofPNat_two : (2 : ℕ+) ∈ (Supernatural.ofPNat 2).divisors :=
  fun _ ↦ le_rfl

private theorem one_mem_divisors_one : (1 : ℕ+) ∈ (⟨fun _ ↦ 0⟩ : Supernatural).divisors :=
  fun _ ↦ by simp

private theorem two_notMem_divisors_one : (2 : ℕ+) ∉ (⟨fun _ ↦ 0⟩ : Supernatural).divisors := by
  intro h
  have h2 := h ⟨2, Nat.prime_two⟩
  change ((Nat.factorization 2 2 : ℕ) : ℕ∞) ≤ 0 at h2
  rw [Nat.prime_two.factorization_self] at h2
  norm_num at h2

/-- `S(2, 1)` contains `2` (`α_2(1) = 0 < 1 = α_2(2)`), so `2` is inverted in
`ℤ_(S(2, 1))`.
Catalogue: ht-con-universal-polynomials-for-the-relative-witt-vector-comultipl. -/
theorem two_mem_primesSdiff :
    (⟨2, Nat.prime_two⟩ : Nat.Primes) ∈ (Supernatural.ofPNat 2).primesSdiff ⟨fun _ ↦ 0⟩ := by
  change (0 : ℕ∞) < ((Nat.factorization 2 2 : ℕ) : ℕ∞)
  rw [Nat.prime_two.factorization_self]
  norm_num

/-- `q ∈ ℤ_(S)` iff no prime outside `S` divides the denominator of `q` (Mathlib's
`Rat.padicValuation_le_one_iff`, through `valuation_equiv_padicValuation`). -/
private theorem mem_invertPrimes_iff (S : Set Nat.Primes) (q : ℚ) :
    q ∈ Rat.invertPrimes S ↔ ∀ p : Nat.Primes, p ∉ S → ¬ (p : ℕ) ∣ q.den := by
  have key (v : IsDedekindDomain.HeightOneSpectrum ℤ) : v.valuation ℚ q ≤ 1 ↔
      ¬ ((Rat.HeightOneSpectrum.primesEquiv v : Nat.Primes) : ℕ) ∣ q.den := by
    have : Fact ((Rat.HeightOneSpectrum.primesEquiv v : Nat.Primes) : ℕ).Prime :=
      ⟨(Rat.HeightOneSpectrum.primesEquiv v).2⟩
    rw [(Rat.HeightOneSpectrum.valuation_equiv_padicValuation v).le_one_iff_le_one,
      Rat.padicValuation_le_one_iff]
  change (∀ v : IsDedekindDomain.HeightOneSpectrum ℤ, v ∉ _ → v.valuation ℚ q ≤ 1) ↔ _
  simp only [Set.mem_preimage, key]
  exact ⟨fun h p hp ↦ by simpa using h (Rat.HeightOneSpectrum.primesEquiv.symm p) (by simpa),
    fun h v hv ↦ h _ hv⟩

private theorem inv_two_mem_of_mem {S : Set Nat.Primes}
    (h : (⟨2, Nat.prime_two⟩ : Nat.Primes) ∈ S) : (2⁻¹ : ℚ) ∈ Rat.invertPrimes S := by
  rw [mem_invertPrimes_iff]
  intro p hp hd
  have h2 : (2⁻¹ : ℚ).den = 2 := by norm_num
  rw [h2] at hd
  have hp2 : p = ⟨2, Nat.prime_two⟩ :=
    Subtype.ext ((Nat.prime_dvd_prime_iff_eq p.2 Nat.prime_two).1 hd)
  exact hp (hp2 ▸ h)

/-- `1/2 ∈ ℤ_({2}) = ℤ[1/2]`.
Catalogue: ht-con-universal-polynomials-for-the-relative-witt-vector-comultipl. -/
theorem inv_two_mem_invertPrimes :
    (2⁻¹ : ℚ) ∈ Rat.invertPrimes ({⟨2, Nat.prime_two⟩} : Set Nat.Primes) :=
  inv_two_mem_of_mem (Set.mem_singleton _)

/-- Degenerate case: `ℤ_(∅) = ℤ`, the bottom subring of `ℚ`.
Catalogue: ht-con-universal-polynomials-for-the-relative-witt-vector-comultipl. -/
theorem invertPrimes_empty : Rat.invertPrimes ∅ = ⊥ := by
  ext x
  simp [Rat.invertPrimes, Algebra.mem_bot, Subring.mem_bot]

open scoped Classical in
/-- Test (Lemma 17.6.20 at `n = 2`, `m = 1`: `w_1 Δ = f_1`, `w_2 Δ = 0` since `2 ∉ N(1)`):
`Δ_{2,1}(2)(X) = -X_1^2 / 2`, with coefficients in `ℤ_(S(2, 1)) = ℤ[1/2]`.
Catalogue: ht-con-universal-polynomials-for-the-relative-witt-vector-comultipl. -/
theorem relComulPoly_two_one :
    map (algebraMap _ ℚ) ((relComulPoly (Supernatural.ofPNat 2) ⟨fun _ ↦ 0⟩
      ⟨2, two_mem_divisors_ofPNat_two⟩).coeff ⟨1, one_mem_divisors_one⟩) =
      C (-2⁻¹) * X 1 ^ 2 := by
  have hr : (-2⁻¹ : ℚ) ∈ Rat.invertPrimes ((Supernatural.ofPNat 2).primesSdiff ⟨fun _ ↦ 0⟩) :=
    neg_mem (inv_two_mem_of_mem two_mem_primesSdiff)
  have hval : algebraMap (Rat.invertPrimes ((Supernatural.ofPNat 2).primesSdiff ⟨fun _ ↦ 0⟩)) ℚ
      ⟨-2⁻¹, hr⟩ = -2⁻¹ := rfl
  have h : bigWittGhostInv (fun μ ↦ bigWittGhostInv (fun d ↦
      if d ∈ (⟨fun _ ↦ 0⟩ : Supernatural).divisors then bigWittPolynomial ℚ (μ * d) else 0) 2) 1 =
      map (algebraMap (Rat.invertPrimes ((Supernatural.ofPNat 2).primesSdiff ⟨fun _ ↦ 0⟩)) ℚ)
        (C ⟨-2⁻¹, hr⟩ * X 1 ^ 2) := by
    simp only [bigWittGhostInv_one, bigWittGhostInv_two, if_neg two_notMem_divisors_one,
      if_pos one_mem_divisors_one, mul_one, bigWittPolynomial_one', map_mul, map_pow, map_C,
      map_X, hval, map_neg, zero_sub, mul_neg, neg_mul]
  show map (algebraMap _ ℚ) ((bigWittGhostInv (fun μ ↦ bigWittGhostInv (fun d ↦
      if d ∈ (⟨fun _ ↦ 0⟩ : Supernatural).divisors then bigWittPolynomial ℚ (μ * d) else 0) 2)
        1).preimageCoeffs _) = _
  rw [h, preimageCoeffs_map (fun x y hxy ↦ Subtype.ext hxy)]
  simp only [map_mul, map_C, map_pow, map_X, hval]

/-- On a `ℤ_(S)`-algebra (`A = ℚ`): `Δ_{2,ℚ,1}(a)` has `ν = 2` component
`-a_1^2 / 2 ∈ W_1(ℚ) = ℚ`, the Witt vector with ghost components `w_1 = a_1`, `w_2 = 0`.
Catalogue: ht-con-universal-polynomials-for-the-relative-witt-vector-comultipl. -/
theorem relComul_two_one (a : SupernaturalWittVector (Supernatural.ofPNat 2) ℚ) :
    ((relComul (Supernatural.ofPNat 2) ⟨fun _ ↦ 0⟩ a).coeff
      ⟨2, two_mem_divisors_ofPNat_two⟩).coeff ⟨1, one_mem_divisors_one⟩ =
      -2⁻¹ * a.lift.coeff 1 ^ 2 := by
  show aeval a.lift.coeff ((relComulPoly (Supernatural.ofPNat 2) ⟨fun _ ↦ 0⟩
      ⟨2, two_mem_divisors_ofPNat_two⟩).coeff ⟨1, one_mem_divisors_one⟩) = _
  rw [← aeval_map_algebraMap ℚ, relComulPoly_two_one]
  simp

private theorem mem_divisors_ofPNat_iff (d n : ℕ+) :
    d ∈ (Supernatural.ofPNat n).divisors ↔ (d : ℕ) ∣ n := by
  rw [← Nat.factorization_le_iff_dvd d.ne_zero n.ne_zero]
  constructor
  · intro h p
    by_cases hp : p.Prime
    · have := h ⟨p, hp⟩
      change ((d : ℕ).factorization p : ℕ∞) ≤ ((n : ℕ).factorization p : ℕ∞) at this
      exact_mod_cast this
    · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
  · intro h p
    show ((d : ℕ).factorization p : ℕ∞) ≤ ((n : ℕ).factorization p : ℕ∞)
    exact_mod_cast h p

private theorem eight_mem_divisors_primePowInfty_two :
    (8 : ℕ+) ∈ (Supernatural.primePowInfty ⟨2, Nat.prime_two⟩).divisors := by
  intro p
  by_cases hp : p = ⟨2, Nat.prime_two⟩
  · subst hp
    change _ ≤ if (⟨2, Nat.prime_two⟩ : Nat.Primes) = ⟨2, Nat.prime_two⟩ then ⊤ else 0
    rw [if_pos rfl]
    exact le_top
  · have hnd : ¬ (p : ℕ) ∣ 8 := fun hd ↦ by
      rw [show (8 : ℕ) = 2 ^ 3 by norm_num] at hd
      exact hp (Subtype.ext ((Nat.prime_dvd_prime_iff_eq p.prop Nat.prime_two).1
        (p.prop.dvd_of_dvd_pow hd)))
    simp [Supernatural.primePowInfty, hp, Nat.factorization_eq_zero_of_not_dvd hnd]

/-- Test (the reading of `S`): `2 ∈ S(2^∞, 4)` since `α_2(4) = 2 < ∞`, although `2 ∈ N(4)`, so
`2 ∉ N(2^∞) \ N(4)`.
Catalogue: ht-con-universal-polynomials-for-the-relative-witt-vector-comultipl. -/
theorem two_mem_primesSdiff_twoInfty_four :
    (⟨2, Nat.prime_two⟩ : Nat.Primes) ∈
      (Supernatural.primePowInfty ⟨2, Nat.prime_two⟩).primesSdiff (Supernatural.ofPNat 4) := by
  change ((Nat.factorization 4 2 : ℕ) : ℕ∞) < if (⟨2, Nat.prime_two⟩ : Nat.Primes) =
    ⟨2, Nat.prime_two⟩ then ⊤ else 0
  rw [if_pos rfl]
  exact ENat.natCast_lt_top _

open scoped Classical in
/-- Test (Lemma 17.6.20 at `n = 2^∞`, `m = 4`, `ν = 8 ∉ N(4)`, so `w_μ Δ = 0`):
`Δ_{2^∞,4}(8)(X)_1 = -(X_1^8 + 2 X_2^4 + 4 X_4^2) / 8`, read faithfully in
`ℤ_(S(2^∞, 4)) = ℤ[1/2]`. With `S` the primes in `N(2^∞) \ N(4)` (`S = ∅`) no integral polynomial
has this image, as its value at `X_1 = 1`, `X_i = 0` is `-1/8`.
Catalogue: ht-con-universal-polynomials-for-the-relative-witt-vector-comultipl. -/
theorem relComulPoly_twoInfty_four :
    map (algebraMap _ ℚ) ((relComulPoly (Supernatural.primePowInfty ⟨2, Nat.prime_two⟩)
      (Supernatural.ofPNat 4) ⟨8, eight_mem_divisors_primePowInfty_two⟩).coeff
        ⟨1, (mem_divisors_ofPNat_iff 1 4).2 (one_dvd _)⟩) =
      C (-8⁻¹) * X 1 ^ 8 + C (-4⁻¹) * X 2 ^ 4 + C (-2⁻¹) * X 4 ^ 2 := by
  set R := Rat.invertPrimes
    ((Supernatural.primePowInfty ⟨2, Nat.prime_two⟩).primesSdiff (Supernatural.ofPNat 4))
  have hh : (2⁻¹ : ℚ) ∈ R := inv_two_mem_of_mem two_mem_primesSdiff_twoInfty_four
  have r2 : (-2⁻¹ : ℚ) ∈ R := neg_mem hh
  have r4 : (-4⁻¹ : ℚ) ∈ R := by
    rw [show (-4⁻¹ : ℚ) = -(2⁻¹ ^ 2) by norm_num]
    exact neg_mem (pow_mem hh 2)
  have r8 : (-8⁻¹ : ℚ) ∈ R := by
    rw [show (-8⁻¹ : ℚ) = -(2⁻¹ ^ 3) by norm_num]
    exact neg_mem (pow_mem hh 3)
  have h1 : (1 : ℕ+) ∈ (Supernatural.ofPNat 4).divisors :=
    (mem_divisors_ofPNat_iff _ _).2 (by decide)
  have h2 : (2 : ℕ+) ∈ (Supernatural.ofPNat 4).divisors :=
    (mem_divisors_ofPNat_iff _ _).2 (by decide)
  have h4 : (4 : ℕ+) ∈ (Supernatural.ofPNat 4).divisors :=
    (mem_divisors_ofPNat_iff _ _).2 (by decide)
  have h8 : (8 : ℕ+) ∉ (Supernatural.ofPNat 4).divisors := fun h ↦
    absurd ((mem_divisors_ofPNat_iff _ _).1 h) (by decide)
  obtain ⟨g, hg⟩ : ∃ g : ℕ+ → MvPolynomial ℕ+ ℚ, g = fun d ↦
      if d ∈ (Supernatural.ofPNat 4).divisors then bigWittPolynomial ℚ (1 * d) else 0 := ⟨_, rfl⟩
  have g1 : g 1 = X 1 := by
    rw [hg]
    simp only [if_pos h1, one_mul, bigWittPolynomial_one']
  have g2 : g 2 = X 1 ^ 2 + 2 * X 2 := by
    rw [hg]
    simp only [if_pos h2, one_mul, bigWittPolynomial_two']
  have g4 : g 4 = X 1 ^ 4 + 2 * X 2 ^ 2 + 4 * X 4 := by
    rw [hg]
    simp only [if_pos h4, one_mul, bigWittPolynomial_four']
  have g8 : g 8 = 0 := by
    rw [hg]
    simp only [if_neg h8]
  have t1 : Nat.toPNat' 1 = 1 := rfl
  have t2 : Nat.toPNat' 2 = 2 := rfl
  have t4 : Nat.toPNat' 4 = 4 := rfl
  have e1 : bigWittGhostInv g 1 = X 1 := by
    rw [bigWittGhostInv_one, g1]
  have e2 : bigWittGhostInv g 2 = X 2 := by
    rw [bigWittGhostInv_two, g2, g1]
    linear_combination (X 2 : MvPolynomial ℕ+ ℚ) * C_half_mul_two
  have e4 : bigWittGhostInv g 4 = X 4 := by
    have d4 : Nat.properDivisors 4 = {1, 2} := by decide
    rw [bigWittGhostInv_eq]
    simp only [PNat.val_ofNat, d4, Finset.sum_insert (show 1 ∉ ({2} : Finset ℕ) by decide),
      Finset.sum_singleton, t1, t2, e1, e2, g4, Nat.cast_one, C_1, one_mul, Nat.cast_ofNat,
      map_ofNat]
    have hc : (C (4⁻¹ : ℚ) : MvPolynomial ℕ+ ℚ) * 4 = 1 := by
      rw [← map_ofNat (C (σ := ℕ+)) 4, ← C_mul]
      norm_num
    linear_combination (X 4 : MvPolynomial ℕ+ ℚ) * hc
  have hv (q : ℚ) (hq : q ∈ R) : algebraMap R ℚ ⟨q, hq⟩ = q := rfl
  have e8 : bigWittGhostInv g 8 = map (algebraMap R ℚ)
      (C ⟨-8⁻¹, r8⟩ * X 1 ^ 8 + C ⟨-4⁻¹, r4⟩ * X 2 ^ 4 + C ⟨-2⁻¹, r2⟩ * X 4 ^ 2) := by
    have d8 : Nat.properDivisors 8 = {1, 2, 4} := by decide
    rw [bigWittGhostInv_eq]
    simp only [PNat.val_ofNat, d8, Finset.sum_insert (show 1 ∉ ({2, 4} : Finset ℕ) by decide),
      Finset.sum_insert (show 2 ∉ ({4} : Finset ℕ) by decide), Finset.sum_singleton, t1, t2, t4,
      e1, e2, e4, g8, Nat.cast_one, C_1, one_mul, Nat.cast_ofNat, map_ofNat, map_add, map_mul,
      map_pow, map_C, map_X, hv, map_neg]
    have c4 : (C (4⁻¹ : ℚ) : MvPolynomial ℕ+ ℚ) = C (8⁻¹ : ℚ) * 2 := by
      rw [← map_ofNat (C (σ := ℕ+)) 2, ← C_mul]
      norm_num
    have c2 : (C (2⁻¹ : ℚ) : MvPolynomial ℕ+ ℚ) = C (8⁻¹ : ℚ) * 4 := by
      rw [← map_ofNat (C (σ := ℕ+)) 4, ← C_mul]
      norm_num
    rw [c4, c2]
    ring
  show map (algebraMap R ℚ) ((bigWittGhostInv (fun μ ↦ bigWittGhostInv (fun d ↦
      if d ∈ (Supernatural.ofPNat 4).divisors then bigWittPolynomial ℚ (μ * d) else 0) 8)
        1).preimageCoeffs R) = _
  rw [bigWittGhostInv_one, ← hg, e8, preimageCoeffs_map (fun x y hxy ↦ Subtype.ext hxy)]
  simp only [map_add, map_mul, map_C, map_pow, map_X, hv]

/-- The Witt vector `(c, 0, 0, …)`. -/
def teichVec {B : Type*} [Zero B] (c : B) : BigWittVector B := ⟨fun i ↦ if i = 1 then c else 0⟩

private theorem teichVec_mem {B : Type*} [CommRing B] {c : B} (hc : IsNilpotent c) :
    teichVec c ∈ nilpotentFinite B := by
  refine ⟨fun i ↦ ?_, (Set.finite_singleton (1 : ℕ+)).subset fun i hi ↦ ?_⟩
  · by_cases h : i = 1
    · simp [teichVec, h, hc]
    · simp [teichVec, h]
  · rw [Set.mem_singleton_iff]
    by_contra h
    exact hi (by simp [teichVec, h])

/-- Non-instance: the unit `1 = (1, 0, 0, …)` of `W(B)` is not in `Ŵ(B)` (`1` is not nilpotent).
Catalogue: ht-def-the-subfunctor-of-nilpotent-almost-everywhere-zero-witt-vect. -/
theorem one_notMem_nilpotentFinite (B : Type*) [CommRing B] [Nontrivial B] :
    (1 : BigWittVector B) ∉ nilpotentFinite B := by
  intro h
  have h1 : IsNilpotent (if (1 : ℕ+) = 1 then (1 : B) else 0) := h.1 1
  rw [if_pos rfl] at h1
  exact not_isNilpotent_one h1

/-- Non-instance: `(2, 2, 2, …) ∉ Ŵ(ℤ/4)`: every coordinate is nilpotent, but none is zero.
Catalogue: ht-def-the-subfunctor-of-nilpotent-almost-everywhere-zero-witt-vect. -/
theorem const_two_notMem_nilpotentFinite :
    (⟨fun _ ↦ 2⟩ : BigWittVector (ZMod 4)) ∉ nilpotentFinite (ZMod 4) := by
  intro h
  have hfin : (Function.support fun _ : ℕ+ ↦ (2 : ZMod 4)).Finite := h.2
  rw [Function.support_const (by decide)] at hfin
  exact Set.infinite_of_injective_forall_mem (f := Nat.succPNat)
    (fun a b hab ↦ Nat.succ_injective (congrArg PNat.val hab)) (fun _ ↦ Set.mem_univ _) hfin

/-- Instance: `(2, 0, 0, …) ∈ Ŵ(ℤ/4)`.
Catalogue: ht-def-the-subfunctor-of-nilpotent-almost-everywhere-zero-witt-vect. -/
theorem teichVec_two_mem_nilpotentFinite : teichVec (2 : ZMod 4) ∈ nilpotentFinite (ZMod 4) :=
  teichVec_mem ⟨2, by decide⟩

/-- Instance: `1 - 2t ∈ Â(ℤ/4)`.
Catalogue: ht-def-the-subfunctor-of-nilpotent-almost-everywhere-zero-witt-vect. -/
theorem lambdaLinear_two_mem_lambdaNilpotentPoly :
    PowerSeries.lambdaLinear (ZMod 4) 2 ∈ PowerSeries.lambdaNilpotentPoly (ZMod 4) := by
  refine ⟨fun n hn ↦ ?_, (Finset.range 2).finite_toSet.subset fun n hn ↦ ?_⟩
  · rw [PowerSeries.lambdaLinear, PowerSeries.coeff_lambdaMk, if_neg hn]
    split_ifs
    · exact ⟨2, by decide⟩
    · exact IsNilpotent.zero
  · rw [Function.mem_support, PowerSeries.lambdaLinear, PowerSeries.coeff_lambdaMk] at hn
    rw [Finset.coe_range, Set.mem_Iio]
    by_contra h
    exact hn (by rw [if_neg (by omega), if_neg (by omega)])

/-- Non-instance: `1 - t ∉ Â(B)` for `B ≠ 0` (`-1` is not nilpotent).
Catalogue: ht-def-the-subfunctor-of-nilpotent-almost-everywhere-zero-witt-vect. -/
theorem lambdaLinear_one_notMem_lambdaNilpotentPoly (B : Type*) [CommRing B] [Nontrivial B] :
    PowerSeries.lambdaLinear B 1 ∉ PowerSeries.lambdaNilpotentPoly B := by
  intro h
  have h1 := h.1 1 one_ne_zero
  rw [PowerSeries.lambdaLinear, PowerSeries.coeff_lambdaMk, if_neg one_ne_zero, if_pos rfl] at h1
  exact not_isNilpotent_one (isNilpotent_neg_iff.1 h1)

/-- Non-instance: `1 + 2t + 2t^2 + ⋯ ∉ Â(ℤ/4)`: nilpotent coefficients, but not a polynomial.
Catalogue: ht-def-the-subfunctor-of-nilpotent-almost-everywhere-zero-witt-vect. -/
theorem lambdaMk_two_notMem_lambdaNilpotentPoly :
    PowerSeries.lambdaMk (fun _ ↦ (2 : ZMod 4)) ∉ PowerSeries.lambdaNilpotentPoly (ZMod 4) := by
  intro h
  refine Set.infinite_univ (h.2.subset fun n _ ↦ ?_)
  rw [Function.mem_support, PowerSeries.coeff_lambdaMk]
  split_ifs <;> decide

set_option quotPrecheck false in
local notation "Jq" => (Ideal.span (X '' {i : Fin 2 × ℕ+ | i.2 ≠ 1}) :
  Ideal (MvPolynomial (Fin 2 × ℕ+) ℚ))

private theorem mk_X_eq_zero {i : Fin 2 × ℕ+} (hi : i.2 ≠ 1) :
    Ideal.Quotient.mk Jq (X i) = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span ⟨i, hi, rfl⟩)

private theorem mk_rename_bigWittPolynomial (i : Fin 2) (n : ℕ+) :
    Ideal.Quotient.mk Jq (rename (Prod.mk i) (bigWittPolynomial ℚ n)) =
      Ideal.Quotient.mk Jq (X (i, 1)) ^ (n : ℕ) := by
  unfold bigWittPolynomial
  rw [map_sum, map_sum, Finset.sum_eq_single 1]
  · have h1 : Nat.toPNat' 1 = 1 := rfl
    simp [h1]
  · intro d hd hd1
    have hpos : 0 < d := Nat.pos_of_mem_divisors hd
    have hne : d.toPNat' ≠ 1 := fun h ↦ hd1 (by
      have := congrArg PNat.val h
      rwa [PNat.toPNat'_coe hpos] at this)
    have hq : (n : ℕ) / d ≠ 0 := (Nat.div_pos (Nat.divisor_le hd) hpos).ne'
    rw [map_mul, map_pow, rename_X, map_mul, map_pow, mk_X_eq_zero (i := (i, d.toPNat')) hne,
      zero_pow hq, mul_zero]
  · intro h
    exact absurd (Nat.one_mem_divisors.2 n.ne_zero) h

private theorem mk_wittMulRat (m : ℕ+) :
    Ideal.Quotient.mk Jq (bigWittStructureRat (X 0 * X 1 : MvPolynomial (Fin 2) ℚ) m) =
      if m = 1 then Ideal.Quotient.mk Jq (X (0, 1) * X (1, 1)) else 0 := by
  induction m using PNat.strongInductionOn
  rename_i m ih
  by_cases hm : m = 1
  · subst hm
    rw [if_pos rfl, bigWittStructureRat_one']
    simp only [map_mul, bind₁_X_right]
  · have hm1 : 1 < (m : ℕ) := by
      have := m.pos
      have h' : (m : ℕ) ≠ 1 := fun h ↦ hm (PNat.coe_eq_one_iff.1 h)
      omega
    have ht : Nat.toPNat' 1 = 1 := rfl
    rw [if_neg hm, bigWittStructureRat_eq]
    simp only [map_mul, map_sub, map_sum, map_pow, bind₁_X_right, mk_rename_bigWittPolynomial]
    rw [Finset.sum_eq_single 1]
    · rw [ht, ih 1 ((PNat.coe_lt_coe 1 m).1 hm1), if_pos rfl]
      simp [mul_pow]
    · intro d hd hd1
      have hpos : 0 < d := Nat.pos_of_mem_properDivisors hd
      have hlt : d.toPNat' < m := by
        rw [← PNat.coe_lt_coe, PNat.toPNat'_coe hpos]
        exact (Nat.mem_properDivisors.1 hd).2
      have hne : d.toPNat' ≠ 1 := fun h ↦ hd1 (by
        have := congrArg PNat.val h
        rwa [PNat.toPNat'_coe hpos] at this)
      have hq : (m : ℕ) / d ≠ 0 :=
        (Nat.div_pos (Nat.le_of_dvd m.pos (Nat.mem_properDivisors.1 hd).1) hpos).ne'
      rw [ih _ hlt, if_neg hne, zero_pow hq, mul_zero]
    · intro h
      exact absurd (Nat.one_mem_properDivisors_iff_one_lt.2 hm1) h

private theorem wittMul_mem (n : ℕ+) (hn : n ≠ 1) :
    BigWittVector.wittMul n ∈ Ideal.span
      (X '' {i : Fin 2 × ℕ+ | i.2 ≠ 1} : Set (MvPolynomial (Fin 2 × ℕ+) ℤ)) := by
  have hq : bigWittStructureRat (X 0 * X 1 : MvPolynomial (Fin 2) ℚ) n ∈ Jq := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, mk_wittMulRat, if_neg hn]
  rw [mem_ideal_span_X_image] at hq ⊢
  intro m hm
  apply hq m
  rw [mem_support_iff] at hm ⊢
  intro h0
  apply hm
  rw [BigWittVector.wittMul, coeff_preimageCoeffs, if_pos h0]

private theorem teichVec_mul_coeff {B : Type*} [CommRing B] (α β : B) (n : ℕ+) :
    (teichVec α * teichVec β).coeff n = if n = 1 then α * β else 0 := by
  show aeval (Function.uncurry ![(teichVec α).coeff, (teichVec β).coeff])
    (BigWittVector.wittMul n) = _
  split_ifs with hn
  · subst hn
    rw [wittMul_one']
    simp [teichVec]
  · have hle : Ideal.span (X '' {i : Fin 2 × ℕ+ | i.2 ≠ 1} :
        Set (MvPolynomial (Fin 2 × ℕ+) ℤ)) ≤
        RingHom.ker (aeval (Function.uncurry ![(teichVec α).coeff, (teichVec β).coeff])) := by
      rw [Ideal.span_le]
      rintro _ ⟨⟨j, k⟩, hk, rfl⟩
      have hk' : k ≠ 1 := hk
      rw [SetLike.mem_coe, RingHom.mem_ker, aeval_X]
      fin_cases j <;> simp [teichVec, hk']
    exact RingHom.mem_ker.1 (hle (wittMul_mem n hn))

private theorem coeff_exponential_teichVec {B : Type*} [CommRing B] (c : B) (n : ℕ) :
    PowerSeries.coeff n ((exponential (teichVec c) : B⟦X⟧ˣ) : B⟦X⟧) =
      if n = 0 then 1 else if n = 1 then -c else 0 := by
  have hfac (i : ℕ) : (1 - PowerSeries.C ((teichVec c).coeff i.succPNat) *
      PowerSeries.X ^ (i + 1) : B⟦X⟧) =
      if i = 0 then 1 - PowerSeries.C c * PowerSeries.X else 1 := by
    rcases i with _ | i
    · have h0 : Nat.succPNat 0 = 1 := rfl
      simp [teichVec, h0]
    · have hi : (i + 1).succPNat ≠ 1 := fun h ↦ by
        have := congrArg PNat.val h
        simp at this
      simp [teichVec, hi]
  simp only [exponential, PowerSeries.coeff_lambdaMk, hfac, Finset.prod_ite_eq',
    Finset.mem_range]
  rcases n with _ | _ | n <;> simp

/-- `(τ(α), τ(β)) = E(τ(αβ); 1) = 1 - αβ` (Teichmüller vectors multiply,
`E(τ(c)) = 1 - ct`); the value at `t = 1`, not the constant term, with the sign of
`E(b) = ∏ (1 - b_i t^i)`.
Catalogue: ht-con-the-pairing-between-witt-vectors-and-the-subfunctor. -/
theorem pairing_teichVec {B : Type*} [CommRing B] (α β : B) :
    pairing (teichVec α) (teichVec β) = 1 - α * β := by
  have hmul : teichVec α * teichVec β = teichVec (α * β) := by
    show (⟨fun n ↦ (teichVec α * teichVec β).coeff n⟩ : BigWittVector B) =
      ⟨fun n ↦ if n = 1 then α * β else 0⟩
    congr 1
    funext n
    exact teichVec_mul_coeff α β n
  have hs : Function.support (fun n ↦ PowerSeries.coeff n
      ((exponential (teichVec (α * β)) : B⟦X⟧ˣ) : B⟦X⟧)) ⊆ ↑(Finset.range 2) := by
    intro n hn
    rw [Function.mem_support, coeff_exponential_teichVec] at hn
    rw [Finset.coe_range, Set.mem_Iio]
    by_contra h
    exact hn (by rw [if_neg (by omega), if_neg (by omega)])
  show ∑ᶠ n, PowerSeries.coeff n ((exponential (teichVec α * teichVec β) : B⟦X⟧ˣ) : B⟦X⟧) = _
  rw [hmul, finsum_eq_sum_of_support_subset _ hs]
  simp [Finset.sum_range_succ, coeff_exponential_teichVec]
  ring

/-- Test for `φ_a` (`B' = B`): `φ_{τ(α)}(τ(β)) = 1 - αβ` for nilpotent `β`.
Catalogue: ht-con-the-pairing-between-witt-vectors-and-the-subfunctor. -/
theorem pairingLeft_teichVec {B : Type*} [CommRing B] (α β : B) (hβ : IsNilpotent β) :
    pairingLeft (teichVec α) B ⟨teichVec β, teichVec_mem hβ⟩ = 1 - α * β :=
  pairing_teichVec α β

/-- Test for `χ` (`B' = B`): `χ_{τ(β)}(τ(α)) = (τ(α), τ(β)) = 1 - αβ` for nilpotent `β`.
Catalogue: ht-con-the-dual-pairing-map-chi-on-w. -/
theorem pairingRight_teichVec {B : Type*} [CommRing B] (α β : B) (hβ : IsNilpotent β) :
    pairingRight ⟨teichVec β, teichVec_mem hβ⟩ B (teichVec α) = 1 - α * β :=
  pairing_teichVec α β

/-- Test for `φ_a` over a general `B`-algebra `B'`: `φ_{τ(α)}(τ(β)) = 1 - φ(α) β` for `β ∈ B'`
nilpotent, `φ = algebraMap B B'` (the vector `a` is read in `W(B')`).
Catalogue: ht-con-the-pairing-between-witt-vectors-and-the-subfunctor. -/
theorem pairingLeft_teichVec_algebraMap {B B' : Type*} [CommRing B] [CommRing B'] [Algebra B B']
    (α : B) (β : B') (hβ : IsNilpotent β) :
    pairingLeft (teichVec α) B' ⟨teichVec β, teichVec_mem hβ⟩ = 1 - algebraMap B B' α * β := by
  have h : (⟨fun n ↦ algebraMap B B' ((teichVec α).coeff n)⟩ : BigWittVector B') =
      teichVec (algebraMap B B' α) := by
    show (⟨fun n ↦ algebraMap B B' (if n = 1 then α else 0)⟩ : BigWittVector B') =
      ⟨fun n ↦ if n = 1 then algebraMap B B' α else 0⟩
    congr 1
    funext n
    split_ifs <;> simp
  show pairing ⟨fun n ↦ algebraMap B B' ((teichVec α).coeff n)⟩ (teichVec β) = _
  rw [h, pairing_teichVec]

/-- Test for `χ` over a general `B`-algebra `B'`: `χ_{τ(β)}(τ(α)) = 1 - α φ(β)` for `β ∈ B`
nilpotent and `α ∈ B'`, `φ = algebraMap B B'` (the vector `b` is read in `W(B')`).
Catalogue: ht-con-the-dual-pairing-map-chi-on-w. -/
theorem pairingRight_teichVec_algebraMap {B B' : Type*} [CommRing B] [CommRing B'] [Algebra B B']
    (α : B') (β : B) (hβ : IsNilpotent β) :
    pairingRight ⟨teichVec β, teichVec_mem hβ⟩ B' (teichVec α) = 1 - α * algebraMap B B' β := by
  have h : (⟨fun n ↦ algebraMap B B' ((teichVec β).coeff n)⟩ : BigWittVector B') =
      teichVec (algebraMap B B' β) := by
    show (⟨fun n ↦ algebraMap B B' (if n = 1 then β else 0)⟩ : BigWittVector B') =
      ⟨fun n ↦ if n = 1 then algebraMap B B' β else 0⟩
    congr 1
    funext n
    split_ifs <;> simp
  show pairing (teichVec α) ⟨fun n ↦ algebraMap B B' ((teichVec β).coeff n)⟩ = _
  rw [h, pairing_teichVec]
