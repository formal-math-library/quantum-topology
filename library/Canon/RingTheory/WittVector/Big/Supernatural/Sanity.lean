import Canon.RingTheory.WittVector.Big.Supernatural
import Canon.RingTheory.WittVector.Big.HopfAlgebra.Sanity
import Mathlib.RingTheory.WittVector.Teichmuller
import Mathlib.Tactic.LinearCombination

open MvPolynomial BigWittVector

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

private theorem wittAdd_one' : BigWittVector.wittAdd 1 = X (0, 1) + X (1, 1) := by
  have h : bigWittStructureRat (X 0 + X 1 : MvPolynomial (Fin 2) ℚ) 1 =
      map (algebraMap ℤ ℚ) (X (0, 1) + X (1, 1)) := by
    rw [bigWittStructureRat_one']
    simp only [map_add, bind₁_X_right, map_X]
  rw [BigWittVector.wittAdd, h, preimageCoeffs_map (RingHom.injective_int _)]

private theorem wittMul_one' : BigWittVector.wittMul 1 = X (0, 1) * X (1, 1) := by
  have h : bigWittStructureRat (X 0 * X 1 : MvPolynomial (Fin 2) ℚ) 1 =
      map (algebraMap ℤ ℚ) (X (0, 1) * X (1, 1)) := by
    rw [bigWittStructureRat_one']
    simp only [map_mul, bind₁_X_right, map_X]
  rw [BigWittVector.wittMul, h, preimageCoeffs_map (RingHom.injective_int _)]

private theorem wittAdd_two' :
    BigWittVector.wittAdd 2 = X (0, 2) + X (1, 2) - X (0, 1) * X (1, 1) := by
  have h : bigWittStructureRat (X 0 + X 1 : MvPolynomial (Fin 2) ℚ) 2 =
      map (algebraMap ℤ ℚ) (X (0, 2) + X (1, 2) - X (0, 1) * X (1, 1)) := by
    rw [bigWittStructureRat_two']
    simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, bind₁_X_right, rename_X, map_X]
    linear_combination (X (0, 2) + X (1, 2) - X (0, 1) * X (1, 1) : MvPolynomial (Fin 2 × ℕ+) ℚ) *
      C_half_mul_two
  rw [BigWittVector.wittAdd, h, preimageCoeffs_map (RingHom.injective_int _)]

private theorem wittMul_two' : BigWittVector.wittMul 2 =
    X (0, 1) ^ 2 * X (1, 2) + X (0, 2) * X (1, 1) ^ 2 + 2 * X (0, 2) * X (1, 2) := by
  have h : bigWittStructureRat (X 0 * X 1 : MvPolynomial (Fin 2) ℚ) 2 =
      map (algebraMap ℤ ℚ)
        (X (0, 1) ^ 2 * X (1, 2) + X (0, 2) * X (1, 1) ^ 2 + 2 * X (0, 2) * X (1, 2)) := by
    rw [bigWittStructureRat_two']
    simp only [map_add, map_mul, map_pow, map_ofNat, bind₁_X_right, rename_X, map_X]
    linear_combination (X (0, 1) ^ 2 * X (1, 2) + X (0, 2) * X (1, 1) ^ 2 +
      2 * X (0, 2) * X (1, 2) : MvPolynomial (Fin 2 × ℕ+) ℚ) * C_half_mul_two
  rw [BigWittVector.wittMul, h, preimageCoeffs_map (RingHom.injective_int _)]

private theorem lift_coeff_of_mem {S : Set ℕ+} {A : Type*} [Zero A] (x : QuotientOn S A)
    {d : ℕ+} (h : d ∈ S) : x.lift.coeff d = x.coeff ⟨d, h⟩ := by
  unfold QuotientOn.lift
  exact dif_pos h

private theorem add_coeff_mk {S : Set ℕ+} {A : Type*} [CommRing A] (x y : QuotientOn S A)
    {d : ℕ+} (h : d ∈ S) : (x + y).coeff ⟨d, h⟩ =
      aeval (Function.uncurry ![x.lift.coeff, y.lift.coeff]) (BigWittVector.wittAdd d) := rfl

private theorem mul_coeff_mk {S : Set ℕ+} {A : Type*} [CommRing A] (x y : QuotientOn S A)
    {d : ℕ+} (h : d ∈ S) : (x * y).coeff ⟨d, h⟩ =
      aeval (Function.uncurry ![x.lift.coeff, y.lift.coeff]) (BigWittVector.wittMul d) := rfl

private theorem teichmuller_coeff_mk {n : Supernatural} {A : Type*} [Zero A] (a : A) {d : ℕ+}
    (h : d ∈ n.divisors) :
    (SupernaturalWittVector.teichmuller n a).coeff ⟨d, h⟩ = if d = 1 then a else 0 := rfl

private theorem one_mem_divisors (n : Supernatural) : (1 : ℕ+) ∈ n.divisors := fun p ↦ by simp

/-- `N(p^∞) = {1, p, p^2, …}`.
See more: Hazewinkel, Formal Groups and Applications, Definitions (17.4.1).
Catalogue: ht-def-supernatural-number. -/
theorem Supernatural.divisors_primePowInfty (p : Nat.Primes) :
    (Supernatural.primePowInfty p).divisors = {m : ℕ+ | ∃ k, (m : ℕ) = (p : ℕ) ^ k} := by
  ext m
  simp only [Supernatural.divisors, Supernatural.primePowInfty, Set.mem_ofPred_eq]
  constructor
  · intro h
    refine ⟨(m : ℕ).factorization p, Nat.eq_pow_of_factorization_eq_single m.ne_zero ?_⟩
    ext q
    by_cases hq : q.Prime
    · by_cases hqp : q = p
      · subst hqp
        simp
      · have h' := h ⟨q, hq⟩
        split_ifs at h' with hc
        · exact absurd (congrArg Subtype.val hc) hqp
        rw [Finsupp.single_apply, if_neg (Ne.symm hqp)]
        exact_mod_cast nonpos_iff_eq_zero.mp h'
    · have hpq : (p : ℕ) ≠ q := fun e ↦ hq (e ▸ p.2)
      simp [hq, hpq]
  · rintro ⟨k, hk⟩ q
    rw [hk, p.2.factorization_pow]
    split_ifs with hqp
    · exact le_top
    · have hpq : (p : ℕ) ≠ q := fun e ↦ hqp (Subtype.ext e.symm)
      simp [hpq]

private theorem mem_divisors_primePowInfty {p : Nat.Primes} {m : ℕ+} :
    m ∈ (Supernatural.primePowInfty p).divisors ↔ ∃ k, (m : ℕ) = (p : ℕ) ^ k := by
  rw [Supernatural.divisors_primePowInfty]
  rfl

/-- Degenerate case: the supernatural number `1` (all exponents `0`) has `N(1) = {1}`.
See more: Hazewinkel, Formal Groups and Applications, Definitions (17.4.1).
Catalogue: ht-def-supernatural-number. -/
theorem Supernatural.divisors_one : (⟨fun _ ↦ 0⟩ : Supernatural).divisors = {1} := by
  ext m
  simp only [Supernatural.divisors, Set.mem_ofPred_eq, Set.mem_singleton_iff, nonpos_iff_eq_zero,
    Nat.cast_eq_zero]
  constructor
  · intro h
    have h0 : (m : ℕ).factorization = 0 := by
      ext q
      by_cases hq : q.Prime
      · exact h ⟨q, hq⟩
      · simp [hq]
    rcases (Nat.factorization_eq_zero_iff' _).1 h0 with h0 | h1
    · exact absurd h0 m.ne_zero
    · exact PNat.coe_eq_one_iff.1 h1
  · rintro rfl p
    simp

/-- Agreement: for `m ∈ ℕ` regarded as a supernatural number, `N(m)` is the set of divisors of `m`.
See more: Hazewinkel, Formal Groups and Applications, Definitions (17.4.1).
Catalogue: ht-def-supernatural-number. -/
theorem Supernatural.divisors_ofPNat (m : ℕ+) :
    (Supernatural.ofPNat m).divisors = {d : ℕ+ | (d : ℕ) ∣ m} := by
  ext d
  simp only [Supernatural.divisors, Supernatural.ofPNat, Set.mem_ofPred_eq, Nat.cast_le]
  rw [← Nat.factorization_le_iff_dvd d.ne_zero m.ne_zero, Finsupp.le_def]
  constructor
  · intro h q
    by_cases hq : q.Prime
    · exact h ⟨q, hq⟩
    · simp [hq]
  · intro h p
    exact h p

/-- Characterisation: divisibility is comparison of exponents, `2 ∣ 2^∞` but not `2^∞ ∣ 2`.
See more: Hazewinkel, Formal Groups and Applications, Definitions (17.4.1).
Catalogue: ht-def-supernatural-number. -/
theorem Supernatural.ofPNat_two_dvd_primePowInfty :
    Supernatural.ofPNat 2 ∣ Supernatural.primePowInfty ⟨2, Nat.prime_two⟩ ∧
      ¬ Supernatural.primePowInfty ⟨2, Nat.prime_two⟩ ∣ Supernatural.ofPNat 2 := by
  refine ⟨?_, ?_⟩
  · intro q
    simp only [Supernatural.ofPNat, Supernatural.primePowInfty]
    split_ifs with hq
    · exact le_top
    · have h2 : (2 : ℕ) ≠ q := fun e ↦ hq (Subtype.ext e.symm)
      simp [Nat.prime_two.factorization, h2]
  · intro h
    have h' := h ⟨2, Nat.prime_two⟩
    simp only [Supernatural.ofPNat, Supernatural.primePowInfty, PNat.val_ofNat,
      Nat.prime_two.factorization_self, Nat.cast_one] at h'
    split_ifs at h' with hc
    · exact absurd h' (by simp)
    · exact hc rfl

/-- Non-instance: `1 = (1, 0, 0, …)` never lies in `a^n(A)` (`1 ∈ N(n)`), `A` nontrivial.
See more: Hazewinkel, Formal Groups and Applications, (17.4.2).
Catalogue: ht-def-the-ideal-a-n-a-of-w-a. -/
theorem BigWittVector.one_notMem_supernaturalIdeal (n : Supernatural) (A : Type*) [CommRing A]
    [Nontrivial A] : (1 : BigWittVector A) ∉ supernaturalIdeal n A := by
  intro h
  have h1 := h 1 (one_mem_divisors n)
  change (if (1 : ℕ+) = 1 then (1 : A) else 0) = 0 at h1
  simp at h1

/-- Characterisation: the Witt vector with `a_3 = 1` and all other coordinates `0` lies in
`a^{2^∞}(ℤ)` (as `3 ∉ N(2^∞)`) but not in `a^6(ℤ)` (as `3 ∈ N(6)`).
See more: Hazewinkel, Formal Groups and Applications, (17.4.2).
Catalogue: ht-def-the-ideal-a-n-a-of-w-a. -/
theorem BigWittVector.single_three_mem_supernaturalIdeal :
    (⟨fun d ↦ if d = 3 then 1 else 0⟩ : BigWittVector ℤ) ∈
        supernaturalIdeal (Supernatural.primePowInfty ⟨2, Nat.prime_two⟩) ℤ ∧
      (⟨fun d ↦ if d = 3 then 1 else 0⟩ : BigWittVector ℤ) ∉
        supernaturalIdeal (Supernatural.ofPNat 6) ℤ := by
  simp only [BigWittVector.supernaturalIdeal, BigWittVector.vanishingIdeal, Set.mem_ofPred_eq]
  refine ⟨fun d hd ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨k, hk⟩ := mem_divisors_primePowInfty.1 hd
    split_ifs with h3
    · subst h3
      change (3 : ℕ) = 2 ^ k at hk
      rcases k with _ | k
      · simp at hk
      · rw [pow_succ] at hk
        omega
    · rfl
  · have h3 := h 3 (by rw [Supernatural.divisors_ofPNat]; exact (by decide : (3 : ℕ) ∣ 6))
    simp at h3

/-- Characterisation: the coordinate `e_{n,1} : W_n(A) → W_1(A) = A` is additive and
multiplicative, `(x + y)_1 = x_1 + y_1`, `(x y)_1 = x_1 y_1`, for every supernatural `n`.
See more: Hazewinkel, Formal Groups and Applications, Definitions (17.4.4).
Catalogue: ht-def-generalized-supernatural-witt-vectors. -/
theorem SupernaturalWittVector.coeff_one_add_mul (n : Supernatural) {A : Type*} [CommRing A]
    (x y : SupernaturalWittVector n A) :
    (x + y).coeff ⟨1, one_mem_divisors n⟩ =
        x.coeff ⟨1, one_mem_divisors n⟩ + y.coeff ⟨1, one_mem_divisors n⟩ ∧
      (x * y).coeff ⟨1, one_mem_divisors n⟩ =
        x.coeff ⟨1, one_mem_divisors n⟩ * y.coeff ⟨1, one_mem_divisors n⟩ := by
  refine ⟨?_, ?_⟩
  · rw [add_coeff_mk, wittAdd_one']
    simp [lift_coeff_of_mem _ (one_mem_divisors n)]
  · rw [mul_coeff_mk, wittMul_one']
    simp [lift_coeff_of_mem _ (one_mem_divisors n)]

private theorem two_mem_primePowInfty_two :
    (2 : ℕ+) ∈ (Supernatural.primePowInfty ⟨2, Nat.prime_two⟩).divisors :=
  mem_divisors_primePowInfty.2 ⟨1, rfl⟩

/-- Test (W_{2^∞}(ℤ) is not the product ring `ℤ^{N(2^∞)}`): `1 + 1 = (2, −1, …)`, its
coordinate at `2` is `L_2(1, 0; 1, 0) = −1`.
See more: Hazewinkel, Formal Groups and Applications, Definitions (17.4.4).
Catalogue: ht-def-generalized-supernatural-witt-vectors. -/
theorem SupernaturalWittVector.one_add_one_coeff_two :
    (1 + 1 : SupernaturalWittVector (Supernatural.primePowInfty ⟨2, Nat.prime_two⟩) ℤ).coeff
      ⟨2, two_mem_primePowInfty_two⟩ = -1 := by
  rw [add_coeff_mk, wittAdd_two']
  have h1 : (1 : SupernaturalWittVector (Supernatural.primePowInfty ⟨2, Nat.prime_two⟩)
      ℤ).lift.coeff 1 = 1 := by
    rw [lift_coeff_of_mem _ (one_mem_divisors _)]
    rfl
  have h2 : (1 : SupernaturalWittVector (Supernatural.primePowInfty ⟨2, Nat.prime_two⟩)
      ℤ).lift.coeff 2 = 0 := by
    rw [lift_coeff_of_mem _ two_mem_primePowInfty_two]
    rfl
  simp [h1, h2]

/-- Test (the product of `W_{2^∞}(ℤ)` is not coordinatewise): `(1 + 1)^2 = (4, −6, …)`, its
coordinate at `2` is `Π_2(2, −1; 2, −1) = 4·(−1) + (−1)·4 + 2·(−1)(−1) = −6`.
See more: Hazewinkel, Formal Groups and Applications, Definitions (17.4.4).
Catalogue: ht-def-generalized-supernatural-witt-vectors. -/
theorem SupernaturalWittVector.two_mul_two_coeff_two :
    ((1 + 1) * (1 + 1) :
      SupernaturalWittVector (Supernatural.primePowInfty ⟨2, Nat.prime_two⟩) ℤ).coeff
        ⟨2, two_mem_primePowInfty_two⟩ = -6 := by
  rw [mul_coeff_mk, wittMul_two']
  have h1 : (1 + 1 : SupernaturalWittVector (Supernatural.primePowInfty ⟨2, Nat.prime_two⟩)
      ℤ).lift.coeff 1 = 2 := by
    rw [lift_coeff_of_mem _ (one_mem_divisors _), (coeff_one_add_mul _ 1 1).1]
    decide
  have h2 : (1 + 1 : SupernaturalWittVector (Supernatural.primePowInfty ⟨2, Nat.prime_two⟩)
      ℤ).lift.coeff 2 = -1 := by
    rw [lift_coeff_of_mem _ two_mem_primePowInfty_two]
    exact one_add_one_coeff_two
  simp [h1, h2]

/-- Characterisation: `6 / 2 = 3`, exponents subtract, `α_p(6) − v_p(2) = v_p(3)`.
See more: Hazewinkel, Formal Groups and Applications, Definitions (17.4.4).
Catalogue: ht-def-generalized-supernatural-witt-vectors. -/
theorem Supernatural.ofPNat_six_div_two :
    Supernatural.ofPNat 6 / (2 : ℕ+) = Supernatural.ofPNat 3 := by
  ext p
  change (((6 : ℕ).factorization p : ℕ) : ℕ∞) - ((2 : ℕ).factorization p : ℕ) =
    ((3 : ℕ).factorization p : ℕ)
  rw [show (6 : ℕ) = 2 * 3 from rfl, Nat.factorization_mul two_ne_zero three_ne_zero,
    Finsupp.add_apply, ← ENat.natCast_sub, Nat.add_sub_cancel_left]

/-- Characterisation: `p^∞ / p = p^∞`, since `∞ − 1 = ∞` at `p` and `0 − 0 = 0` elsewhere.
See more: Hazewinkel, Formal Groups and Applications, Definitions (17.4.4).
Catalogue: ht-def-generalized-supernatural-witt-vectors. -/
theorem Supernatural.primePowInfty_div_self (p : Nat.Primes) :
    Supernatural.primePowInfty p / (p : ℕ).toPNat p.2.pos = Supernatural.primePowInfty p := by
  ext q
  change (if q = p then ⊤ else 0) - ((p : ℕ).factorization q : ℕ∞) =
    if q = p then ⊤ else 0
  split_ifs with hq
  · exact ENat.top_sub_natCast _
  · exact zero_tsub _

private theorem one_mem_div (n : Supernatural) (m : ℕ+) : (1 : ℕ+) ∈ (n / m).divisors :=
  one_mem_divisors _

/-- Characterisation: on `W_{2^∞}(ℤ)`, `f_2 : W_{2^∞}(ℤ) → W_{2^∞/2}(ℤ)` has first coordinate
the ghost component `w_2`, `(f_2 x)_1 = x_1^2 + 2 x_2`.
See more: Hazewinkel, Formal Groups and Applications, Definitions (17.4.4).
Catalogue: ht-def-generalized-supernatural-witt-vectors. -/
theorem SupernaturalWittVector.frobenius_two_coeff_one
    (x : SupernaturalWittVector (Supernatural.primePowInfty ⟨2, Nat.prime_two⟩) ℤ) :
    (SupernaturalWittVector.frobenius 2 x).coeff ⟨1, one_mem_div _ 2⟩ =
      x.coeff ⟨1, one_mem_divisors _⟩ ^ 2 + 2 * x.coeff ⟨2, two_mem_primePowInfty_two⟩ := by
  change (BigWittVector.frobenius 2 x.lift).coeff 1 = _
  rw [WittHopfSanity.frobenius_two_coeff_one, lift_coeff_of_mem _ (one_mem_divisors _),
    lift_coeff_of_mem _ two_mem_primePowInfty_two]

/-- Degenerate case: `f_1 : W_n(A) → W_{n/1}(A)` keeps the first coordinate, `(f_1 x)_1 = x_1`,
for every supernatural `n`.
See more: Hazewinkel, Formal Groups and Applications, Definitions (17.4.4).
Catalogue: ht-def-generalized-supernatural-witt-vectors. -/
theorem SupernaturalWittVector.frobenius_one_coeff_one (n : Supernatural) {A : Type*}
    [CommRing A] (x : SupernaturalWittVector n A) :
    (SupernaturalWittVector.frobenius 1 x).coeff ⟨1, one_mem_div n 1⟩ =
      x.coeff ⟨1, one_mem_divisors n⟩ := by
  change (BigWittVector.frobenius 1 x.lift).coeff 1 = _
  rw [WittHopfSanity.frobenius_one_coeff_one, lift_coeff_of_mem _ (one_mem_divisors n)]

/-- Characterisation: `V_3` vanishes on `W_{2^∞}(ℤ)` (`3 ∉ N(2^∞)`), here at the coordinates
`1` and `2`: `(V_3 x)_1 = (V_3 x)_2 = 0` for every `x`.
See more: Hazewinkel, Formal Groups and Applications, Definitions (17.4.4).
Catalogue: ht-def-generalized-supernatural-witt-vectors. -/
theorem SupernaturalWittVector.verschiebung_three_coeff
    (x : SupernaturalWittVector (Supernatural.primePowInfty ⟨2, Nat.prime_two⟩) ℤ) :
    (SupernaturalWittVector.verschiebung 3 x).coeff ⟨1, one_mem_divisors _⟩ = 0 ∧
      (SupernaturalWittVector.verschiebung 3 x).coeff ⟨2, two_mem_primePowInfty_two⟩ = 0 := by
  refine ⟨?_, ?_⟩
  · change BigWittVector.exponentialInvCoeff _ 1 = 0
    rw [WittHopfSanity.exponentialInvCoeff_one, PowerSeries.lambdaVerschiebung,
      PowerSeries.coeff_lambdaMk, if_neg one_ne_zero,
      if_neg (by decide : ¬ ((3 : ℕ+) : ℕ) ∣ 1), neg_zero]
  · change BigWittVector.exponentialInvCoeff _ 2 = 0
    rw [WittHopfSanity.exponentialInvCoeff_two, PowerSeries.lambdaVerschiebung,
      PowerSeries.coeff_lambdaMk, if_neg two_ne_zero,
      if_neg (by decide : ¬ ((3 : ℕ+) : ℕ) ∣ 2), neg_zero]

/-- Characterisation: `V_2` on `W_{2^∞}(A)` shifts, `(V_2 x)_1 = 0` and `(V_2 x)_2 = x_1`.
See more: Hazewinkel, Formal Groups and Applications, Definitions (17.4.4).
Catalogue: ht-def-generalized-supernatural-witt-vectors. -/
theorem SupernaturalWittVector.verschiebung_two_coeff {A : Type*} [CommRing A]
    (x : SupernaturalWittVector (Supernatural.primePowInfty ⟨2, Nat.prime_two⟩) A) :
    (SupernaturalWittVector.verschiebung 2 x).coeff ⟨1, one_mem_divisors _⟩ = 0 ∧
      (SupernaturalWittVector.verschiebung 2 x).coeff ⟨2, two_mem_primePowInfty_two⟩ =
        x.coeff ⟨1, one_mem_divisors _⟩ := by
  obtain ⟨h1, h2⟩ := WittHopfSanity.verschiebung_two_coeff x.lift
  rw [lift_coeff_of_mem _ (one_mem_divisors _)] at h2
  exact ⟨h1, h2⟩

/-- `τ(1) = 1` in `W_n(A)`.
See more: Hazewinkel, Formal Groups and Applications, Teichmuller mapping (17.4.8).
Catalogue: ht-def-teichmuller-representative. -/
theorem SupernaturalWittVector.teichmuller_one (n : Supernatural) (A : Type*) [CommRing A] :
    teichmuller n (1 : A) = 1 := rfl

private theorem pow_mem_primePowInfty (p : ℕ) [hp : Fact p.Prime] (i : ℕ) :
    (⟨p ^ i, pow_pos hp.out.pos i⟩ : ℕ+) ∈
      (Supernatural.primePowInfty (⟨p, hp.out⟩ : Nat.Primes)).divisors :=
  mem_divisors_primePowInfty.2 ⟨i, rfl⟩

/-- Agreement: on `W_{p^∞}(A)` the coordinate of `τ(a)` at `p^i` is Mathlib's
`(WittVector.teichmuller p a).coeff i`.
See more: Hazewinkel, Formal Groups and Applications, Teichmuller mapping (17.4.8).
Catalogue: ht-def-teichmuller-representative. -/
theorem SupernaturalWittVector.teichmuller_coeff_primePow (p : ℕ) [hp : Fact p.Prime]
    {A : Type*} [CommRing A] (a : A) (i : ℕ) :
    (teichmuller (Supernatural.primePowInfty (⟨p, hp.out⟩ : Nat.Primes)) a).coeff
      ⟨⟨p ^ i, pow_pos hp.out.pos i⟩, pow_mem_primePowInfty p i⟩ =
        (WittVector.teichmuller p a).coeff i := by
  change (if (⟨p ^ i, pow_pos hp.out.pos i⟩ : ℕ+) = 1 then a else 0) = _
  rcases i with _ | i
  · rw [WittVector.teichmuller_coeff_zero]
    exact if_pos rfl
  · rw [if_neg, WittVector.teichmuller_coeff_pos p a (i + 1) i.succ_pos]
    intro e
    have e' : p ^ (i + 1) = 1 := congrArg PNat.val e
    exact absurd e' (one_lt_pow₀ hp.out.one_lt i.succ_ne_zero).ne'

/-- Characterisation: `τ(a) τ(b) = τ(a b)` in `W_{2^∞}(A)` at the coordinates `1` and `2`
(`Π_1 = X_1 Y_1`, `Π_2 = X_1^2 Y_2 + X_2 Y_1^2 + 2 X_2 Y_2`).
See more: Hazewinkel, Formal Groups and Applications, Teichmuller mapping (17.4.8).
Catalogue: ht-def-teichmuller-representative. -/
theorem SupernaturalWittVector.teichmuller_mul_coeff_two {A : Type*} [CommRing A] (a b : A) :
    let n := Supernatural.primePowInfty ⟨2, Nat.prime_two⟩
    (teichmuller n a * teichmuller n b).coeff ⟨1, one_mem_divisors n⟩ =
        (teichmuller n (a * b)).coeff ⟨1, one_mem_divisors n⟩ ∧
      (teichmuller n a * teichmuller n b).coeff ⟨2, two_mem_primePowInfty_two⟩ =
        (teichmuller n (a * b)).coeff ⟨2, two_mem_primePowInfty_two⟩ := by
  intro n
  have l1 : ∀ c : A, (teichmuller n c).lift.coeff 1 = c := fun c ↦ by
    rw [lift_coeff_of_mem _ (one_mem_divisors n)]
    rfl
  have l2 : ∀ c : A, (teichmuller n c).lift.coeff 2 = 0 := fun c ↦ by
    rw [lift_coeff_of_mem _ two_mem_primePowInfty_two]
    rfl
  refine ⟨?_, ?_⟩
  · rw [mul_coeff_mk, wittMul_one', teichmuller_coeff_mk, if_pos rfl]
    simp [l1]
  · rw [mul_coeff_mk, wittMul_two', teichmuller_coeff_mk, if_neg (by decide : (2 : ℕ+) ≠ 1)]
    simp [l1, l2]

/-- Characterisation (with the source's `a_i = 0` for `i ≤ n`): the Witt vector with `a_2 = 1`
and all other coordinates `0` lies in `ā_1(ℤ)`, while `1 = (1, 0, …)` does not.
See more: Hazewinkel, Formal Groups and Applications, Caveat (17.4.6), Remarks (17.4.7).
Catalogue: ht-def-truncated-witt-vectors. -/
theorem BigWittVector.truncIdeal_one :
    (⟨fun d ↦ if d = 2 then 1 else 0⟩ : BigWittVector ℤ) ∈ truncIdeal 1 ℤ ∧
      (1 : BigWittVector ℤ) ∉ truncIdeal 1 ℤ := by
  simp only [BigWittVector.truncIdeal, BigWittVector.vanishingIdeal, Set.mem_ofPred_eq]
  refine ⟨fun d hd ↦ ?_, fun h ↦ ?_⟩
  · split_ifs with h2
    · subst h2
      exact absurd hd (by decide)
    · rfl
  · have h1 := h 1 le_rfl
    change (if (1 : ℕ+) = 1 then (1 : ℤ) else 0) = 0 at h1
    simp at h1

private theorem one_mem_trunc_one : (1 : ℕ+) ∈ {d : ℕ+ | (d : ℕ) ≤ 1} :=
  show (1 : ℕ) ≤ 1 by decide

/-- Degenerate case: `W̄_0(ℤ)` is the zero ring (it has no coordinates), while `W̄_1(ℤ)` (one
coordinate) is not: `1 ≠ 0` there.
See more: Hazewinkel, Formal Groups and Applications, Caveat (17.4.6), Remarks (17.4.7).
Catalogue: ht-def-truncated-witt-vectors. -/
theorem TruncatedBigWittVector.subsingleton_zero :
    Subsingleton (TruncatedBigWittVector 0 ℤ) ∧ (1 : TruncatedBigWittVector 1 ℤ) ≠ 0 := by
  refine ⟨⟨fun _ _ ↦ QuotientOn.ext (funext fun d ↦
    absurd (d.2 : ((d : ℕ+) : ℕ) ≤ 0) (Nat.not_le.2 (d : ℕ+).pos))⟩, fun h ↦ ?_⟩
  have h1 := congrArg (fun x : TruncatedBigWittVector 1 ℤ ↦ x.coeff ⟨1, one_mem_trunc_one⟩) h
  exact absurd h1 (by decide)

private theorem one_mem_trunc_three : (1 : ℕ+) ∈ {d : ℕ+ | (d : ℕ) ≤ 3} :=
  show (1 : ℕ) ≤ 3 by decide

private theorem two_mem_trunc_three : (2 : ℕ+) ∈ {d : ℕ+ | (d : ℕ) ≤ 3} :=
  show (2 : ℕ) ≤ 3 by decide

/-- Caveat (17.4.6): `W̄_3(ℤ)` has a coordinate at `2`, where `1 + 1` has entry `−1`, while
`2 ∉ N(3)`, so `W̄_3` is not `W_3` of `3` regarded as a supernatural number.
See more: Hazewinkel, Formal Groups and Applications, Caveat (17.4.6), Remarks (17.4.7).
Catalogue: ht-def-truncated-witt-vectors. -/
theorem TruncatedBigWittVector.one_add_one_coeff_two :
    (1 + 1 : TruncatedBigWittVector 3 ℤ).coeff ⟨2, two_mem_trunc_three⟩ = -1 ∧
      (2 : ℕ+) ∉ (Supernatural.ofPNat 3).divisors := by
  refine ⟨?_, fun h ↦ ?_⟩
  · rw [add_coeff_mk, wittAdd_two']
    have h1 : (1 : TruncatedBigWittVector 3 ℤ).lift.coeff 1 = 1 := by
      rw [lift_coeff_of_mem _ one_mem_trunc_three]
      rfl
    have h2 : (1 : TruncatedBigWittVector 3 ℤ).lift.coeff 2 = 0 := by
      rw [lift_coeff_of_mem _ two_mem_trunc_three]
      rfl
    simp [h1, h2]
  · rw [Supernatural.divisors_ofPNat] at h
    exact absurd (h : (2 : ℕ) ∣ 3) (by decide)

namespace SupernaturalPrep

/-- The prime `2` as an element of `Nat.Primes`. -/
def primeTwo : Nat.Primes := ⟨2, Nat.prime_two⟩

/-- The supernatural number `2^∞ = ∏_p p^{α_p}` with `α_2 = ∞` and `α_p = 0` for `p ≠ 2`; it is
not a positive integer (`twoInf_ne_ofPNat`) and `N(2^∞) = {1, 2, 4, …}` is infinite.
See more: Hazewinkel, Formal Groups and Applications, Definitions (17.4.1).
Catalogue: ht-def-supernatural-number. -/
def twoInf_prepWitness : Supernatural := Supernatural.primePowInfty primeTwo

/-- The exponent of `2` in `2^∞` is `∞`.
Catalogue: ht-def-supernatural-number. -/
theorem twoInf_exponent_two : twoInf_prepWitness.exponent primeTwo = ⊤ := by
  simp [twoInf_prepWitness, Supernatural.primePowInfty]

/-- `2^∞` is not a positive integer: its exponent at `2` is infinite.
Catalogue: ht-def-supernatural-number. -/
theorem twoInf_ne_ofPNat (m : ℕ+) : twoInf_prepWitness ≠ Supernatural.ofPNat m := by
  intro h
  have := congrArg (fun n : Supernatural ↦ n.exponent primeTwo) h
  simp [twoInf_exponent_two, Supernatural.ofPNat] at this

/-- `1 ∈ N(2^∞)`.
Catalogue: ht-def-supernatural-number. -/
theorem one_mem_twoInf : (1 : ℕ+) ∈ twoInf_prepWitness.divisors := fun _ ↦ by simp

/-- `2 ∈ N(2^∞)`.
Catalogue: ht-def-supernatural-number. -/
theorem two_mem_twoInf : (2 : ℕ+) ∈ twoInf_prepWitness.divisors :=
  mem_divisors_primePowInfty.2 ⟨1, rfl⟩

/-- `4 = 2^2 ∈ N(2^∞)`.
Catalogue: ht-def-supernatural-number. -/
theorem four_mem_twoInf : (4 : ℕ+) ∈ twoInf_prepWitness.divisors :=
  mem_divisors_primePowInfty.2 ⟨2, rfl⟩

/-- The Teichmüller representative `τ(2) = (2, 0, 0, …)` in the ring `W_{2^∞}(ℤ)` of `2`-typical
Witt vectors of `ℤ`, on the coordinates `(a_d)_{d ∈ N(2^∞)}`, `N(2^∞) = {1, 2, 4, …}`; it is
neither `0` nor `1` (`tauTwo_coeff_one`).
See more: Hazewinkel, Formal Groups and Applications, Definitions (17.4.4), (17.4.8).
Catalogue: ht-def-generalized-supernatural-witt-vectors. -/
def tauTwo_prepWitness : BigWittVector.QuotientOn twoInf_prepWitness.divisors ℤ :=
  SupernaturalWittVector.teichmuller twoInf_prepWitness 2

/-- The first coordinate of `τ(2)` is `2`.
Catalogue: ht-def-generalized-supernatural-witt-vectors. -/
theorem tauTwo_coeff_one : tauTwo_prepWitness.coeff ⟨1, one_mem_twoInf⟩ = 2 := rfl

/-- The coordinate of `τ(2)` at `4` is `0`.
Catalogue: ht-def-generalized-supernatural-witt-vectors. -/
theorem tauTwo_coeff_four : tauTwo_prepWitness.coeff ⟨4, four_mem_twoInf⟩ = 0 := rfl

end SupernaturalPrep

/-- Characterisation: `e_n` reads the coordinates on `N(n)` at their own index; for
`a = (1, 2, 3, …) ∈ W(ℤ)`, `e_{2^∞}(a)` has coordinate `2` at `2` and `4` at `4`. Catches an
`e_n` with the wrong basepoint (reading `a_{d+1}` at `d`), under which they are `3` and `5`.
See more: Hazewinkel, Formal Groups and Applications, Definitions (17.4.4).
Catalogue: ht-def-generalized-supernatural-witt-vectors. -/
theorem BigWittVector.QuotientOn.project_coeff_twoInf :
    (QuotientOn.project SupernaturalPrep.twoInf_prepWitness.divisors
        (⟨fun d ↦ ((d : ℕ) : ℤ)⟩ : BigWittVector ℤ)).coeff ⟨2, SupernaturalPrep.two_mem_twoInf⟩ =
          2 ∧
      (QuotientOn.project SupernaturalPrep.twoInf_prepWitness.divisors
        (⟨fun d ↦ ((d : ℕ) : ℤ)⟩ : BigWittVector ℤ)).coeff ⟨4, SupernaturalPrep.four_mem_twoInf⟩ =
          4 :=
  ⟨rfl, rfl⟩

/-- Non-degeneracy: `1 ≠ 0` in `W_{2^∞}(ℤ)`, the first coordinate of `1 = e_n(1)` being `1`.
Catches an `e_n` reading the wrong coordinate (e.g. `a_{d+1}` at `d`), under which `1 = 0`.
See more: Hazewinkel, Formal Groups and Applications, Definitions (17.4.4).
Catalogue: ht-def-generalized-supernatural-witt-vectors. -/
theorem SupernaturalWittVector.one_coeff_one_twoInf :
    (1 : SupernaturalWittVector SupernaturalPrep.twoInf_prepWitness ℤ).coeff
      ⟨1, SupernaturalPrep.one_mem_twoInf⟩ = 1 := rfl

/-- The Teichmüller representative `τ(2) ∈ W_{2^∞}(ℤ)` has first coordinate `2` (so
`e_n` keeps the first coordinate of `(2, 0, 0, …)`); under an `e_n` reading `a_{d+1}` at `d` it
would be `0`.
See more: Hazewinkel, Formal Groups and Applications, Definitions (17.4.4), (17.4.8).
Catalogue: ht-def-generalized-supernatural-witt-vectors. -/
theorem SupernaturalWittVector.teichmuller_two_coeff_one :
    (SupernaturalWittVector.teichmuller SupernaturalPrep.twoInf_prepWitness (2 : ℤ)).coeff
      ⟨1, SupernaturalPrep.one_mem_twoInf⟩ = 2 := rfl
