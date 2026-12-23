import Canon.RingTheory.FormalGroup.Entwined
import Canon.RingTheory.FormalGroup.Universal.Sanity
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

noncomputable section

namespace EntwinedPair

variable {R : Type*} [CommRing R] {m : ℕ}

/-- The pair `b(1) = I`, `b(n) = E` (`n ≥ 2`), `c(p, 1) = E`, `c(p, d) = 0` (`d ≥ 2`), for `E`
idempotent and equal to each of its entrywise powers. -/
private def idemPair (E : Matrix (Fin m) (Fin m) R) (hE : E * E = E)
    (hpow : ∀ k ≠ 0, E.map (· ^ k) = E) : EntwinedPair R m where
  b n := if n = 1 then 1 else E
  c _ d := if d = 1 then E else 0
  b_one := if_pos rfl
  b_prime_mul p n := by
    have hp : (p : ℕ).toPNat' * n ≠ 1 := by
      intro h
      have h' := congrArg PNat.val h
      rw [PNat.mul_coe, Nat.toPNat'_coe, if_pos p.2.pos] at h'
      exact p.2.one_lt.ne' (Nat.eq_one_of_mul_eq_one_right h')
    rw [if_neg hp, entwiningSum, Finset.sum_eq_single ((1 : ℕ), (n : ℕ))]
    · simp only [one_smul, PNat.coe_toPNat', if_pos (show Nat.toPNat' 1 = 1 from rfl),
        hpow _ n.ne_zero]
      split_ifs <;> simp [hE]
    · rintro x hx hne
      obtain ⟨hmul, hn0⟩ := Nat.mem_divisorsAntidiagonal.1 hx
      have hx0 : x.1 * x.2 ≠ 0 := hmul ▸ hn0
      have h1 : x.1.toPNat' ≠ 1 := by
        intro h
        have h' := congrArg PNat.val h
        rw [Nat.toPNat'_coe, if_pos (Nat.pos_of_ne_zero (left_ne_zero_of_mul hx0))] at h'
        have h'' : x.1 = 1 := h'
        exact hne (Prod.ext h'' (by rw [h'', one_mul] at hmul; exact hmul))
      rw [if_neg h1]
      ext i j
      simp [zero_pow (right_ne_zero_of_mul hx0)]
    · intro h
      exact absurd (Nat.mem_divisorsAntidiagonal.2 ⟨one_mul _, n.ne_zero⟩) h

private theorem one_map_pow (k : ℕ) (hk : k ≠ 0) :
    (1 : Matrix (Fin m) (Fin m) R).map (· ^ k) = 1 := by
  ext i j
  by_cases h : i = j <;> simp [Matrix.one_apply, h, zero_pow hk]

/-- The pair `b ≡ I`, `c(p, d) = δ_{d,1} I` of `X + Y - XY` (logarithm `Σ Xⁿ/n`). -/
private def unitPair (R : Type*) [CommRing R] (m : ℕ) : EntwinedPair R m :=
  idemPair 1 (one_mul 1) one_map_pow

/-- `E = [[1, 1], [0, 0]]`. -/
private def idemMatrix : Matrix (Fin 2) (Fin 2) ℤ := !![1, 1; 0, 0]

private def idemMatrixPair : EntwinedPair ℤ 2 :=
  idemPair idemMatrix
    (by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [idemMatrix, Matrix.mul_apply, Fin.sum_univ_two])
    (fun k hk ↦ by ext i j; fin_cases i <;> fin_cases j <;> simp [idemMatrix, zero_pow hk])

/-- For every entwined pair and prime `p`, `b(p) = c(p, 1)` (the relation at `n = 1`). -/
theorem b_prime_eq_c_one (P : EntwinedPair R m) (p : Nat.Primes) :
    P.b (p : ℕ).toPNat' = P.c p 1 := by
  have h : P.b ((p : ℕ).toPNat' * 1) = entwiningSum P.b P.c p 1 := P.b_prime_mul p 1
  rw [mul_one, entwiningSum, Nat.divisorsAntidiagonal_one, Finset.sum_singleton] at h
  rw [h]
  ext i j
  simp [show Nat.toPNat' 1 = 1 from rfl, P.b_one]

/-- For every entwined pair and prime `p`, `b(2p) = c(2, 1) c(p, 1)^{[2]} + 2 c(p, 2)`. -/
theorem b_prime_mul_two (P : EntwinedPair R m) (p : Nat.Primes) :
    P.b ((p : ℕ).toPNat' * 2) =
      P.c ⟨2, Nat.prime_two⟩ 1 * (P.c p 1).map (· ^ 2) + 2 • P.c p 2 := by
  have h : P.b ((p : ℕ).toPNat' * 2) = entwiningSum P.b P.c p 2 := P.b_prime_mul p 2
  have h2 : P.b 2 = P.c ⟨2, Nat.prime_two⟩ 1 := b_prime_eq_c_one P ⟨2, Nat.prime_two⟩
  have hd : Nat.divisorsAntidiagonal 2 = {(1, 2), (2, 1)} := by decide
  rw [h, entwiningSum, hd, Finset.sum_pair (by decide)]
  simp only [show Nat.toPNat' 1 = 1 from rfl, show Nat.toPNat' 2 = 2 from rfl, P.b_one, h2]
  ext i j
  simp

/-- The pair `b ≡ I_m`, `c(p, 1) = I_m`, `c(p, d) = 0` for `d ≥ 2` is entwined. -/
theorem exists_unitPair :
    ∃ P : EntwinedPair R m, (∀ n, P.b n = 1) ∧ ∀ p d, P.c p d = if d = 1 then 1 else 0 :=
  ⟨unitPair R m, fun n ↦ by simp [unitPair, idemPair], fun _ _ ↦ rfl⟩

/-- The one-dimensional entwined pair over `ℤ` of the multiplicative formal group law
`X + Y - XY` (logarithm `Σ Xⁿ/n`, so `b(n) = n aₙ = 1`): `b ≡ 1`, `c(p, 1) = 1`, `c(p, d) = 0`
for `d ≥ 2`, its structure coefficients (Hazewinkel, Formal Groups and Applications, (27.4.8),
Definition (27.4.9)). -/
def multiplicativePair : EntwinedPair ℤ 1 :=
  unitPair ℤ 1

/-- The multiplicative pair is not the zero pair: `b(n) = 1` for every `n`. -/
theorem multiplicativePair_b (n : ℕ+) : multiplicativePair.b n = 1 := by
  simp [multiplicativePair, unitPair, idemPair]

/-- Non-instance: in dimension `m ≥ 1` over a nonzero ring, `b(1)` is never the zero matrix. -/
theorem b_one_ne_zero [Nontrivial R] (P : EntwinedPair R (m + 1)) : P.b 1 ≠ 0 := by
  rw [P.b_one]
  exact one_ne_zero

end EntwinedPair

namespace UniversalEntwinedRing

open UniversalEntwinedPolyRing

variable {A : Type*} [CommRing A] {m : ℕ}

private def liftPoly (P : EntwinedPair A m) : UniversalEntwinedPolyRing m →+* A :=
  MvPolynomial.eval₂Hom (Int.castRingHom A) fun
    | (.inl (p, d), i, j) => P.c p d i j
    | (.inr r, i, j) => P.b r i j

private theorem liftPoly_var_inr (P : EntwinedPair A m) (r : ℕ+) :
    (liftPoly P).mapMatrix (var (.inr r)) = P.b r := by
  ext i j
  simp [liftPoly, var]

private theorem liftPoly_var_inl (P : EntwinedPair A m) (p : Nat.Primes) (d : ℕ+) :
    (liftPoly P).mapMatrix (var (.inl (p, d))) = P.c p d := by
  ext i j
  simp [liftPoly, var]

private theorem mapMatrix_entwiningSum {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (b : ℕ+ → Matrix (Fin m) (Fin m) R) (c : Nat.Primes → ℕ+ → Matrix (Fin m) (Fin m) R)
    (p : Nat.Primes) (n : ℕ) :
    f.mapMatrix (EntwinedPair.entwiningSum b c p n) =
      EntwinedPair.entwiningSum (fun r ↦ f.mapMatrix (b r)) (fun q d ↦ f.mapMatrix (c q d)) p
        n := by
  ext i j
  simp [EntwinedPair.entwiningSum, Matrix.sum_apply, Matrix.mul_apply, map_sum, map_mul]

private theorem ideal_le_ker (P : EntwinedPair A m) : ideal m ≤ RingHom.ker (liftPoly P) := by
  refine Ideal.span_le.2 ?_
  rintro x ⟨i, j, rfl | ⟨p, n, rfl⟩⟩
  · have h : (liftPoly P).mapMatrix (var (.inr 1) - 1) = 0 := by
      rw [map_sub, map_one, liftPoly_var_inr, P.b_one, sub_self]
    exact RingHom.mem_ker.2 (congrFun (congrFun h i) j)
  · have h : (liftPoly P).mapMatrix (var (.inr ((p : ℕ).toPNat' * n)) -
        EntwinedPair.entwiningSum (fun r ↦ var (.inr r)) (fun p n ↦ var (.inl (p, n))) p n) =
          0 := by
      rw [map_sub, mapMatrix_entwiningSum, liftPoly_var_inr]
      simp only [liftPoly_var_inr, liftPoly_var_inl]
      rw [P.b_prime_mul, sub_self]
    exact RingHom.mem_ker.2 (congrFun (congrFun h i) j)

private def lift (P : EntwinedPair A m) : UniversalEntwinedRing m →+* A :=
  Ideal.Quotient.lift _ (liftPoly P) fun _ ha ↦ RingHom.mem_ker.1 (ideal_le_ker P ha)

/-- `L̄ → ℤ` classifying the pair `b ≡ I`, `c(p, d) = δ_{d,1} I`: it sends every `B(r)` to `I`. -/
theorem exists_hom_unitPair (m : ℕ) :
    ∃ φ : UniversalEntwinedRing m →+* ℤ, ∀ r : ℕ+,
      φ.mapMatrix ((EntwinedPair.universal m).b r) = 1 :=
  ⟨lift (EntwinedPair.unitPair ℤ m), fun r ↦ by
    ext i j
    simp [lift, EntwinedPair.universal, liftPoly, var, EntwinedPair.unitPair,
      EntwinedPair.idemPair]⟩

/-- `L̄` is not the zero ring, in every dimension. -/
theorem nontrivial (m : ℕ) : Nontrivial (UniversalEntwinedRing m) :=
  (lift (EntwinedPair.unitPair ℤ m)).domain_nontrivial

/-- For `m = 2` the off-diagonal entry `B(2)_{12}` of the universal pair is not forced: some
`L̄ → ℤ` sends it to `1`. -/
theorem exists_hom_offDiagonal :
    ∃ φ : UniversalEntwinedRing 2 →+* ℤ, φ ((EntwinedPair.universal 2).b 2 0 1) = 1 :=
  ⟨lift EntwinedPair.idemMatrixPair, by
    simp [lift, EntwinedPair.universal, liftPoly, var, EntwinedPair.idemMatrixPair,
      EntwinedPair.idemPair, EntwinedPair.idemMatrix, show (2 : ℕ+) ≠ 1 by decide]⟩

end UniversalEntwinedRing

namespace OnePrimeEntwinedRing

open EntwinedPair

variable (ord : ℕ ≃ Nat.Primes) {m : ℕ}

private theorem peelRec_one {R : Type*} [CommRing R]
    (c : Nat.Primes → ℕ+ → Matrix (Fin m) (Fin m) R) (π : ℕ → Nat.Primes) :
    peelRec c π 1 = 1 := by
  rw [peelRec]
  simp

private theorem peelRec_eq {R : Type*} [CommRing R]
    (c : Nat.Primes → ℕ+ → Matrix (Fin m) (Fin m) R) (π : ℕ → Nat.Primes) {n : ℕ} (h2 : 2 ≤ n)
    (hd : (π n : ℕ) ∣ n) :
    peelRec c π n = ∑ x ∈ (n / π n).divisorsAntidiagonal,
      x.1 • peelRec c π x.2 * (c (π n) x.1.toPNat').map (· ^ x.2) := by
  rw [peelRec, dif_pos ⟨h2, hd⟩]
  exact Finset.sum_attach _
    (fun x : ℕ × ℕ ↦ x.1 • peelRec c π x.2 * (c (π n) x.1.toPNat').map (· ^ x.2))

private theorem maxPrime_prime (q : Nat.Primes) : maxPrime ord q = q := by
  simp only [maxPrime, q.2.primeFactors, Finset.sup_singleton, dif_pos q.2]
  exact ord.apply_symm_apply _

private theorem maxPrime_mul : maxPrime ord ((ord 0 : ℕ) * ord 1) = ord 1 := by
  have h0 := (ord 0).2
  have h1 := (ord 1).2
  simp only [maxPrime, Nat.primeFactors_mul h0.ne_zero h1.ne_zero, h0.primeFactors,
    h1.primeFactors, Finset.sup_union, Finset.sup_singleton, dif_pos h0, dif_pos h1]
  show ord (max (ord.symm (ord 0)) (ord.symm (ord 1))) = ord 1
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  rfl

private theorem peelRecQ_first :
    peelRec (fun q d ↦ if q = ord 0 then 0 else varC (m := m) ord ℚ q d) (maxPrime ord) (ord 0) =
      0 := by
  have h0 := (ord 0).2
  rw [peelRec_eq _ _ h0.two_le (by simp [maxPrime_prime]), maxPrime_prime, Nat.div_self h0.pos,
    Nat.divisorsAntidiagonal_one, Finset.sum_singleton]
  ext i j
  simp

/-- `A(p₁) = p₁⁻¹ C(p₁, 1)`. -/
theorem matA_first :
    matA (m := m) ord (ord 0) = ((ord 0 : ℕ) : ℚ)⁻¹ • varC ord ℚ (ord 0) 1 := by
  have h0 := (ord 0).2
  unfold matA
  rw [peelRec_eq _ _ h0.two_le (by simp [maxPrime_prime]), maxPrime_prime, Nat.div_self h0.pos,
    Nat.divisorsAntidiagonal_one, Finset.sum_singleton]
  ext i j
  simp [peelRec_one, show Nat.toPNat' 1 = 1 from rfl]

/-- `Q(p₁) = 0`: the only term of `A(p₁)` has `s₁ = 1`. -/
theorem matQ_first : matQ (m := m) ord (ord 0) = 0 := by
  unfold matQ
  rw [peelRecQ_first, smul_zero]

/-- `Q(p₁p₂) = p₂⁻¹ C(p₂, p₁)`: of the two terms of `A(p₁p₂)` (peeling `p₂` first), only
`p₂⁻¹ C(p₂, p₁)` has `s₁ = 0`. -/
theorem matQ_first_mul_second :
    matQ (m := m) ord ((ord 0 : ℕ) * ord 1) =
      ((ord 1 : ℕ) : ℚ)⁻¹ • varC ord ℚ (ord 1) (ord 0 : ℕ).toPNat' := by
  have h0 := (ord 0).2
  have h1 := (ord 1).2
  have hne : ord 1 ≠ ord 0 := fun h ↦ one_ne_zero (ord.injective h)
  have hsum : peelRec (fun q d ↦ if q = ord 0 then 0 else varC (m := m) ord ℚ q d) (maxPrime ord)
      ((ord 0 : ℕ) * ord 1) = (ord 0 : ℕ) • varC (m := m) ord ℚ (ord 1) (ord 0 : ℕ).toPNat' := by
    rw [peelRec_eq _ _ (le_trans (by norm_num : 2 ≤ 2 * 2) (Nat.mul_le_mul h0.two_le h1.two_le))
        (by rw [maxPrime_mul]; exact dvd_mul_left _ _), maxPrime_mul, Nat.mul_div_cancel _ h1.pos,
      Nat.sum_divisorsAntidiagonal (fun a b ↦ a • peelRec
        (fun q d ↦ if q = ord 0 then 0 else varC (m := m) ord ℚ q d) (maxPrime ord) b *
          (if ord 1 = ord 0 then 0 else varC (m := m) ord ℚ (ord 1) a.toPNat').map (· ^ b)),
      h0.divisors, Finset.sum_pair h0.one_lt.ne]
    simp only [Nat.div_one, Nat.div_self h0.pos, peelRecQ_first, peelRec_one, smul_zero, zero_mul,
      zero_add, if_neg hne, pow_one, Matrix.map_id', smul_mul_assoc, one_mul]
  have ha : ((ord 0 : ℕ) : ℚ) ≠ 0 := by exact_mod_cast h0.ne_zero
  unfold matQ
  rw [hsum, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul]
  congr 1
  rw [Nat.cast_mul, mul_inv, mul_right_comm, inv_mul_cancel₀ ha, one_mul]

/-- Non-instance: `C(p₁, p₂)` is not an indeterminate of `L(p<)` (`p₂` has index `> 1`). -/
theorem varC_first_second (R : Type*) [CommRing R] :
    varC (m := m) ord R (ord 0) (ord 1 : ℕ).toPNat' = 0 := by
  ext k l
  simp only [varC, Matrix.of_apply, Matrix.zero_apply]
  rw [dif_neg]
  intro h
  have := h (ord 1) (by simp [Nat.toPNat'_coe, (ord 1).2.pos])
  simp at this

/-- For every admissible `(q, d)`, `L(p<) → L̄` sends the matrix `C(q, d)` of indeterminates of
`L(p<)` to the matrix `C(q, d)` of the universal entwined pair, entry by entry. -/
theorem toUniversal_mapMatrix_varC (q : Nat.Primes) (d : ℕ+)
    (h : ∀ q' : Nat.Primes, (q' : ℕ) ∣ d → ord.symm q' ≤ ord.symm q) :
    (toUniversal (m := m) ord).mapMatrix (varC ord ℤ q d) = (EntwinedPair.universal m).c q d := by
  ext k l
  simp only [toUniversal, varC, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply,
    dif_pos h, EntwinedPair.universal, UniversalEntwinedPolyRing.var]
  simp

/-- `L(p<) → L̄` sends `C(p₁, 1)` to `b(p₁)` of the universal pair: (27.6.1) at `n = p₁`,
denominators cleared. -/
theorem toUniversal_mapMatrix_varC_first :
    (toUniversal (m := m) ord).mapMatrix (varC ord ℤ (ord 0) 1) =
      (EntwinedPair.universal m).b (ord 0 : ℕ).toPNat' := by
  rw [b_prime_eq_c_one, toUniversal_mapMatrix_varC]
  intro q' hq'
  exact absurd (Nat.le_of_dvd one_pos hq') (not_le.2 q'.2.one_lt)

/-- In every dimension, component `k` of `Σ_{n ≥ 1} M(n) Xⁿ` has coefficient `M(n)_{kl}` at `X_lⁿ`
for `n ≥ 1`, and no constant term. -/
theorem matrixSeries_coeff_single {R : Type*} [CommRing R] (M : ℕ → Matrix (Fin m) (Fin m) R)
    (k l : Fin m) {n : ℕ} (hn : 1 ≤ n) :
    MvPowerSeries.coeff (Finsupp.single l n) (matrixSeries M k) = M n k l ∧
      MvPowerSeries.constantCoeff (matrixSeries M k) = 0 := by
  have hn0 : n ≠ 0 := by omega
  constructor
  · show matrixSeries M k (Finsupp.single l n) = _
    simp [matrixSeries, Finsupp.degree_single, hn0, Finsupp.single_left_inj hn0]
  · show matrixSeries M k 0 = _
    simp [matrixSeries]

private theorem peelRec_prime {R : Type*} [CommRing R]
    (c : Nat.Primes → ℕ+ → Matrix (Fin m) (Fin m) R) (π : ℕ → Nat.Primes) (q : Nat.Primes)
    (hq : π q = q) : peelRec c π q = c q 1 := by
  rw [peelRec_eq c π q.2.two_le (by rw [hq]), hq, Nat.div_self q.2.pos,
    Nat.divisorsAntidiagonal_one, Finset.sum_singleton, peelRec_one]
  ext i j
  simp [show Nat.toPNat' 1 = 1 from rfl]

private theorem peelRec_six {R : Type*} [CommRing R]
    (c : Nat.Primes → ℕ+ → Matrix (Fin m) (Fin m) R) (π : ℕ → Nat.Primes)
    (h6 : π 6 = ⟨2, Nat.prime_two⟩) (h3 : π 3 = ⟨3, Nat.prime_three⟩) :
    peelRec c π 6 = c ⟨3, Nat.prime_three⟩ 1 * (c ⟨2, Nat.prime_two⟩ 1).map (· ^ 3) +
      3 • c ⟨2, Nat.prime_two⟩ 3 := by
  have hd : Nat.divisorsAntidiagonal (6 / ((⟨2, Nat.prime_two⟩ : Nat.Primes) : ℕ)) =
      {(1, 3), (3, 1)} := by decide
  rw [peelRec_eq c π (by norm_num) (by rw [h6]; norm_num), h6, hd, Finset.sum_pair (by decide),
    peelRec_prime c π ⟨3, Nat.prime_three⟩ h3, peelRec_one]
  ext i j
  simp [show Nat.toPNat' 1 = 1 from rfl, show Nat.toPNat' 3 = 3 from rfl]

private theorem matA_prime (q : Nat.Primes) :
    matA (m := m) ord q = ((q : ℕ) : ℚ)⁻¹ • varC ord ℚ q 1 := by
  unfold matA
  rw [peelRec_prime _ _ q (maxPrime_prime ord q)]

private theorem matA_one : matA (m := m) ord 1 = 1 := by
  simp only [matA]
  rw [peelRec]
  simp

private theorem coeff_matrixSeries_single {R : Type*} [CommRing R]
    (M : ℕ → Matrix (Fin 1) (Fin 1) R) {n : ℕ} (hn : n ≠ 0) :
    MvPowerSeries.coeff (Finsupp.single 0 n) (matrixSeries M 0) = M n 0 0 := by
  show matrixSeries M 0 (Finsupp.single 0 n) = _
  simp [matrixSeries, hn]

private theorem coeff_matrixSeries_zero {R : Type*} [CommRing R]
    (M : ℕ → Matrix (Fin 1) (Fin 1) R) : MvPowerSeries.coeff 0 (matrixSeries M 0) = 0 := by
  show matrixSeries M 0 0 = _
  simp [matrixSeries]

end OnePrimeEntwinedRing

namespace InfiniteDimFormalGroup

open UniversalEntwinedPolyRing OnePrimeEntwinedRing

variable {A : Type*} [CommRing A] {m : ℕ} (F : InfiniteDimFormalGroup A (Fin m)) [F.IsComm]
  (D : F.CartierDieudonneModule) (hδ : F.IsVBasis (Curve.standard F))

/-- For every prime `p`, `θ_F(B(p)_{ij}) = θ_F(C(p, 1)_{ij})` (the relation at `n = 1`; the
`B`-branch peels `minFac p = p`). -/
theorem entwinedHom_X_inr_prime (p : Nat.Primes) (i j : Fin m) :
    F.entwinedHom D hδ (MvPolynomial.X (.inr (p : ℕ).toPNat', i, j)) =
      F.entwinedHom D hδ (MvPolynomial.X (.inl (p, 1), i, j)) := by
  have hp : (((p : ℕ).toPNat' : ℕ+) : ℕ) = p := by rw [Nat.toPNat'_coe, if_pos p.2.pos]
  simp only [entwinedHom, MvPolynomial.eval₂Hom_X']
  rw [hp, peelRec_prime _ _ p ((dif_pos p.2.ne_one).trans (Subtype.ext p.2.minFac_eq))]
  rfl

/-- `θ_F(B(6)) = θ_F(C(3, 1)) θ_F(C(2, 1))^{[3]} + 3 θ_F(C(2, 3))`: `b(6)` is solved by peeling
`minFac 6 = 2`, then `b(3) = c(3, 1)`. -/
theorem entwinedHom_X_inr_six (i j : Fin m) :
    F.entwinedHom D hδ (MvPolynomial.X (.inr 6, i, j)) =
      ((F.entwinedHom D hδ).mapMatrix (var (.inl (⟨3, Nat.prime_three⟩, 1))) *
          ((F.entwinedHom D hδ).mapMatrix (var (.inl (⟨2, Nat.prime_two⟩, 1)))).map (· ^ 3) +
        3 • (F.entwinedHom D hδ).mapMatrix (var (.inl (⟨2, Nat.prime_two⟩, 3)))) i j := by
  have hc (p : Nat.Primes) (d : ℕ+) : (F.entwinedHom D hδ).mapMatrix (var (.inl (p, d))) =
      Matrix.of fun i j ↦ F.structureCoeff D hδ (p : ℕ).toPNat' d i j := by
    ext i j
    simp only [entwinedHom, var, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply,
      MvPolynomial.eval₂Hom_X']
  erw [hc, hc, hc]
  conv_lhs => simp only [entwinedHom, MvPolynomial.eval₂Hom_X']
  rw [PNat.val_ofNat, peelRec_six]
  · exact (dif_pos (by norm_num)).trans (Subtype.ext ((Nat.minFac_eq_two_iff 6).2 (by norm_num)))
  · exact (dif_pos (by norm_num)).trans (Subtype.ext Nat.prime_three.minFac_eq)

end InfiniteDimFormalGroup

namespace MvFormalGroup

open MvPowerSeries OnePrimeEntwinedRing MvFormalGroup.Sanity

/-- `G_{p<}` is the law over `L(p<) ⊗ ℤ_(p)` whose image over `L(p<) ⊗ ℚ` has logarithm `g_{p<}`:
`g_{p<}(G(X, Y)) = g_{p<}(X) + g_{p<}(Y)`, once one exists (the functional equation lemma). -/
theorem onePrimeEntwined_spec (ord : ℕ ≃ Nat.Primes) (m : ℕ)
    (h : ∃ G : MvFormalGroup (OnePrimeEntwinedRing ord m (Int.LocalizationAtPrime (ord 0))) m,
      ∀ i, (matrixSeries (matA ord) i).subst
          (fun j ↦ (G.toFun j).map (MvPolynomial.map (Int.LocalizationAtPrime.toRat (ord 0)))) =
        (matrixSeries (matA ord) i).subst (fun j ↦ (X (0, j) : MvPowerSeries (Fin 2 × Fin m) _)) +
          (matrixSeries (matA ord) i).subst
            (fun j ↦ (X (1, j) : MvPowerSeries (Fin 2 × Fin m) _))) :
    ∀ i, (matrixSeries (matA ord) i).subst (fun j ↦ ((onePrimeEntwined ord m).toFun j).map
          (MvPolynomial.map (Int.LocalizationAtPrime.toRat (ord 0)))) =
        (matrixSeries (matA ord) i).subst (fun j ↦ (X (0, j) : MvPowerSeries (Fin 2 × Fin m) _)) +
          (matrixSeries (matA ord) i).subst
            (fun j ↦ (X (1, j) : MvPowerSeries (Fin 2 × Fin m) _)) :=
  Classical.epsilon_spec h

/-- Dimension 1, given that a law with logarithm `g_{p<}` exists: the `XY` coefficient of `G_{p<}`,
mapped to `L(p<) ⊗ ℚ`, is `-C(2, 1)`, since `g_{p<} ≡ X + 2⁻¹ C(2, 1) X²` in degree 2 (for every
ordering: `2` is the only prime factor of `2`). -/
theorem coeff_XY_onePrimeEntwined_one (ord : ℕ ≃ Nat.Primes)
    (h : ∃ G : MvFormalGroup (OnePrimeEntwinedRing ord 1 (Int.LocalizationAtPrime (ord 0))) 1,
      ∀ i, (matrixSeries (matA ord) i).subst
          (fun j ↦ (G.toFun j).map (MvPolynomial.map (Int.LocalizationAtPrime.toRat (ord 0)))) =
        (matrixSeries (matA ord) i).subst (fun j ↦ (X (0, j) : MvPowerSeries (Fin 2 × Fin 1) _)) +
          (matrixSeries (matA ord) i).subst
            (fun j ↦ (X (1, j) : MvPowerSeries (Fin 2 × Fin 1) _))) :
    MvPolynomial.map (Int.LocalizationAtPrime.toRat (ord 0))
        (coeff (Finsupp.single (0, 0) 1 + Finsupp.single (1, 0) 1)
          ((onePrimeEntwined ord 1).toFun 0)) =
      -varC (m := 1) ord ℚ ⟨2, Nat.prime_two⟩ 1 0 0 := by
  set F := onePrimeEntwined ord 1
  set φ : OnePrimeEntwinedRing ord 1 (Int.LocalizationAtPrime (ord 0)) →+*
    OnePrimeEntwinedRing ord 1 ℚ := MvPolynomial.map (Int.LocalizationAtPrime.toRat (ord 0))
  set E : Fin 2 × Fin 1 →₀ ℕ := Finsupp.single (0, 0) 1 + Finsupp.single (1, 0) 1
  have hG := constantCoeff_map_toFun φ F
  have hE : E.degree = 2 := by simp only [Fin.isValue, map_add, Finsupp.degree_single,
      Nat.reduceAdd, E]
  have hL : constantCoeff (X (0, 0) + X (1, 0) : MvPowerSeries (Fin 2 × Fin 1)
      (OnePrimeEntwinedRing ord 1 ℚ)) = 0 := by simp only [Fin.isValue, map_add,
          constantCoeff_X, add_zero]
  have hsq : coeff E (((F.toFun 0).map φ) ^ 2) = 2 := by
    rw [pow_two, coeff_mul_eq_of_truncTotal_two (truncTotal_two_map φ F 0)
      (truncTotal_two_map φ F 0) (hG 0) hL hE]
    simp only [add_mul, mul_add, map_add, coeff_X_mul_X]
    simp only [Fin.isValue, add_right_inj, Finsupp.ext_iff, Finsupp.single_apply, Prod.forall,
        Prod.mk.injEq, Fin.forall_fin_one, and_true, Fin.forall_fin_two, one_ne_zero, ↓reduceIte,
        zero_ne_one, and_self, Finsupp.coe_add, Pi.add_apply, add_zero, zero_add, add_left_inj, E]
    norm_num
  have hA2 : matA (m := 1) ord 2 = (2 : ℚ)⁻¹ • varC ord ℚ ⟨2, Nat.prime_two⟩ 1 :=
    OnePrimeEntwinedRing.matA_prime ord ⟨2, Nat.prime_two⟩
  have hs := coeff_subst_toFun_eq_zero φ F _ (onePrimeEntwined_spec ord 1 h 0) 0 0
  rw [coeff_subst (hasSubst_of_constantCoeff_zero hG),
    finsum_eq_sum_of_support_subset (s := {Finsupp.single 0 1, Finsupp.single 0 2}),
    Finset.sum_pair (by simp only [Fin.isValue, ne_eq, Finsupp.unique_single_eq_iff,
        OfNat.one_ne_ofNat, not_false_eq_true])] at hs
  · rw [Finsupp.prod_single_index (by rw [pow_zero]), Finsupp.prod_single_index (by rw [pow_zero]),
      pow_one, hsq, OnePrimeEntwinedRing.coeff_matrixSeries_single _ one_ne_zero,
      OnePrimeEntwinedRing.coeff_matrixSeries_single _ two_ne_zero,
      OnePrimeEntwinedRing.matA_one, hA2, coeff_map] at hs
    have hc : (MvPolynomial.C (2 : ℚ)⁻¹ : OnePrimeEntwinedRing ord 1 ℚ) * 2 = 1 := by
      rw [← map_ofNat MvPolynomial.C 2, ← map_mul, inv_mul_cancel₀ two_ne_zero, map_one]
    simp only [Matrix.one_apply_eq, Matrix.smul_apply, smul_eq_mul, MvPolynomial.smul_eq_C_mul,
      one_mul] at hs
    linear_combination hs - varC (m := 1) ord ℚ ⟨2, Nat.prime_two⟩ 1 0 0 * hc
  · intro d hd
    by_contra hne
    apply hd
    beta_reduce
    obtain ⟨k, hk⟩ : ∃ k, d 0 = k := ⟨_, rfl⟩
    have hd' : d = Finsupp.single 0 k := Finsupp.unique_ext (by simp only [Fin.default_eq_zero,
        Fin.isValue, hk, Finsupp.single_eq_same])
    subst hd'
    rcases Nat.lt_or_ge k 3 with hk3 | hk3
    · interval_cases k
      · rw [Finsupp.single_zero, OnePrimeEntwinedRing.coeff_matrixSeries_zero, zero_smul]
      · simp only [Fin.isValue, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff, Finsupp.unique_single_eq_iff, OfNat.one_ne_ofNat, or_false,
          not_true_eq_false] at hne
      · simp only [Fin.isValue, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Finsupp.unique_single_eq_iff, OfNat.ofNat_ne_one, Set.mem_singleton_iff, or_true,
          not_true_eq_false] at hne
    · rw [coeff_prod_pow_eq_zero _ hG (hE.trans_lt (by rw [Finsupp.degree_single]; omega)),
        smul_zero]

end MvFormalGroup

