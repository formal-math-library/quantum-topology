import Canon.Other.Proofs.Lemmas.QuantumInvariant.SimpleLie.CentralWeight.CartanSeries
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# The Gauss functional on the Cartan part

The Gauss functional `e^y ↦ q ^ (-ε (y | y) / 2)` extends from the weight functions to all series
in `t` with polynomial coefficients in `Y i = t d_i λ_i`: it is `exp (Q + t L)` at the origin,
where `Q = -ε / 2 ∑ (α_i | α_j) ∂_i ∂_j` and `L = -∑ d_i ∂_i` act on the polynomials. In
particular it is integral, so continuous.

## Main definitions

* `Canon.CartanDatum.gaussSeries`: the extended functional.

## Main statements

* `Canon.CartanDatum.gaussSeries_cartanSeries`: it extends the Gauss functional.
* `Canon.CartanDatum.X_pow_dvd_gaussValue`: continuity of the Gauss functional.
-/

noncomputable section

open PowerSeries

namespace Canon.CartanDatum

open FormalQuantumGroup

variable {I : Type*} [Fintype I] (D : CartanDatum I) (k : Type*) [CommRing k] [Algebra ℚ k]

/-- The operator `Q + t L` on polynomials with series as coefficients. -/
def gaussOperator (ε : ℤˣ) :
    Module.End (PowerSeries k) (MvPolynomial I (PowerSeries k)) :=
  (∑ i, ∑ j, C (-algebraMap ℚ k (1 / 2) * (((ε : ℤ) * D.dot i j : ℤ) : k)) •
      ((MvPolynomial.pderiv i).toLinearMap ∘ₗ (MvPolynomial.pderiv j).toLinearMap)) +
    ∑ i, (X * C (-(D.d i : k))) • (MvPolynomial.pderiv i).toLinearMap

variable {k} in
/-- The `n`-th term of the exponential of the operator at the origin. -/
def gaussTerm (ε : ℤˣ) (n : ℕ) : MvPolynomial I k →ₗ[k] PowerSeries k where
  toFun P := C (algebraMap ℚ k ((n.factorial : ℚ)⁻¹)) * MvPolynomial.constantCoeff
    ((D.gaussOperator k ε ^ n) (MvPolynomial.map (C : k →+* PowerSeries k) P))
  map_add' P Q := by simp [mul_add]
  map_smul' c P := by
    rw [MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.map_C, ← MvPolynomial.smul_eq_C_mul,
      map_smul, MvPolynomial.constantCoeff_smul, RingHom.id_apply, PowerSeries.smul_eq_C_mul,
      smul_eq_mul]
    ring

/-- The functional on polynomials: the exponential of the operator at the origin. -/
def gaussPoly (ε : ℤˣ) : MvPolynomial I k →ₗ[k] PowerSeries k :=
  (MvPolynomial.basisMonomials I k).constr k fun κ ↦
    ∑ n ∈ Finset.range (κ.degree + 1), D.gaussTerm ε n (MvPolynomial.monomial κ 1)

variable {k}

/-- The extended Gauss functional on series with polynomial coefficients. -/
def gaussSeries (ε : ℤˣ) (F : PowerSeries (MvPolynomial I k)) : PowerSeries k :=
  PowerSeries.mk fun N ↦
    ∑ p ∈ Finset.HasAntidiagonal.antidiagonal N, coeff p.2 (D.gaussPoly k ε (coeff p.1 F))

variable {D}

/-- The functional on a homogeneous polynomial needs only the terms up to its degree. -/
theorem gaussPoly_of_isHomogeneous (ε : ℤˣ) {P : MvPolynomial I k} {p : ℕ}
    (hP : P.IsHomogeneous p) :
    D.gaussPoly k ε P = ∑ n ∈ Finset.range (p + 1), D.gaussTerm ε n P := by
  rw [MvPolynomial.as_sum P, map_sum]
  simp only [map_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun κ hκ ↦ ?_
  have hdeg : κ.degree = p := by
    rw [← hP (MvPolynomial.mem_support_iff.1 hκ), Finsupp.degree_eq_weight_one]
    rfl
  conv_lhs =>
    rw [show MvPolynomial.monomial κ (P.coeff κ) =
      P.coeff κ • MvPolynomial.monomial κ (1 : k) by simp [MvPolynomial.smul_monomial]]
  rw [map_smul, gaussPoly, ← hdeg,
    show MvPolynomial.monomial κ (1 : k) = MvPolynomial.basisMonomials I k κ by simp,
    Module.Basis.constr_basis]
  simp only [Finset.smul_sum, ← map_smul, smul_eq_mul, mul_one]

/-- The functional is additive. -/
theorem gaussSeries_add (ε : ℤˣ) (F G : PowerSeries (MvPolynomial I k)) :
    D.gaussSeries ε (F + G) = D.gaussSeries ε F + D.gaussSeries ε G := by
  ext N; simp [gaussSeries, Finset.sum_add_distrib]

/-- The functional commutes with series of scalars. -/
theorem gaussSeries_map_C_mul (ε : ℤˣ) (u : PowerSeries k)
    (F : PowerSeries (MvPolynomial I k)) :
    D.gaussSeries ε (PowerSeries.map MvPolynomial.C u * F) = u * D.gaussSeries ε F := by
  ext N
  simp only [gaussSeries, coeff_mk, coeff_mul, coeff_map, map_sum, ← MvPolynomial.smul_eq_C_mul,
    map_smul, smul_eq_mul, Finset.mul_sum, Finset.sum_sigma']
  refine Finset.sum_nbij'
    (fun ⟨⟨_, m⟩, ⟨a, b⟩⟩ ↦ ⟨(a, b + m), (b, m)⟩) (fun ⟨⟨a, _⟩, ⟨b, m⟩⟩ ↦ ⟨(a + b, m), (a, b)⟩)
    ?_ ?_ ?_ ?_ ?_ <;> aesop (add simp [add_assoc])

/-- The operator at a power of a linear polynomial. -/
theorem gaussOperator_pow_linear (ε : ℤˣ) (y : I →₀ ℤ) (p : ℕ) :
    D.gaussOperator k ε (MvPolynomial.map (C : k →+* PowerSeries k) (cartanLinear k y ^ p)) =
      (C ((p : k) * ((p - 1 : ℕ) : k) *
          -((ε : ℤ) : k) * (D.halfNorm y : k))) •
        MvPolynomial.map C (cartanLinear k y ^ (p - 2)) +
      (X * C ((p : k) * -(D.weightPairing D.weylVector y : k))) •
        MvPolynomial.map C (cartanLinear k y ^ (p - 1)) := by
  classical
  have hd : ∀ (i : I) (m : ℕ), MvPolynomial.pderiv i (cartanLinear k y ^ m) =
      ((m : k) * (y i : k)) • cartanLinear k y ^ (m - 1) := by
    intro i m
    rw [Derivation.leibniz_pow,
      show MvPolynomial.pderiv i (cartanLinear k y) = MvPolynomial.C (y i : k) by
        simp [cartanLinear, MvPolynomial.pderiv_X, Pi.single_apply, MvPolynomial.smul_eq_C_mul],
      nsmul_eq_mul, MvPolynomial.smul_eq_C_mul, map_mul, map_natCast, smul_eq_mul]
    ring
  have h2 : (2 : k) * (D.halfNorm y : k) =
      ∑ i, ∑ j, (D.dot i j : k) * ((y i : k) * (y j : k)) := by
    have h := congrArg (fun z : ℤ ↦ (z : k)) (D.two_mul_halfNorm y)
    simp only [Int.cast_mul, Int.cast_ofNat] at h
    rw [h, form, Finsupp.linearCombination_apply, Finsupp.sum_fintype _ _ (by simp)]
    simp only [LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      Finsupp.linearCombination_apply, Int.cast_sum, Int.cast_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finsupp.sum_fintype _ _ (by simp), Int.cast_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by push_cast; ring
  have e2 : (D.weightPairing D.weylVector y : k) = ∑ i, (D.d i : k) * (y i : k) := by
    rw [weightPairing, Finsupp.linearCombination_apply, Finsupp.sum_fintype _ _ (by simp),
      Int.cast_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [weylVector]; ring
  have half2 : algebraMap ℚ k (1 / 2) * 2 = 1 := by
    rw [← map_ofNat (algebraMap ℚ k) 2, ← map_mul]; norm_num
  simp only [gaussOperator, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply,
    LinearMap.comp_apply, Derivation.coeFn_coe,
    MvPolynomial.pderiv_map, hd, Derivation.map_smul, smul_smul]
  simp only [MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.map_C, ← mul_assoc, ← Finset.sum_mul]
  simp only [← map_mul, ← map_sum, mul_assoc, ← Finset.mul_sum, Nat.sub_sub]
  congr 4
  · calc _ = -algebraMap ℚ k (1 / 2) * ((ε : ℤ) : k) * ((p : k) * ((p - 1 : ℕ) : k)) *
          ∑ i, ∑ j, (D.dot i j : k) * ((y i : k) * (y j : k)) := by
          simp only [Finset.mul_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by push_cast; ring
      _ = _ := by
          rw [← h2]
          linear_combination
            -((p : k) * ((p - 1 : ℕ) : k) * ((ε : ℤ) : k) * (D.halfNorm y : k)) * half2
  · rw [e2, mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact congrArg C (Finset.sum_congr rfl fun i _ ↦ by ring)

/-- The terms at a power of a linear polynomial are the coefficients of `(a x ^ 2 + t b x) ^ n`. -/
theorem constantCoeff_gaussOperator_pow (ε : ℤˣ) (y : I →₀ ℤ) (n p : ℕ) :
    MvPolynomial.constantCoeff ((D.gaussOperator k ε ^ n)
        (MvPolynomial.map (C : k →+* PowerSeries k) (cartanLinear k y ^ p))) =
      C (p.factorial : k) *
        ((Polynomial.C (C (-((ε : ℤ) : k) * (D.halfNorm y : k))) * Polynomial.X ^ 2 +
          Polynomial.C (X * C (-(D.weightPairing D.weylVector y : k))) * Polynomial.X) ^ n).coeff
            p := by
  induction n generalizing p with
  | zero =>
    rcases p with _ | p
    · simp
    · simp [cartanLinear, Polynomial.coeff_one, MvPolynomial.smul_eq_C_mul]
  | succ n ih =>
    generalize hT : Polynomial.C (C (-((ε : ℤ) : k) * (D.halfNorm y : k))) * Polynomial.X ^ 2 +
      Polynomial.C (X * C (-(D.weightPairing D.weylVector y : k))) * Polynomial.X = T at ih ⊢
    rw [pow_succ, Module.End.mul_apply, gaussOperator_pow_linear, map_add, map_smul, map_smul,
      map_add, MvPolynomial.constantCoeff_smul, MvPolynomial.constantCoeff_smul, ih, ih,
      pow_succ' T n, ← hT, add_mul, Polynomial.coeff_add,
      mul_assoc (Polynomial.C _) (Polynomial.X ^ 2), mul_assoc (Polynomial.C _) Polynomial.X,
      Polynomial.coeff_C_mul, Polynomial.coeff_C_mul, smul_eq_mul, smul_eq_mul]
    rcases p with _ | _ | p
    · simp
    · simp [Polynomial.coeff_X_pow_mul']
    · rw [Polynomial.coeff_X_pow_mul, Polynomial.coeff_X_mul]
      simp only [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul, map_mul]
      push_cast
      ring

/-- The functional at the series of a weight is the Gauss functional. -/
theorem gaussSeries_expSeries (ε : ℤˣ) (y : I →₀ ℤ) :
    D.gaussSeries ε (expSeries (k := k) (cartanLinear k y)) = HAdic.squareParameter (k := k)
      (QuantumGroup.formalExp
        (-((ε : ℤ) : k) * (D.halfNorm y : k) - (D.weightPairing D.weylVector y : k)) :
        PowerSeries k) := by
  set a : k := -((ε : ℤ) : k) * (D.halfNorm y : k) with ha
  set b : k := -(D.weightPairing D.weylVector y : k) with hb
  set T : Polynomial (PowerSeries k) :=
    Polynomial.C (C a) * Polynomial.X ^ 2 + Polynomial.C (X * C b) * Polynomial.X with hT
  have hfac : ∀ n : ℕ, algebraMap ℚ k ((n.factorial : ℚ)⁻¹) * (n.factorial : k) = 1 := fun n ↦ by
    rw [← map_natCast (algebraMap ℚ k), ← map_mul, inv_mul_cancel₀ (by positivity), map_one]
  have hterm : ∀ p, D.gaussPoly k ε (coeff p (expSeries (k := k) (cartanLinear k y))) =
      ∑ n ∈ Finset.range (p + 1),
        C (algebraMap ℚ k ((n.factorial : ℚ)⁻¹)) * (T ^ n).coeff p := fun p ↦ by
    rw [expSeries, coeff_mk, map_smul, gaussPoly_of_isHomogeneous ε
      (p := p) (by
        simpa [cartanLinear] using (MvPolynomial.IsHomogeneous.pow (n := p)
          (MvPolynomial.IsHomogeneous.sum _ _ 1 fun i _ ↦ by
            rw [MvPolynomial.smul_eq_C_mul]
            exact MvPolynomial.IsHomogeneous.C_mul (MvPolynomial.isHomogeneous_X k i) _))),
      Finset.smul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [gaussTerm, LinearMap.coe_mk, AddHom.coe_mk, constantCoeff_gaussOperator_pow, ← hb, ← ha,
      ← hT, PowerSeries.smul_eq_C_mul, mul_left_comm, ← mul_assoc _ (C (p.factorial : k)),
      ← map_mul C _ (p.factorial : k), hfac, map_one, one_mul]
  have hexp : ∀ n, ∑ p ∈ Finset.range (2 * n + 1), (T ^ n).coeff p * (X : PowerSeries k) ^ p =
      C ((a + b) ^ n) * X ^ (2 * n) := by
    intro n
    have h := Polynomial.eval_eq_sum_range' (p := T ^ n) (n := 2 * n + 1) (by
      refine Nat.lt_succ_of_le ((Polynomial.natDegree_pow_le).trans ?_)
      rw [mul_comm 2 n]
      refine Nat.mul_le_mul_left _ ?_
      rw [hT]
      compute_degree) (X : PowerSeries k)
    rw [← h, hT]
    simp only [Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, map_pow, map_add]
    rw [pow_mul, ← mul_pow]
    congr 1
    ring
  have hlow : ∀ n p, p < n → (T ^ n).coeff p = 0 := fun n p hp ↦ by
    rw [show T = (Polynomial.C (C a) * Polynomial.X + Polynomial.C (X * C b)) * Polynomial.X by
      rw [hT]; ring, mul_pow, Polynomial.coeff_mul_X_pow', if_neg (by omega)]
  have hshift : ∀ (u : PowerSeries k) (p N : ℕ),
      coeff N (u * (X : PowerSeries k) ^ p) = if p ≤ N then coeff (N - p) u else 0 := fun u p N ↦
    coeff_mul_X_pow' u p N
  ext N
  rw [gaussSeries, coeff_mk, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  calc ∑ p ∈ Finset.range N.succ,
        coeff (N - p) (D.gaussPoly k ε (coeff p (expSeries (k := k) (cartanLinear k y))))
      = ∑ n ∈ Finset.range N.succ, algebraMap ℚ k ((n.factorial : ℚ)⁻¹) *
          ∑ p ∈ Finset.range (2 * n + 1), coeff N ((T ^ n).coeff p * (X : PowerSeries k) ^ p) := by
        simp only [hterm, map_sum, coeff_C_mul, Finset.mul_sum, hshift, mul_ite, mul_zero]
        rw [Finset.sum_sigma', Finset.sum_sigma']
        refine Finset.sum_bij_ne_zero (fun x _ _ ↦ ⟨x.2, x.1⟩) ?_ (by aesop) ?_ ?_
        · rintro ⟨p, n⟩ h1 h2
          simp only [Finset.mem_sigma, Finset.mem_range] at h1 ⊢
          refine ⟨by omega, ?_⟩
          by_contra h3
          refine h2 ?_
          rw [Polynomial.coeff_eq_zero_of_natDegree_lt, map_zero, mul_zero]
          refine (Polynomial.natDegree_pow_le).trans_lt ?_
          have : T.natDegree ≤ 2 := by rw [hT]; compute_degree
          calc n * T.natDegree ≤ n * 2 := Nat.mul_le_mul_left _ this
            _ < p := by omega
        · rintro ⟨n, p⟩ h1 h2
          simp only [Finset.mem_sigma, Finset.mem_range] at h1
          have hpN : p ≤ N := by
            by_contra h3
            exact h2 (if_neg h3)
          have hnp : n ≤ p := by
            by_contra h3
            refine h2 ?_
            rw [hlow n p (by omega), map_zero, mul_zero, ite_self]
          refine ⟨⟨p, n⟩, by simp; omega, ?_, rfl⟩
          simpa [if_pos hpN] using h2
        · rintro ⟨p, n⟩ h1 _
          simp only [Finset.mem_sigma, Finset.mem_range] at h1
          rw [if_pos (show p ≤ N by omega)]
    _ = coeff N (HAdic.squareParameter (k := k) (QuantumGroup.formalExp
          (a - (D.weightPairing D.weylVector y : k)) : PowerSeries k)) := by
        rw [show a - (D.weightPairing D.weylVector y : k) = a + b from sub_eq_add_neg _ _]
        simp only [← map_sum, hexp, coeff_C_mul_X_pow, HAdic.coeff_squareParameter]
        rcases N.even_or_odd' with ⟨m, rfl | rfl⟩
        · rw [if_pos (even_two_mul m), Nat.mul_div_cancel_left m two_pos,
            Finset.sum_eq_single m]
          · simp [QuantumGroup.formalExp, coeff_rescale, mul_comm]
          · exact fun n _ hn ↦ by rw [if_neg (by omega), mul_zero]
          · simp; omega
        · rw [if_neg (by simp), Finset.sum_eq_zero fun n _ ↦ by rw [if_neg (by omega), mul_zero]]

/-- **The extended functional extends the Gauss functional.** -/
theorem gaussSeries_cartanSeries (ε : ℤˣ) (f : AddMonoidAlgebra (PowerSeries k) (I →₀ ℤ)) :
    D.gaussSeries ε (D.cartanSeries k f) = D.gaussValue (rootParameter k) ε f := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => ext N; simp [gaussSeries]
  | add f g hf hg => rw [map_add, map_add, gaussSeries_add, hf, hg]
  | single y c =>
    rw [cartanSeries_single, gaussSeries_map_C_mul, gaussSeries_map_C_mul, gaussSeries_expSeries,
      gaussValue_single]
    congr 1
    rw [show -((ε : ℤ) : k) * (D.halfNorm y : k) - (D.weightPairing D.weylVector y : k) =
        ((-(ε : ℤ) * D.halfNorm y - D.weightPairing D.weylVector y : ℤ) : k) by push_cast; ring,
      ← rootParameter_zpow, ← Units.val_mul, ← zpow_add, add_sub_cancel]

/-- The extended functional is continuous. -/
theorem X_pow_dvd_gaussSeries (ε : ℤˣ) {M : ℕ} {F : PowerSeries (MvPolynomial I k)}
    (hF : (X : PowerSeries (MvPolynomial I k)) ^ M ∣ F) :
    (X : PowerSeries k) ^ M ∣ D.gaussSeries ε F := by
  obtain ⟨G, rfl⟩ := hF
  rw [show (X : PowerSeries (MvPolynomial I k)) ^ M =
      PowerSeries.map MvPolynomial.C (X ^ M : PowerSeries k) by simp, gaussSeries_map_C_mul]
  exact dvd_mul_right _ _

/-- **Continuity of the Gauss functional**: it takes a weight function whose series in the Cartan
part is divisible by `t ^ M` to a series divisible by `t ^ M`. -/
theorem X_pow_dvd_gaussValue (ε : ℤˣ) {M : ℕ} {f : AddMonoidAlgebra (PowerSeries k) (I →₀ ℤ)}
    (hf : (X : PowerSeries (MvPolynomial I k)) ^ M ∣ D.cartanSeries k f) :
    (X : PowerSeries k) ^ M ∣ D.gaussValue (rootParameter k) ε f :=
  gaussSeries_cartanSeries (D := D) ε f ▸ X_pow_dvd_gaussSeries ε hf

end Canon.CartanDatum

end
