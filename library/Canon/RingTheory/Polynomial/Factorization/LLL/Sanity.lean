import Canon.RingTheory.Polynomial.Factorization.LLL

noncomputable section

open Polynomial UniqueFactorizationMonoid

namespace PolynomialLLLSanity

/-- `X - 1` reduces to `X - 1` modulo any `n`. -/
lemma map_X_sub_one {n : ℕ} : (X - C 1 : ℤ[X]).map (Int.castRingHom (ZMod n)) = X - C 1 := by
  simp only [Polynomial.map_sub, Polynomial.map_X, map_one, Polynomial.map_one]

/-- `X² - 1` reduces to `X² - 1` modulo any `n`. -/
lemma map_X_sq_sub_one {n : ℕ} :
    (X ^ 2 - C 1 : ℤ[X]).map (Int.castRingHom (ZMod n)) = X ^ 2 - C 1 := by
  simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, map_one, Polynomial.map_one]

/-- `X + 2 ≡ X - 1 (mod 3)`. -/
lemma map_X_add_two : (X + C 2 : ℤ[X]).map (Int.castRingHom (ZMod 3)) = X - C 1 := by
  have h : (Int.castRingHom (ZMod 3)) 2 = -1 := by rw [eq_intCast]; decide
  rw [Polynomial.map_add, Polynomial.map_X, Polynomial.map_C, h, C_neg, ← sub_eq_add_neg]

/-- `X - 1` divides `X² - 1` over any commutative ring. -/
lemma X_sub_one_dvd {R : Type*} [CommRing R] : (X - C 1 : R[X]) ∣ X ^ 2 - C 1 := by
  rw [dvd_iff_isRoot]; simp

/-- `(X - 1)²` does not divide `X² - 1` in `𝔽₃[X]`. -/
lemma not_sq_dvd : ¬ (X - C 1 : (ZMod 3)[X]) ^ 2 ∣ X ^ 2 - C 1 := by
  intro hd
  have e : (X ^ 2 - C 1 : (ZMod 3)[X]) = (X - C 1) * (X + C 1) := by rw [C_1]; ring
  rw [e, pow_two] at hd
  have h2 : IsRoot (X + C 1 : (ZMod 3)[X]) 1 :=
    dvd_iff_isRoot.1 ((mul_dvd_mul_iff_left (X_sub_C_ne_zero 1)).1 hd)
  have h4 : eval 1 (X + C 1 : (ZMod 3)[X]) = 0 := h2
  rw [eval_add, eval_X, eval_C] at h4
  exact absurd h4 (by decide)

/-- The length may be computed over any range `[0, N)` containing the support.
Catalogue: nt-def-length-euclidean-norm-of-a-polynomial. -/
lemma l2Norm_eq_sum_range (f : ℤ[X]) {N : ℕ} (hN : f.natDegree < N) :
    f.l2Norm = √(∑ i ∈ Finset.range N, ‖f.coeff i‖ ^ 2) := by
  rw [l2Norm, Finset.sum_subset (supp_subset_range hN)]
  intro i _ hi
  rw [notMem_support_iff.1 hi]; simp

/-- `‖3 + 4X‖ = 5`.
Catalogue: nt-def-length-euclidean-norm-of-a-polynomial. -/
theorem l2Norm_three_add_four_X : (C 3 + C 4 * X : ℤ[X]).l2Norm = 5 := by
  have hd : (C 3 + C 4 * X : ℤ[X]).natDegree < 2 := by
    have := natDegree_add_le (C 3 : ℤ[X]) (C 4 * X)
    have h2 := natDegree_C_mul_X (4 : ℤ) (by norm_num)
    simp only [natDegree_C, h2] at this
    omega
  have hs : ∑ i ∈ Finset.range 2, ‖(C 3 + C 4 * X : ℤ[X]).coeff i‖ ^ 2 = (5 : ℝ) ^ 2 := by
    norm_num [Finset.sum_range_succ, coeff_X, Int.norm_eq_abs]
  rw [l2Norm_eq_sum_range _ hd, hs, Real.sqrt_sq (by norm_num)]

/-- Every monomial `Xⁿ` has length `1` (no weighting by the exponent).
Catalogue: nt-def-length-euclidean-norm-of-a-polynomial. -/
theorem l2Norm_X_pow (n : ℕ) : (X ^ n : ℤ[X]).l2Norm = 1 := by
  simp [l2Norm]

/-- Degenerate case: `‖0‖ = 0`.
Catalogue: nt-def-length-euclidean-norm-of-a-polynomial. -/
theorem l2Norm_zero : (0 : ℤ[X]).l2Norm = 0 := by
  simp [l2Norm]

/-- `‖X‖ = 1`. -/
lemma l2Norm_X : (X : ℤ[X]).l2Norm = 1 := by simpa using l2Norm_X_pow 1

/-- `h = X - 1` is admissible for `f = X² - 1`, `p = 3`, `k = 2`.
Catalogue: nt-def-hensel-lift-of-an-irreducible-factor-mod-p-k. -/
theorem isAdmissibleLift_X_sub_one : IsAdmissibleLift (X ^ 2 - C 1) 3 2 (X - C 1) := by
  refine ⟨monic_X_sub_C 1, ?_, ?_, ?_⟩
  · rw [map_X_sq_sub_one, map_X_sub_one]; exact X_sub_one_dvd
  · rw [map_X_sub_one]; exact irreducible_X_sub_C 1
  · rw [map_X_sq_sub_one, map_X_sub_one]; exact not_sq_dvd

/-- Non-instance, (2.4): `X - 1` is not admissible for `(X - 1)²`.
Catalogue: nt-def-hensel-lift-of-an-irreducible-factor-mod-p-k. -/
theorem not_isAdmissibleLift_sq : ¬ IsAdmissibleLift ((X - C 1) ^ 2) 3 1 (X - C 1) :=
  fun H ↦ H.2.2.2 ⟨1, by rw [Polynomial.map_pow, mul_one]⟩

/-- Non-instance, (2.2) is mod `pᵏ`, not mod `p`: `X - 1` divides `X² + 2` mod `3` but not mod `9`.
Catalogue: nt-def-hensel-lift-of-an-irreducible-factor-mod-p-k. -/
theorem not_isAdmissibleLift_X_sq_add_two : ¬ IsAdmissibleLift (X ^ 2 + C 2) 3 2 (X - C 1) := by
  rintro ⟨-, hdvd, -, -⟩
  rw [map_X_sub_one, dvd_iff_isRoot] at hdvd
  simp only [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, eq_intCast,
    Int.cast_ofNat] at hdvd
  simp at hdvd; revert hdvd; decide

/-- Test (`l = n`, `f` not monic): `X + 2` is admissible for `f = 2X + 1`, `p = 3`, `k = 1`; there
`(h mod p) = 2⁻¹ (f mod p)`, so `f` need not be monic when `deg h = deg f`.
Catalogue: nt-def-hensel-lift-of-an-irreducible-factor-mod-p-k. -/
theorem isAdmissibleLift_two_X_add_one : IsAdmissibleLift (C 2 * X + C 1) 3 1 (X + C 2) := by
  have hf : (C 2 * X + C 1 : ℤ[X]).map (Int.castRingHom (ZMod 3)) = C 2 * (X - C 1) := by
    have h2 : (Int.castRingHom (ZMod 3)) 2 = 2 := by rw [eq_intCast]; rfl
    have h1 : (Int.castRingHom (ZMod 3)) 1 = 1 := map_one _
    rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_X, Polynomial.map_C,
      Polynomial.map_C, h2, h1, mul_sub, ← C_mul]
    congr 1
    rw [show (2 * 1 : ZMod 3) = -1 by decide, C_neg, neg_neg]
  have hu : IsUnit (C 2 : (ZMod 3)[X]) := isUnit_C.2 (by decide)
  refine ⟨monic_X_add_C 2, ?_, ?_, ?_⟩
  · show (X + C 2 : ℤ[X]).map (Int.castRingHom (ZMod 3)) ∣
      (C 2 * X + C 1 : ℤ[X]).map (Int.castRingHom (ZMod 3))
    rw [map_X_add_two, hf]; exact dvd_mul_left _ _
  · rw [map_X_add_two]; exact irreducible_X_sub_C 1
  · rw [map_X_add_two, hf, hu.dvd_mul_left, pow_two]
    intro hd
    have := natDegree_le_of_dvd hd (X_sub_C_ne_zero 1)
    rw [natDegree_mul (X_sub_C_ne_zero 1) (X_sub_C_ne_zero 1), natDegree_X_sub_C] at this
    omega

/-- For `h = X + 1`, `p = 2`, `k = 1`, `m = 1` the basis (2.6) is `(2, 0), (1, 1)`, in the
source's order (`pᵏ Xⁱ` first).
Catalogue: nt-con-lattice-of-degree-m-polynomials-divisible-by-h-mod-p-k. -/
theorem factorLatticeBasis_X_add_one :
    factorLatticeBasis 2 1 (X + C 1) 1 = ![!₂[2, 0], !₂[1, 1]] := by
  have hd : (X + 1 : ℤ[X]).natDegree = 1 := by simpa using natDegree_X_add_C (1 : ℤ)
  funext i; ext j
  fin_cases i <;> fin_cases j <;> simp [factorLatticeBasis, toEuclidean, hd, coeff_one]

/-- Non-instance: `(1) ∉ L` for `h = X + 1`, `p = 2`, `k = 1`, `m = 0` (the degree bound matters:
`X + 1` itself truncates to `(1)`).
Catalogue: nt-con-lattice-of-degree-m-polynomials-divisible-by-h-mod-p-k. -/
theorem not_mem_factorLattice :
    (!₂[1] : EuclideanSpace ℝ (Fin 1)) ∉ factorLattice 2 1 (X + C 1) 0 := by
  have : Fact (Nat.Prime (2 ^ 1)) := ⟨by rw [pow_one]; exact Nat.prime_two⟩
  intro hx
  obtain ⟨g, hmem, hg⟩ := Submodule.mem_map.1 hx
  obtain ⟨hdeg, hdvd⟩ := Submodule.mem_inf.1 hmem
  have h0 : g.coeff 0 = 1 := by
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) hg
    simpa [toEuclidean] using this
  have hg0 : g.degree ≤ 0 := by simpa using mem_degreeLE.1 hdeg
  have hg1 : g = 1 := by rw [eq_C_of_degree_le_zero hg0, h0, C_1]
  rw [Submodule.mem_comap, Submodule.restrictScalars_mem, Ideal.mem_span_singleton, hg1] at hdvd
  have hdvd' := (hdvd : (X + C 1 : ℤ[X]).map (Int.castRingHom (ZMod (2 ^ 1))) ∣
    (1 : ℤ[X]).map (Int.castRingHom (ZMod (2 ^ 1))))
  have hu : IsUnit (X + C 1 : (ZMod (2 ^ 1))[X]) := isUnit_of_dvd_one (by simpa using hdvd')
  have := natDegree_eq_zero_of_isUnit hu
  rw [natDegree_X_add_C] at this
  exact one_ne_zero this

/-- The bound `B` of (3.1) for `f = X`, `p = 2`, `k = 1`, `h = X`, `m = 1` is `2`. -/
lemma bound_X : (((2 : ℕ) : ℝ) ^ (1 * (X : ℤ[X]).natDegree) / (X : ℤ[X]).l2Norm ^ 1) ^
    (1 / ((X : ℤ[X]).natDegree : ℝ)) = 2 := by
  simp [l2Norm_X]

/-- `(0, 1) ∈ ℝ²`, the coefficient vector of `X`. -/
def v01 : EuclideanSpace ℝ (Fin (1 + 1)) := !₂[0, 1]

/-- `(2, 0) ∈ ℝ²`, the coefficient vector of `2`. -/
def v20 : EuclideanSpace ℝ (Fin (1 + 1)) := !₂[2, 0]

/-- `(3, 0) ∈ ℝ²`, the coefficient vector of `3`. -/
def v30 : EuclideanSpace ℝ (Fin (1 + 1)) := !₂[3, 0]

/-- `|(0, 1)| = 1`. -/
lemma norm_v01 : ‖v01‖ = 1 := by
  rw [v01, EuclideanSpace.norm_eq, Real.sqrt_eq_iff_mul_self_eq_of_pos one_pos]
  norm_num [Fin.sum_univ_succ]

/-- `|(2, 0)| = 2`. -/
lemma norm_v20 : ‖v20‖ = 2 := by
  rw [v20, EuclideanSpace.norm_eq, Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)]
  norm_num [Fin.sum_univ_succ]

/-- `|(3, 0)| = 3`. -/
lemma norm_v30 : ‖v30‖ = 3 := by
  rw [v30, EuclideanSpace.norm_eq, Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)]
  norm_num [Fin.sum_univ_succ]

/-- The polynomial of `(0, 1)` is `X`. -/
lemma ofEuclidean_v01 : ofEuclidean v01 = X := by
  simp [ofEuclidean, v01, Fin.sum_univ_succ]

/-- `f = X`, `p = 2`, `k = 1`, `h = X`, `m = 1`, so `B = 2`; on the basis `X, 3`
(`|b₁| = 1 < B < |b₂| = 3`) the output is `h₀ = gcd(b₁) = X` (`t = 1`).
Catalogue: nt-con-algorithm-3-1-deciding-deg-h-0-m-and-computing-h-0. -/
theorem shortVectorGcd_eq_some : LLL.shortVectorGcd X 2 1 X ![v01, v30] = some X := by
  rw [LLL.shortVectorGcd]
  simp only [bound_X, Matrix.cons_val_zero, norm_v01]
  rw [if_neg (by norm_num)]
  congr 1
  have key : ∀ s : Finset (Fin (1 + 1)), 0 ∈ s → 1 ∉ s →
      s.gcd (fun j ↦ ofEuclidean ((![v01, v30] : Fin (1 + 1) → _) j)) = X := by
    intro s h0 h1
    have hs : s = {0} := by ext j; fin_cases j <;> simp [h0, h1]
    rw [hs, Finset.gcd_singleton]
    simp only [Matrix.cons_val_zero, ofEuclidean_v01]
    exact monic_X.normalize_eq_self
  apply key <;> norm_num [Fin.exists_fin_succ, norm_v01, norm_v30]

/-- With `|b₁| = 3 > B = 2` the algorithm stops with `deg h₀ > m` (`none`).
Catalogue: nt-con-algorithm-3-1-deciding-deg-h-0-m-and-computing-h-0. -/
theorem shortVectorGcd_eq_none : LLL.shortVectorGcd X 2 1 X ![v30, v01] = none := by
  rw [LLL.shortVectorGcd]
  simp only [bound_X, Matrix.cons_val_zero, norm_v30]
  rw [if_pos (by norm_num)]

/-- Boundary `|b₁| = B`: with `|b₁| = |(2, 0)| = B = 2` the algorithm stops with `deg h₀ > m`
(`none`); Prop. 2.7 needs `|b| < B` strictly.
Catalogue: nt-con-algorithm-3-1-deciding-deg-h-0-m-and-computing-h-0. -/
theorem shortVectorGcd_eq_none_of_norm_eq : LLL.shortVectorGcd X 2 1 X ![v20, v01] = none := by
  rw [LLL.shortVectorGcd]
  simp only [bound_X, Matrix.cons_val_zero, norm_v20]
  rw [if_pos le_rfl]

/-- Test (boundary case `l = n`): for `f = X² + 1`, `h = X² + 4`, `p = 3`, (3.3) returns `f`.
Catalogue: nt-con-algorithm-3-3-determining-h-0-from-a-factor-of-f-mod-p. -/
theorem findFactor_of_natDegree_eq :
    LLL.findFactor (X ^ 2 + C 1) 3 (X ^ 2 + C 4) = Part.some (X ^ 2 + C 1) := by
  have h : (X ^ 2 + C 4 : ℤ[X]).natDegree = (X ^ 2 + C 1 : ℤ[X]).natDegree := by
    rw [natDegree_X_pow_add_C, natDegree_X_pow_add_C]
  rw [LLL.findFactor, if_pos h]

/-- The degrees tried by (3.3) for `n = 7`, `l = 3`: `u = 1`, so `m = ⌊6/2⌋ = 3`, then `n - 1 = 6`.
Catalogue: nt-con-algorithm-3-3-determining-h-0-from-a-factor-of-f-mod-p. -/
theorem degreeSchedule_seven_three : LLL.degreeSchedule 7 3 = [3, 6] := by
  decide

/-- The bound (2.14) for `f = X`, `m = 1`: `2^{1/2} · C(2, 1)^{1/2} · ‖X‖² = 2`.
Catalogue: nt-con-algorithm-3-3-determining-h-0-from-a-factor-of-f-mod-p. -/
theorem liftingBound_X : LLL.liftingBound X 1 = 2 := by
  have h : (2 : ℝ) ^ ((1 : ℝ) / 2) * (2 : ℝ) ^ ((1 : ℝ) / 2) = 2 := by
    rw [← Real.rpow_add (by norm_num)]; norm_num
  simpa [LLL.liftingBound, l2Norm_X] using h

/-- The Hensel lift of `X - 1` for `f = X² - 1`, `p = 3`, `k = 1` is its reduced representative
`X + 2`, not `X - 1` itself nor the other factor `X + 1`.
Catalogue: nt-con-algorithm-3-3-determining-h-0-from-a-factor-of-f-mod-p. -/
theorem henselLift_X_sub_one : LLL.henselLift (X ^ 2 - C 1) 3 1 (X - C 1) = X + C 2 := by
  have hP1 : IsAdmissibleLift (X ^ 2 - C 1) 3 1 (X + C 2) := by
    refine ⟨monic_X_add_C 2, ?_, ?_, ?_⟩
    · show (X + C 2 : ℤ[X]).map (Int.castRingHom (ZMod 3)) ∣
        (X ^ 2 - C 1 : ℤ[X]).map (Int.castRingHom (ZMod 3))
      rw [map_X_add_two, map_X_sq_sub_one]; exact X_sub_one_dvd
    · rw [map_X_add_two]; exact irreducible_X_sub_C 1
    · rw [map_X_add_two, map_X_sq_sub_one]; exact not_sq_dvd
  have hP2 : (X + C 2 : ℤ[X]).map (Int.castRingHom (ZMod 3)) =
      (X - C 1 : ℤ[X]).map (Int.castRingHom (ZMod 3)) := by rw [map_X_add_two, map_X_sub_one]
  have hP3 : ∀ i, 0 ≤ (X + C 2 : ℤ[X]).coeff i ∧ (X + C 2 : ℤ[X]).coeff i < ((3 : ℕ) : ℤ) ^ 1 := by
    intro i; rcases i with _ | _ | i <;> simp [coeff_X]
  unfold LLL.henselLift
  split_ifs with H
  · obtain ⟨-, hmap, hcoeff⟩ := H.choose_spec
    ext i
    have h1 := congrArg (fun q ↦ q.coeff i) (hmap.trans hP2.symm)
    simp only [coeff_map, Int.coe_castRingHom] at h1
    have h2 := (ZMod.intCast_eq_intCast_iff' _ _ 3).1 h1
    have hg := hcoeff i
    have hh := hP3 i
    simp only [pow_one] at hg hh
    omega
  · exact absurd ⟨X + C 2, hP1, hP2, hP3⟩ H

/-- The main loop of (3.5) at any prime `p` factors `X` as `[X]` in one round.
Catalogue: nt-con-lll-polynomial-factorization-algorithm. -/
theorem factorModP_X (p : ℕ) [hp : Fact p.Prime] :
    LLL.factorModP X p = Part.some [(X : ℤ[X])] := by
  have : Fact (1 < p) := ⟨hp.out.one_lt⟩
  have hn : normalize (X : (ZMod p)[X]) = X := monic_X.normalize_eq_self
  have hfac : (normalizedFactors (X : (ZMod p)[X])).toList = [(X : (ZMod p)[X])] := by
    rw [normalizedFactors_irreducible irreducible_X, hn, Multiset.toList_singleton]
  have hlift : LLL.liftZMod (X : (ZMod p)[X]) = X := by
    rw [LLL.liftZMod, sum_X_index (by simp)]
    simp [ZMod.val_one]
  simp [LLL.factorModP, hfac, LLL.factorStep, hlift, LLL.findFactor]

/-- (3.5) factors `f = X` as `[X]` (`R(X, 1) = 1`, any prime works).
Catalogue: nt-con-lll-polynomial-factorization-algorithm. -/
theorem factor_X : LLL.factor X = Part.some [(X : ℤ[X])] := by
  have hR : resultant (X : ℤ[X]) (derivative X) = 1 := by
    rw [derivative_X, ← C_1, resultant_C_right]; simp
  have hR0 : resultant (X : ℤ[X]) (derivative X) ≠ 0 := by rw [hR]; exact one_ne_zero
  have H : ∃ p : ℕ, p.Prime ∧ ¬ (p : ℤ) ∣ resultant X (derivative X) :=
    ⟨2, Nat.prime_two, by rw [hR]; norm_num⟩
  rw [LLL.factor, if_neg hR0, LLL.factorSquarefree, dif_pos H]
  exact @factorModP_X (Nat.find H) ⟨(Nat.find_spec H).1⟩

/-- Degenerate case: the unit `1` has the empty factorization.
Catalogue: nt-con-lll-polynomial-factorization-algorithm. -/
theorem factor_one : LLL.factor 1 = Part.some [] := by
  have hR : resultant (1 : ℤ[X]) (derivative 1) = 1 := by
    rw [derivative_one, ← C_0, ← C_1, resultant_C_right]; simp
  have hR0 : resultant (1 : ℤ[X]) (derivative 1) ≠ 0 := by rw [hR]; exact one_ne_zero
  have H : ∃ p : ℕ, p.Prime ∧ ¬ (p : ℤ) ∣ resultant 1 (derivative 1) :=
    ⟨2, Nat.prime_two, by rw [hR]; norm_num⟩
  rw [LLL.factor, if_neg hR0, LLL.factorSquarefree, dif_pos H]
  simp [LLL.factorModP]

/-- `ℤ¹ → ℝ²` sends `1` to `(1, c α')`; here `c = 10`, `α' = 1/3`.
Catalogue: nt-con-integer-relation-detection-via-lattice-reduction. -/
theorem embedding_one : IntegerRelation.embedding 10 ![(1 / 3 : ℚ)] ![1] = !₂[1, 10 / 3] := by
  ext j; fin_cases j <;> norm_num [IntegerRelation.embedding, Fin.snoc]

/-- The LLL algorithm returns a one-vector family unchanged. -/
lemma reduce_fin_one {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (δ : ℝ)
    (b : Fin 1 → E) : _root_.LLL.reduce δ b = Part.some b := by
  rw [Part.eq_some_iff, _root_.LLL.reduce]; exact PFun.fix_stop (by simp)

/-- Degenerate case `n = 1`: the only relation candidate is `m₁ = 1`.
Catalogue: nt-con-integer-relation-detection-via-lattice-reduction. -/
theorem find_one : IntegerRelation.find 10 ![(1 / 3 : ℚ)] = Part.some ![1] := by
  rw [IntegerRelation.find, reduce_fin_one, Part.map_some]
  congr 1; funext i; fin_cases i
  simp [IntegerRelation.embedding]

end PolynomialLLLSanity
