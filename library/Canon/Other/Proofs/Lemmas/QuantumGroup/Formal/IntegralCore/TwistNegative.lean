import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.CoreAxioms.RibbonInverse
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.IntegralCore.EvenAntipode
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.IntegralCore.Independence
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.IntegralCore.MixedTwistValues

/-!
# The twist form `T₋` is integral on the lattice of the integral core

The inverse ribbon element is triangular in the monomials `F^(l) K_l C E^(n)`, its coefficient
there being both `(q; q)_l` and `(q; q)_n` times a Laurent polynomial in `v`, as `K ν * S` keeps
the integral and the scaled positive halves. So the square of the product with `√(q; q)_κ` of the
value of `T₋` at the generator of `(m, κ, n)` is a Laurent polynomial times the square of a Gauss
sum, and the value is integral.

See more: Habiro and Lê, unified invariants of homology spheres for simple Lie algebras,
Lemma 6.4 and Theorem 8.11 (f).

## Main results

* `Canon.FormalQuantumGroup.IsStandardData.exists_isTwistFormValue_neg_one`: the values of `T₋`.
* `Canon.FormalQuantumGroup.IsStandardData.twistFormValue_neg_one_generator`: at the generators.
* `Canon.FormalQuantumGroup.IsStandardData.isLaurentTable_twistFormValue_neg_one`: the table on
  the even part of the mixed form.
-/

open PowerSeries

noncomputable section

namespace Canon.FormalQuantumGroup

open scoped LaurentPolynomial
open LaurentPolynomial (T)
open NegativeHalf (halfScale)

variable {I : Type*} [Fintype I] [DecidableEq I] {D : CartanDatum I} {d : I → ℂˣ} {w : List I}

omit [DecidableEq I] [Fintype I] in
/-- The coefficients in `ℤ[v, v⁻¹]` of an element of a span, in a leg. -/
theorem exists_coefficient_of_mem_span {ι : Type*} {b : ι → FormalQuantumGroup D.a d}
    {x : FormalQuantumGroup D.a d}
    (hx : x ∈ Submodule.span ↥formalParameterHom.range (Set.range b)) :
    ∃ c : ι →₀ ℤ[T;T⁻¹], rootLeg D.a d (0 : Fin 1) x =
      Finsupp.linearCombination (PowerSeries ℂ) (fun l ↦ rootLeg D.a d (0 : Fin 1) (b l))
        (c.mapRange parameterHom (map_zero parameterHom)) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨l, rfl⟩ := hx
    exact ⟨Finsupp.single l 1, by simp⟩
  | zero => exact ⟨0, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨c, hc⟩ := hx
    obtain ⟨c', hc'⟩ := hy
    exact ⟨c + c', by rw [Finsupp.mapRange_add (map_add parameterHom), map_add, map_add, hc, hc']⟩
  | smul r x _ hx =>
    obtain ⟨c, hc⟩ := hx
    obtain ⟨_, g, rfl⟩ := r
    refine ⟨g • c, ?_⟩
    change rootLeg D.a d (0 : Fin 1) (formalParameterHom g • x) = _
    rw [rootLeg_smul, hc, show (g • c).mapRange parameterHom (map_zero parameterHom) =
      parameterHom g • c.mapRange parameterHom (map_zero parameterHom) by ext l; simp, map_smul]
    rfl

omit [DecidableEq I] [Fintype I] in
/-- The factor of a root exponent in the series in `t`. -/
theorem parameterHom_halfScale_eq (hd : ∀ i, (d i : ℂ) = D.d i) (m : Fin w.length → ℕ) :
    parameterHom (halfScale D m) = X ^ (2 * ∑ r, m r) *
      (parameterHom (T (squareExponent D m)) *
        HAdic.squareParameter (k := ℂ) (claspFactor d w m)) := by
  change HAdic.squareParameter (k := ℂ) (formalParameterHom (halfScale D m)) = _
  rw [formalParameterHom_halfScale hd, map_mul, map_mul, HAdic.squareParameter_X_pow, mul_assoc]
  rfl

namespace IsStandardData

variable (h : IsStandardData D d w)
include h

omit [Fintype I] [DecidableEq I] in
/-- The factor of a root exponent is not zero. -/
theorem parameterHom_halfScale_ne_zero (m : Fin w.length → ℕ) :
    parameterHom (halfScale D m) ≠ 0 := by
  rw [parameterHom_halfScale_eq h.coe_scaling]
  exact mul_ne_zero (pow_ne_zero _ X_ne_zero) (mul_ne_zero
    ((LaurentPolynomial.isUnit_T _).map parameterHom).ne_zero
    ((isUnit_iff_constantCoeff.2 (isUnit_iff_ne_zero.2
      (constantCoeff_claspFactor_ne_zero (d := d) m))).map _).ne_zero)

/-- The coefficients of `K ν * S` of a divided monomial in the `E`, which exchange the factors of
the two exponents. -/
theorem exists_coefficient_antipode_pbwE (n : Fin w.length → ℕ) :
    ∃ (s : Finset (Fin w.length → ℕ)) (c c' : (Fin w.length → ℕ) → ℤ[T;T⁻¹]),
      (∀ l ∉ s, c l = 0) ∧ (∀ l, halfScale D n * c l = halfScale D l * c' l) ∧
      rootLeg D.a d (0 : Fin 1) (K D.a d (∑ r, n r • D.wordRoot w r) *
          (h.antipode (pbwMonomial D d w 0 0 n)).unop) =
        ∑ l ∈ s, parameterHom (c l) • rootLeg D.a d 0 (pbwMonomial D d w 0 0 l) := by
  classical
  obtain ⟨c, hc⟩ := exists_coefficient_of_mem_span (h.K_mul_antipode_pbwE_mem n)
  obtain ⟨c', hc'⟩ := exists_coefficient_of_mem_span
    (show _ ∈ Submodule.span ↥formalParameterHom.range _ from h.K_mul_antipode_scaled_pbwE_mem n)
  set e := fun l : Fin w.length → ℕ ↦ rootLeg D.a d (0 : Fin 1) (pbwMonomial D d w 0 0 l) with he
  have hli : LinearIndependent (PowerSeries ℂ) e := by
    convert (linearIndependent_rootLeg_evenMonomial h).comp
      (fun l : Fin w.length → ℕ ↦ ((0, 0, l) : PBWIndex w))
      (fun l l' e ↦ congrArg (fun J ↦ J.2.2) e) using 1
    funext l
    rw [Function.comp_apply, evenMonomial_cartan_zero]
  set s := c.support ∪ c'.support
  have hcs : rootLeg D.a d (0 : Fin 1) (K D.a d (∑ r, n r • D.wordRoot w r) *
      (h.antipode (pbwMonomial D d w 0 0 n)).unop) = ∑ l ∈ s, parameterHom (c l) • e l := by
    rw [hc, Finsupp.linearCombination_apply, Finsupp.sum_mapRange_index (by simp)]
    exact Finsupp.sum_of_support_subset c Finset.subset_union_left _ (by simp)
  refine ⟨s, c, c', fun l hl ↦ Finsupp.notMem_support_iff.1 fun hm ↦
    hl (Finset.mem_union_left _ hm), fun l ↦ ?_, hcs⟩
  by_cases hl : l ∈ s
  swap
  · rw [Finset.mem_union, not_or, Finsupp.notMem_support_iff, Finsupp.notMem_support_iff] at hl
    rw [hl.1, hl.2, mul_zero, mul_zero]
  refine parameterHom_injective (sub_eq_zero.1 (linearIndependent_iff'.1 hli s (fun l ↦
    parameterHom (halfScale D n * c l) - parameterHom (halfScale D l * c' l)) ?_ l hl))
  simp only [sub_smul, Finset.sum_sub_distrib, sub_eq_zero]
  rw [map_smul, MulOpposite.unop_smul, mul_smul_comm, rootLeg_smul, hcs,
    Finsupp.linearCombination_apply, Finsupp.sum_mapRange_index (by simp),
    Finsupp.sum_of_support_subset c' Finset.subset_union_right _ (by simp),
    Finset.smul_sum] at hc'
  refine (Eq.trans ?_ hc').trans (Finset.sum_congr rfl fun l _ ↦ ?_)
  · refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [map_mul, mul_smul]
    rfl
  · rw [rootLeg_smul, smul_smul, map_mul, mul_comm]
    rfl

/-- The inverse ribbon element is triangular, the coefficient of `(l, n)` being a multiple of the
factors of `l` and of `n`. -/
theorem exists_triangular_ribbonUnit_inv :
    ∃ C' : (Fin w.length → ℕ) × (Fin w.length → ℕ) → PowerSeries ℂ,
      HasAdicSum (X : PowerSeries ℂ) (fun p ↦
        (C' p * X ^ (∑ r, p.1 r + ∑ r, p.2 r)) • rootLeg D.a d (0 : Fin 1)
          (pbwMonomial D d w p.1 0 0 *
            gaussCartan d D (∑ r, D.wordRoot w r - 2 • ∑ r, p.1 r • D.wordRoot w r)
              (algebraMap ℚ ℂ (1 / 2)) * pbwMonomial D d w 0 0 p.2))
        (↑(ribbonUnit h)⁻¹ : RootPower D.a d 1) ∧
      ∀ p, ∃ a b, halfScale D p.1 * a = halfScale D p.2 * b ∧
        C' p * X ^ (∑ r, p.1 r + ∑ r, p.2 r) = parameterHom (halfScale D p.1 * a) := by
  classical
  choose s c c' hs hcc hsum using h.exists_coefficient_antipode_pbwE
  set P : (Fin w.length → ℕ) × (Fin w.length → ℕ) → ℤ[T;T⁻¹] := fun p ↦
    halfScale D p.1 * (T (-squareExponent D p.1) * c p.1 p.2) with hP
  have hP' : ∀ p, P p = halfScale D p.2 * (T (-squareExponent D p.1) * c' p.1 p.2) := fun p ↦ by
    simp only [hP]
    rw [mul_left_comm, hcc, mul_left_comm]
  have hdvd : ∀ p, (X : PowerSeries ℂ) ^ (∑ r, p.1 r + ∑ r, p.2 r) ∣ parameterHom (P p) := by
    intro p
    rcases le_total (∑ r, p.2 r) (∑ r, p.1 r) with hle | hle
    · simp only [hP]
      rw [map_mul, parameterHom_halfScale_eq h.coe_scaling, mul_assoc]
      exact (pow_dvd_pow _ (by omega)).trans (dvd_mul_right _ _)
    · rw [hP', map_mul, parameterHom_halfScale_eq h.coe_scaling, mul_assoc]
      exact (pow_dvd_pow _ (by omega)).trans (dvd_mul_right _ _)
  choose C' hC' using hdvd
  have hC : ∀ p, C' p * X ^ (∑ r, p.1 r + ∑ r, p.2 r) = parameterHom (P p) := fun p ↦ by
    rw [hC', mul_comm]
  refine ⟨C', ?_, fun p ↦ ⟨_, _, hP' p, hC p⟩⟩
  have hfac : ∀ a l, HAdic.squareParameter (k := ℂ) (claspFactor d w a) * X ^ (2 * ∑ r, a r) *
      parameterHom (c a l) = parameterHom (P (a, l)) := fun a l ↦ by
    have hT : parameterHom (T (squareExponent D a)) * parameterHom (T (-squareExponent D a)) =
        1 := by
      rw [← map_mul, ← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero, map_one]
    simp only [hP]
    rw [map_mul, map_mul, parameterHom_halfScale_eq h.coe_scaling]
    linear_combination (-(HAdic.squareParameter (k := ℂ) (claspFactor d w a) *
      X ^ (2 * ∑ r, a r) * parameterHom (c a l))) * hT
  refine HasAdicSum.of_rows (fun a ↦ ?_) (fun N ↦ ?_) h.hasAdicSum_ribbonUnit_inv
  · refine fun N ↦ ⟨s a, fun s' hs' ↦ ⟨0, ?_⟩⟩
    rw [smul_zero, sub_eq_zero, map_mul (rootLeg D.a d (0 : Fin 1)), hsum]
    set s₀ := HAdic.squareParameter (k := ℂ) (claspFactor d w a) * X ^ (2 * ∑ r, a r) with hs₀
    set G₀ := rootLeg D.a d (0 : Fin 1) (pbwMonomial D d w a 0 0 *
      gaussCartan d D (∑ r, D.wordRoot w r - 2 • ∑ r, a r • D.wordRoot w r)
        (algebraMap ℚ ℂ (1 / 2))) with hG₀
    rw [Finset.mul_sum _ _ G₀, Finset.smul_sum (r := s₀)]
    refine (Finset.sum_congr rfl fun l _ ↦ ?_).trans
      (Finset.sum_subset hs' fun l _ hl ↦ ?_)
    · dsimp only
      rw [hC, mul_smul_comm, smul_smul, hs₀, hfac, hG₀, ← map_mul]
    · dsimp only
      rw [hC, hP]
      simp [hs a l hl]
  · refine ⟨(Finset.range N).biUnion fun j ↦ Finset.univ.piAntidiag j, fun a ha ↦ ?_⟩
    have hN : N ≤ ∑ r, a r := by
      change N ≤ Finset.univ.sum a
      simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_piAntidiag, Finset.mem_univ,
        implies_true, and_true, exists_eq_right'] at ha
      omega
    obtain ⟨q, hq⟩ := Nat.exists_eq_add_of_le hN
    refine ⟨⟨(HAdic.squareParameter (k := ℂ) (claspFactor d w a) * X ^ (q + ∑ r, a r)) • _, by
      rw [smul_smul]
      congr 1
      rw [two_mul, hq]
      ring⟩, fun l ↦ ⟨(C' (a, l) * X ^ (q + ∑ r, l r)) • _, by
      rw [smul_smul]
      dsimp only
      congr 1
      rw [hq]
      ring⟩⟩

/-- The values of `T₋` at the monomials with a power of `K` in the middle. -/
theorem exists_isTwistFormValue_neg_one (m n : Fin w.length → ℕ) :
    ∃ a b : ℤ[T;T⁻¹], halfScale D n * a = halfScale D m * b ∧ ∀ μ : I →₀ ℤ, ∃ z,
      IsTwistFormValue D d w (-1) ((X : PowerSeries ℂ) ^ (∑ r, m r + ∑ r, n r) •
        rootLeg D.a d 0 (pbwMonomial D d w m 0 0 * K D.a d (2 • μ) * pbwMonomial D d w 0 0 n)) z ∧
      parameterHom (halfScale D m) * z = X ^ (∑ r, m r + ∑ r, n r) *
        parameterHom (a * T (2 * (D.halfNorm μ + D.weightPairing
          (D.weightLattice.rootHom (∑ r, n r • D.wordRoot w r) - D.weylVector) μ +
            rhoDegree D w n))) := by
  classical
  obtain ⟨C', hx, hC⟩ := h.exists_triangular_ribbonUnit_inv
  choose e he hdvd heval using fun p : (Fin w.length → ℕ) × (Fin w.length → ℕ) ↦
    exists_gaussCartan_expansion (D := D) h.coe_scaling h.isUnit_det
      (∑ r, D.wordRoot w r - 2 • ∑ r, p.1 r • D.wordRoot w r) (algebraMap ℚ ℂ (1 / 2))
  obtain ⟨a, b, hab, hCa⟩ := hC (n, m)
  set S : ℤ[T;T⁻¹] := T (squareExponent D m + squareExponent D n)
  refine ⟨a * S, b * S, by rw [← mul_assoc, hab, mul_assoc], fun μ ↦ ?_⟩
  obtain ⟨z, hz, hz'⟩ := h.isClaspValue_triangular C' he hdvd hx m n μ (heval (n, m) μ)
  refine ⟨z, ⟨_, _, isRibbonSum_ribbonUnit h, by
    rw [if_neg (by decide)]; exact ⟨Units.inv_mul _, Units.mul_inv _⟩, hz⟩, ?_⟩
  set ν := ∑ r, n r • D.wordRoot w r
  set Q := D.halfNorm μ + D.weightPairing (D.weightLattice.rootHom ν - D.weylVector) μ +
    rhoDegree D w n with hQ
  have hexp : HAdic.squareParameter (k := ℂ)
      ((QuantumGroup.formalExp (rhoDegree D w n : ℂ) : PowerSeries ℂ) *
        (QuantumGroup.formalExp (algebraMap ℚ ℂ (1 / 2) * (D.form μ μ : ℂ) -
          algebraMap ℚ ℂ (1 / 2) * (D.form (∑ r, D.wordRoot w r - 2 • ν) μ : ℂ)) :
            PowerSeries ℂ)) = parameterHom (T (2 * Q)) := by
    rw [parameterHom_T, ← Units.val_mul, ← QuantumGroup.formalExp_add, map_sub,
      LinearMap.sub_apply, map_nsmul, LinearMap.smul_apply, form_sum_wordRoot h,
      ← D.two_mul_halfNorm, hQ, D.weightPairing_sub_left, D.weightPairing_rootHom,
      D.form_comm μ ν]
    congr 3
    push_cast [nsmul_eq_mul]
    norm_num
    ring
  have h2 : (X : PowerSeries ℂ) ^ (2 * ∑ r, m r) * X ^ (2 * ∑ r, n r) =
      X ^ (∑ r, n r + ∑ r, m r) * X ^ (∑ r, m r + ∑ r, n r) := by
    rw [← pow_add, ← pow_add]
    ring_nf
  refine mul_left_cancel₀ (h.parameterHom_halfScale_ne_zero n) ?_
  rw [hexp, map_mul (HAdic.squareParameter (k := ℂ))] at hz'
  have hm := parameterHom_halfScale_eq h.coe_scaling m
  have hn := parameterHom_halfScale_eq h.coe_scaling n
  simp only [S, LaurentPolynomial.T_add, map_mul] at hCa ⊢
  linear_combination (parameterHom (halfScale D m) * z) * hn +
    (X ^ (2 * ∑ r, n r) * parameterHom (T (squareExponent D n)) *
      HAdic.squareParameter (k := ℂ) (claspFactor d w n) * z) * hm +
    (X ^ (2 * ∑ r, m r) * X ^ (2 * ∑ r, n r) * parameterHom (T (squareExponent D m)) *
      parameterHom (T (squareExponent D n))) * hz' +
    (C' (n, m) * parameterHom (T (2 * Q)) * parameterHom (T (squareExponent D m)) *
      parameterHom (T (squareExponent D n))) * h2 +
    (X ^ (∑ r, m r + ∑ r, n r) * parameterHom (T (squareExponent D m)) *
      parameterHom (T (squareExponent D n)) * parameterHom (T (2 * Q))) * hCa

/-- The values of `T₋` at the generators of the lattice are integral and are the scaling factors
times quotients of Laurent polynomials. -/
theorem twistFormValue_neg_one_generator (J : PBWIndex w) {z : PowerSeries ℂ}
    (hz : IsTwistFormValue D d w (-1)
      (pbwScaleRoot D J • rootLeg D.a d (0 : Fin 1) (evenMonomial D d w J)) z) :
    z ∈ rootCyclotomicRing ∧
      ∃ a g, a ≠ 0 ∧ parameterHom a * z = pbwScaleRoot D J * parameterHom g := by
  classical
  obtain ⟨m, κ, n⟩ := J
  obtain ⟨a, b, hab, hval⟩ := h.exists_isTwistFormValue_neg_one m n
  choose v hv hv' using fun f : I → ℕ ↦
    hval (Finsupp.equivFunOnFinite.symm (evenExponent κ f))
  set S : Finset (I → ℕ) := Fintype.piFinset fun i ↦ Finset.range (κ i + 1)
  set c : (I → ℕ) → PowerSeries ℂ := fun f ↦ parameterHom (evenCoefficient D.d κ f)
  set N : ℕ := ∑ r, m r + ∑ r, n r with hN
  set Rm := ∏ r, qFactorialRoot (D.d (w.get r)) (m r) with hRm
  set Rn := ∏ r, qFactorialRoot (D.d (w.get r)) (n r) with hRn
  set Rκ := ∏ i, qFactorialRoot (D.d i) (κ i) with hRκ
  have hRκsq : Rκ ^ 2 = parameterHom (∏ i, qPochhammer (T (2 * D.d i : ℤ)) (κ i)) := by
    rw [hRκ, ← Finset.prod_pow, map_prod]
    exact Finset.prod_congr rfl fun i _ ↦ qFactorialRoot_sq _ _
  have hR : ∀ l : Fin w.length → ℕ, (∏ r, qFactorialRoot (D.d (w.get r)) (l r)) ^ 2 =
      parameterHom (halfScale D l) := fun l ↦ by
    rw [halfScale, map_prod, ← Finset.prod_pow]
    exact Finset.prod_congr rfl fun r _ ↦ qFactorialRoot_sq _ _
  have hcomb := (hz.sum c fun f (_ : f ∈ S) ↦ hv f).smul (Rm * Rn)
  rw [Finset.sum_congr rfl fun f (_ : f ∈ S) ↦ smul_comm (c f) ((X : PowerSeries ℂ) ^ N) _,
    ← Finset.smul_sum, ← parameterHom_smul_rootLeg_evenMonomial h.coe_scaling (m, κ, n),
    ← hRκsq] at hcomb
  have helem : (X ^ N * Rκ) • pbwScaleRoot D (m, κ, n) •
      rootLeg D.a d (0 : Fin 1) (evenMonomial D d w (m, κ, n)) = (Rm * Rn) •
        (X : PowerSeries ℂ) ^ N • Rκ ^ 2 •
          rootLeg D.a d (0 : Fin 1) (evenMonomial D d w (m, κ, n)) := by
    simp only [smul_smul, pbwScaleRoot, hRm, hRn, hRκ]
    congr 1
    ring
  rw [← helem] at hcomb
  have hval' := (hz.smul (X ^ N * Rκ)).unique h.isTopologicalBasis h.isUnit_det hcomb
  set ν := ∑ r, n r • D.wordRoot w r
  set Q : (I → ℤ) → ℤ := fun e ↦ 1 * D.halfNorm (Finsupp.equivFunOnFinite.symm e) +
    D.weightPairing (D.weightLattice.rootHom ν - D.weylVector)
      (Finsupp.equivFunOnFinite.symm e) + rhoDegree D w n with hQ
  set G : ℤ[T;T⁻¹] := ∑ f ∈ S, evenCoefficient D.d κ f * T (2 * Q (evenExponent κ f)) with hG
  have hX : (X : PowerSeries ℂ) ^ N ≠ 0 := pow_ne_zero _ X_ne_zero
  have hsz : Rm * Rn * Rκ * z = parameterHom (halfScale D n * a * G) := by
    refine mul_left_cancel₀ hX ?_
    rw [show X ^ N * (Rm * Rn * Rκ * z) = Rm * Rn * (X ^ N * Rκ * z) by ring, hval',
      ← mul_assoc, show Rm * Rn * (Rm * Rn) = Rn ^ 2 * Rm ^ 2 by ring, hRm, hRn, hR, hR, hG]
    simp only [Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    have e := hv' f
    simp only [hQ, one_mul, map_mul, c] at e ⊢
    linear_combination (parameterHom (halfScale D n) *
      parameterHom (evenCoefficient D.d κ f)) * e
  obtain ⟨g, hg⟩ : (∏ i, qPochhammer (T (2 * D.d i : ℤ)) (κ i)) ∣ G ^ 2 :=
    prod_qPochhammer_dvd_sq_sum_evenCoefficient D (D.isExponent_halfNorm_add 1
      (D.weightLattice.rootHom ν - D.weylVector) (rhoDegree D w n)) κ
  have hRm0 : Rm ≠ 0 := fun e ↦ h.parameterHom_halfScale_ne_zero m (by
    rw [← hR, ← hRm, e, zero_pow two_ne_zero])
  have hRn0 : Rn ≠ 0 := fun e ↦ h.parameterHom_halfScale_ne_zero n (by
    rw [← hR, ← hRn, e, zero_pow two_ne_zero])
  have hRκ0 : Rκ ≠ 0 := by
    refine Finset.prod_ne_zero_iff.2 fun i _ ↦ ?_
    obtain ⟨u, hu⟩ := exists_unit_qFactorialRoot (D.d_pos i).ne' (κ i)
    rw [hu]
    exact mul_ne_zero (pow_ne_zero _ X_ne_zero) u.ne_zero
  refine ⟨mem_of_sq_mem_rootCyclotomicRing ?_, pbwScale D (m, κ, n),
    halfScale D n * a * G, pbwScale_ne_zero D _, ?_⟩
  · have hz2 : z ^ 2 = parameterHom (a * b * g) := by
      refine mul_left_cancel₀ (pow_ne_zero 2 (mul_ne_zero (mul_ne_zero hRm0 hRn0) hRκ0)) ?_
      have hG' : parameterHom (G ^ 2) = parameterHom (∏ i, qPochhammer (T (2 * D.d i : ℤ)) (κ i)) *
          parameterHom g := by rw [hg, map_mul]
      have hab' := congrArg parameterHom hab
      have eRm : Rm ^ 2 = parameterHom (halfScale D m) := hR m
      have eRn : Rn ^ 2 = parameterHom (halfScale D n) := hR n
      rw [← mul_pow, hsz]
      simp only [map_mul, map_pow] at hG' hab' ⊢
      rw [show (Rm * Rn * Rκ) ^ 2 = Rm ^ 2 * Rn ^ 2 * Rκ ^ 2 by ring, eRm, eRn, hRκsq]
      linear_combination ((parameterHom (halfScale D n) * parameterHom a) ^ 2) * hG' +
        (parameterHom (halfScale D n) * parameterHom a * parameterHom g *
          parameterHom (∏ i, qPochhammer (T (2 * D.d i : ℤ)) (κ i))) * hab'
    rw [hz2]
    exact parameterHom_mem _
  · rw [← pbwScaleRoot_sq, ← hsz, pbwScaleRoot]
    ring

/-- The values of `T₋` at the `F^(m) K_m K (2 μ) (q; q)_n E^(n)` are Laurent polynomials in `v`,
read after multiplying by a power of `t` that brings them into the core subalgebra. -/
theorem exists_isTwistFormValue_neg_one_mixed (m n : Fin w.length → ℕ) (μ : I →₀ ℤ) {M : ℕ}
    (hM : ∑ r, m r + ∑ r, n r ≤ M) :
    ∃ g : ℤ[T;T⁻¹], IsTwistFormValue D d w (-1) ((X : PowerSeries ℂ) ^ M •
      parameterHom (halfScale D n) • rootLeg D.a d (0 : Fin 1)
        (pbwMonomial D d w m 0 0 * K D.a d (2 • μ) * pbwMonomial D d w 0 0 n))
      (X ^ M * parameterHom g) := by
  obtain ⟨M', rfl⟩ := Nat.exists_eq_add_of_le hM
  obtain ⟨a, b, hab, hval⟩ := h.exists_isTwistFormValue_neg_one m n
  obtain ⟨z, hz, hz'⟩ := hval μ
  set Q : ℤ[T;T⁻¹] := T (2 * (D.halfNorm μ + D.weightPairing
    (D.weightLattice.rootHom (∑ r, n r • D.wordRoot w r) - D.weylVector) μ + rhoDegree D w n))
  have hb : parameterHom (halfScale D n) * z =
      X ^ (∑ r, m r + ∑ r, n r) * parameterHom (b * Q) := by
    refine mul_left_cancel₀ (h.parameterHom_halfScale_ne_zero m) ?_
    have hab' := congrArg parameterHom hab
    simp only [map_mul] at hab' hz' ⊢
    linear_combination parameterHom (halfScale D n) * hz' +
      (X ^ (∑ r, m r + ∑ r, n r) * parameterHom Q) * hab'
  refine ⟨b * Q, ?_⟩
  have he := hz.smul (X ^ M' * parameterHom (halfScale D n))
  rw [smul_smul, mul_assoc, mul_comm (parameterHom _), ← mul_assoc, ← pow_add, add_comm M',
    mul_smul] at he
  refine Eq.mp (congrArg _ ?_) he
  rw [mul_assoc, hb, ← mul_assoc, ← pow_add, add_comm M']

/-- The values of `T₋` at the monomials of the even part of the mixed form. -/
theorem exists_isTwistFormValue_neg_one_evenMixedMonomial (L : MixedIndex w) :
    ∃ (N : ℕ) (v : ℤ[T;T⁻¹]), IsTwistFormValue D d w (-1)
      ((X : PowerSeries ℂ) ^ N • rootLeg D.a d (0 : Fin 1) (evenMixedMonomial D d w L))
      (X ^ N * parameterHom v) := by
  obtain ⟨v, hv⟩ := h.exists_isTwistFormValue_neg_one_mixed L.1 L.2.2 L.2.1 le_rfl
  refine ⟨∑ r, L.1 r + ∑ r, L.2.2 r, v, ?_⟩
  rw [evenMixedMonomial, mixedMonomial, mul_smul_comm, rootLeg_smul]
  exact hv

/-- The table of `T₋` is Laurent on the even part of the mixed form. -/
theorem isLaurentTable_twistFormValue_neg_one {t : PBWIndex w → PowerSeries ℂ}
    (ht : ∀ K, IsTwistFormValue D d w (-1) (coreTensorBasis D d w h fun _ : Fin 1 ↦ K) (t K)) :
    IsLaurentTable h (evenMixedMonomial D d w) t :=
  h.isLaurentTable_twistFormValue ht h.exists_isTwistFormValue_neg_one_evenMixedMonomial

end IsStandardData

end Canon.FormalQuantumGroup

end
