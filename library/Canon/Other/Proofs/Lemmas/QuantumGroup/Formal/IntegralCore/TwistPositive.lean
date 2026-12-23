import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.IntegralCore.CoreMembership
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.IntegralCore.GaussSums
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.IntegralDual.CartanLattice
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.IntegralDual.ClaspLinearity
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.IntegralDual.EvenOrthogonality
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.TwistTriangular
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.TwistValues

/-!
# The twist form `T₊` is integral on the lattice of the integral core

The twist forms are linear. At the generator of `(m, κ, n)` of the lattice of the even monomials
the value
of `T₊` vanishes for `m ≠ n`, and for `m = n` the square of its product with `√(q; q)_κ` is a power
of `v` times the square of a Gauss sum, so a multiple of `(q; q)_κ`: the value is integral.

See more: Habiro and Lê, unified invariants of homology spheres for simple Lie algebras,
Lemma 6.4.

## Main results

* `Canon.FormalQuantumGroup.IsTwistFormValue.add`, `smul`: linearity.
* `Canon.FormalQuantumGroup.IsStandardData.exists_isTwistFormValue_one_mixed`: and takes values in
  `ℤ[v, v⁻¹]` on the mixed monomials.
-/

open PowerSeries

noncomputable section

namespace Canon.FormalQuantumGroup

open scoped LaurentPolynomial
open LaurentPolynomial (T)
open NegativeHalf (halfScale)

section Linear

variable {I : Type*} [Fintype I] [DecidableEq I] {k : Type*} [Field k] [CharZero k] [Algebra ℚ k]
  {D : CartanDatum I} {d : I → kˣ} {w : List I} {ε : ℤˣ} {y y' : RootPower D.a d 1}
  {z z' : PowerSeries k}

/-- A twist form is additive. -/
theorem IsTwistFormValue.add (hy : IsTwistFormValue D d w ε y z)
    (hy' : IsTwistFormValue D d w ε y' z') : IsTwistFormValue D d w ε (y + y') (z + z') := by
  obtain ⟨r, x, hr, hx, hz⟩ := hy
  obtain ⟨r', x', hr', hx', hz'⟩ := hy'
  obtain rfl := hr.unique hr'
  obtain rfl : x = x' := by
    split_ifs at hx hx' with hε
    · rw [hx, hx']
    · exact left_inv_eq_right_inv hx.1 hx'.2
  exact ⟨r, x, hr, hx, hz.add_right hz'⟩

omit [CharZero k] in
/-- A twist form is homogeneous. -/
theorem IsTwistFormValue.smul (hy : IsTwistFormValue D d w ε y z) (a : PowerSeries k) :
    IsTwistFormValue D d w ε (a • y) (a * z) := by
  obtain ⟨r, x, hr, hx, hz⟩ := hy
  exact ⟨r, x, hr, hx, hz.smul_right a⟩

/-- A twist form at a finite combination. -/
theorem IsTwistFormValue.sum {ι : Type*} {s : Finset ι} (c : ι → PowerSeries k)
    {g : ι → RootPower D.a d 1} {v : ι → PowerSeries k} (hy : IsTwistFormValue D d w ε y z)
    (hg : ∀ i ∈ s, IsTwistFormValue D d w ε (g i) (v i)) :
    IsTwistFormValue D d w ε (∑ i ∈ s, c i • g i) (∑ i ∈ s, c i * v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hy.smul 0
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact ((hg i (Finset.mem_insert_self i s)).smul _).add
      (ih fun j hj ↦ hg j (Finset.mem_insert_of_mem hj))

end Linear

variable {I : Type*} [Fintype I] [DecidableEq I] {D : CartanDatum I} {d : I → ℂˣ} {w : List I}

/-- A series is integral when its product with a square root of a Laurent polynomial is a Laurent
polynomial with square divisible by it. -/
theorem mem_rootCyclotomicRing_of_dvd_sq {R z : PowerSeries ℂ} {P G : ℤ[T;T⁻¹]}
    (hR : R ^ 2 = parameterHom P) (hR0 : R ≠ 0) (hz : R * z = parameterHom G) (hdvd : P ∣ G ^ 2) :
    z ∈ rootCyclotomicRing := by
  obtain ⟨g, hg⟩ := hdvd
  refine mem_of_sq_mem_rootCyclotomicRing ?_
  have h2 : z ^ 2 = parameterHom g := by
    refine mul_left_cancel₀ (pow_ne_zero 2 hR0) ?_
    rw [← mul_pow, hz, hR, ← map_pow, ← map_mul, hg]
  rw [h2]
  exact parameterHom_mem _

/-- An even monomial times the factor of its Cartan exponent, in the `F^(m) K_m K (2 μ) E^(n)`. -/
theorem parameterHom_smul_rootLeg_evenMonomial (hd : ∀ i, (d i : ℂ) = D.d i) (J : PBWIndex w) :
    parameterHom (∏ i, qPochhammer (T (2 * D.d i : ℤ)) (J.2.1 i)) •
        rootLeg D.a d (0 : Fin 1) (evenMonomial D d w J) =
      ∑ f ∈ Fintype.piFinset fun i ↦ Finset.range (J.2.1 i + 1),
        parameterHom (evenCoefficient D.d J.2.1 f) • rootLeg D.a d 0 (pbwMonomial D d w J.1 0 0 *
          K D.a d (2 • Finsupp.equivFunOnFinite.symm (evenExponent J.2.1 f)) *
            pbwMonomial D d w 0 0 J.2.2) := by
  change HAdic.squareParameter (k := ℂ) (formalParameterHom _) • _ = _
  rw [← rootLeg_smul, evenMonomial, ← smul_mul_assoc, ← mul_smul_comm, map_prod,
    prod_pochhammer_smul_evenCartanMonomial hd (fun i ↦ (D.d_pos i).ne'),
    Finset.mul_sum, Finset.sum_mul, map_sum]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  rw [mk_expSeries_diagonal_cartanRow, mul_smul_comm, smul_mul_assoc, rootLeg_smul]
  rfl

omit [DecidableEq I] [Fintype I] in
/-- The square of the root of the factor of a root exponent. -/
theorem prod_qFactorialRoot_mul_self (hd : ∀ i, (d i : ℂ) = D.d i) (m : Fin w.length → ℕ) :
    (∏ r, qFactorialRoot (D.d (w.get r)) (m r)) * ∏ r, qFactorialRoot (D.d (w.get r)) (m r) =
      X ^ (2 * ∑ r, m r) * parameterHom (T (squareExponent D m)) *
        HAdic.squareParameter (k := ℂ) (claspFactor d w m) := by
  rw [← Finset.prod_mul_distrib]
  simp only [← sq, qFactorialRoot_sq, ← map_prod]
  change HAdic.squareParameter (k := ℂ) (formalParameterHom (halfScale D m)) = _
  rw [formalParameterHom_halfScale hd, map_mul, map_mul, HAdic.squareParameter_X_pow]
  rfl

/-- The values of `T₊` at the generators of the lattice are integral and are the scaling factors
times quotients of Laurent polynomials. -/
theorem IsStandardData.twistFormValue_one_generator (h : IsStandardData D d w)
    (J : PBWIndex w) {z : PowerSeries ℂ} (hz : IsTwistFormValue D d w 1
      (pbwScaleRoot D J • rootLeg D.a d (0 : Fin 1) (evenMonomial D d w J)) z) :
    z ∈ rootCyclotomicRing ∧
      ∃ a g, a ≠ 0 ∧ parameterHom a * z = pbwScaleRoot D J * parameterHom g := by
  classical
  obtain ⟨m, κ, n⟩ := J
  choose v hv hv' using fun f : I → ℕ ↦
    h.exists_isTwistFormValue_one m n (Finsupp.equivFunOnFinite.symm (evenExponent κ f))
  set S : Finset (I → ℕ) := Fintype.piFinset fun i ↦ Finset.range (κ i + 1)
  set c : (I → ℕ) → PowerSeries ℂ := fun f ↦ parameterHom (evenCoefficient D.d κ f)
  set N : ℕ := ∑ r, m r + ∑ r, n r with hN
  set Rm := ∏ r, qFactorialRoot (D.d (w.get r)) (m r) with hRm
  set Rn := ∏ r, qFactorialRoot (D.d (w.get r)) (n r) with hRn
  set Rκ := ∏ i, qFactorialRoot (D.d i) (κ i) with hRκ
  have hRκsq : Rκ ^ 2 = parameterHom (∏ i, qPochhammer (T (2 * D.d i : ℤ)) (κ i)) := by
    rw [hRκ, ← Finset.prod_pow, map_prod]
    exact Finset.prod_congr rfl fun i _ ↦ qFactorialRoot_sq _ _
  have hRκ0 : Rκ ≠ 0 := by
    refine Finset.prod_ne_zero_iff.2 fun i _ ↦ ?_
    obtain ⟨u, hu⟩ := exists_unit_qFactorialRoot (D.d_pos i).ne' (κ i)
    rw [hu]
    exact mul_ne_zero (pow_ne_zero _ X_ne_zero) u.ne_zero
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
  have hval := (hz.smul (X ^ N * Rκ)).unique h.isTopologicalBasis h.isUnit_det hcomb
  have hX : (X : PowerSeries ℂ) ^ N ≠ 0 := pow_ne_zero _ X_ne_zero
  by_cases hmn : m = n
  · subst hmn
    set Q : (I → ℤ) → ℤ := fun e ↦ -1 * D.halfNorm (Finsupp.equivFunOnFinite.symm e) +
      D.weightPairing D.weylVector (Finsupp.equivFunOnFinite.symm e) + rhoDegree D w m with hQ
    have hv'' : ∀ f, HAdic.squareParameter (k := ℂ) (claspFactor d w m) * v f =
        parameterHom (T (2 * Q (evenExponent κ f))) := fun f ↦ by
      rw [mul_comm, hv' f, if_pos rfl, parameterHom_T]
      congr 3
      simp only [hQ]
      push_cast
      norm_num
      ring
    set G : ℤ[T;T⁻¹] := T (squareExponent D m) *
      ∑ f ∈ S, evenCoefficient D.d κ f * T (2 * Q (evenExponent κ f)) with hG
    have hRz : Rκ * z = parameterHom G := by
      refine mul_left_cancel₀ hX ?_
      rw [← mul_assoc, hval, prod_qFactorialRoot_mul_self h.coe_scaling, hN, ← two_mul, hG]
      simp only [map_mul, map_sum, ← hv'', c, Finset.mul_sum]
      exact Finset.sum_congr rfl fun f _ ↦ by ring
    refine ⟨mem_rootCyclotomicRing_of_dvd_sq hRκsq hRκ0 hRz (by
      rw [hG, mul_pow]
      exact dvd_mul_of_dvd_right (prod_qPochhammer_dvd_sq_sum_evenCoefficient D
        (D.isExponent_halfNorm_add (-1) D.weylVector (rhoDegree D w m)) κ) _),
      pbwScale D (m, κ, m), (halfScale D m) * G, pbwScale_ne_zero D _, ?_⟩
    have hm : parameterHom (halfScale D m) = Rm * Rm := by
      rw [hRm, halfScale, map_prod, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun r _ ↦ by rw [← sq, qFactorialRoot_sq]
    rw [← pbwScaleRoot_sq, map_mul, hm, pbwScaleRoot]
    linear_combination (Rκ * Rm ^ 4) * hRz
  · have h0 : ∀ f, v f = 0 := fun f ↦ (mul_eq_zero.1 ((hv' f).trans (if_neg hmn))).resolve_right
      ((isUnit_iff_constantCoeff.2 (isUnit_iff_ne_zero.2
        (constantCoeff_claspFactor_ne_zero (d := d) m))).map _).ne_zero
    simp only [h0, mul_zero, Finset.sum_const_zero, mul_eq_zero, hX, hRκ0, false_or] at hval
    rw [hval]
    exact ⟨zero_mem _, 1, 0, one_ne_zero, by simp⟩

/-- The values of `T₊` at the `F^(m) K_m K (2 μ) (q; q)_n E^(n)` are Laurent polynomials in `v`,
read after multiplying by a power of `t` that brings them into the core subalgebra. -/
theorem IsStandardData.exists_isTwistFormValue_one_mixed (h : IsStandardData D d w)
    (m n : Fin w.length → ℕ) (μ : I →₀ ℤ) {M : ℕ} (hM : ∑ r, m r + ∑ r, n r ≤ M) :
    ∃ g : ℤ[T;T⁻¹], IsTwistFormValue D d w 1 ((X : PowerSeries ℂ) ^ M •
      parameterHom (halfScale D n) • rootLeg D.a d (0 : Fin 1)
        (pbwMonomial D d w m 0 0 * K D.a d (2 • μ) * pbwMonomial D d w 0 0 n))
      (X ^ M * parameterHom g) := by
  obtain ⟨M', rfl⟩ := Nat.exists_eq_add_of_le hM
  obtain ⟨z, hz, hz'⟩ := h.exists_isTwistFormValue_one m n μ
  have he := hz.smul (X ^ M' * parameterHom (halfScale D n))
  rw [smul_smul, mul_assoc, mul_comm (parameterHom _), ← mul_assoc, ← pow_add, add_comm M',
    mul_smul] at he
  by_cases hmn : m = n
  · subst hmn
    rw [if_pos rfl] at hz'
    refine ⟨T (squareExponent D m) * T (2 * (rhoDegree D w m +
      (D.weightPairing D.weylVector μ - D.halfNorm μ))), ?_⟩
    refine Eq.mp (congrArg _ ?_) he
    rw [show parameterHom (halfScale D m) = HAdic.squareParameter (k := ℂ)
        (formalParameterHom (halfScale D m)) from rfl, formalParameterHom_halfScale h.coe_scaling,
      map_mul (HAdic.squareParameter (k := ℂ)), map_mul (HAdic.squareParameter (k := ℂ)),
      HAdic.squareParameter_X_pow, show HAdic.squareParameter (k := ℂ)
        (formalParameterHom (T (squareExponent D m))) = parameterHom (T (squareExponent D m)) from
        rfl]
    rw [map_mul parameterHom, parameterHom_T (2 * _)]
    rw [show (((2 * (rhoDegree D w m + (D.weightPairing D.weylVector μ - D.halfNorm μ)) : ℤ)) : ℂ) *
        algebraMap ℚ ℂ (1 / 2) =
        ((rhoDegree D w m + (D.weightPairing D.weylVector μ - D.halfNorm μ) : ℤ) : ℂ) by
      push_cast; norm_num; ring, ← hz']
    ring
  · refine ⟨0, ?_⟩
    rw [if_neg hmn] at hz'
    rw [(mul_eq_zero.1 hz').resolve_right ((isUnit_iff_constantCoeff.2 (isUnit_iff_ne_zero.2
      (constantCoeff_claspFactor_ne_zero (d := d) m))).map _).ne_zero, mul_zero] at he
    simpa using he

end Canon.FormalQuantumGroup

end
