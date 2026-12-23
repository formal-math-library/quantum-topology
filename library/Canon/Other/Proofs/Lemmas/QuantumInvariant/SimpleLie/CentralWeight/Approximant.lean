import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.CoreUniqueness
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.IntegralCore.BraidedExpansion
import Canon.Other.Proofs.Lemmas.QuantumInvariant.SimpleLie.CentralWeight.CartanBinomial
import Canon.Other.Proofs.Lemmas.QuantumInvariant.SimpleLie.CentralWeight.CartanPart
import Canon.Other.Proofs.Lemmas.QuantumInvariant.SimpleLie.TwistValueAtRoot
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Approximants of a completed Cartan part

Let a series of the Cartan part take at the dominant weights the values of the sum over `k` of
finite combinations of the binomials of the Cartan elements, whose coefficients are divisible by
`(q; q)_k` and by the scaling factor `(q; q)_κ` of their exponents. Then it is the limit of
elements of `R[Y]` over the Habiro ring in `v`, converging for the ideals of the products over the
simple roots: in each exponent the quotients of the coefficients converge in the Habiro ring, and
the large exponents give multiples of long products. This replaces Lemma 8.27 of Habiro and Lê.

## Main statements

* `Canon.FormalQuantumGroup.eq_zero_of_forall_cartanEval_eq_zero`: the values determine a series.
* `Canon.CartanDatum.exists_approximant`: the approximants.
-/

noncomputable section

open AddMonoidAlgebra Filter
open scoped LaurentPolynomial
open LaurentPolynomial (T)

namespace Canon.FormalQuantumGroup

variable {I : Type*}

/-- The coefficients of a polynomial in rescaled variables are the values of its homogeneous
components. -/
theorem coeff_aeval_C_mul_X {k : Type*} [CommRing k] (μ : I → k) (P : MvPolynomial I k) (e : ℕ) :
    PowerSeries.coeff e (MvPolynomial.aeval (fun i ↦ PowerSeries.C (μ i) * PowerSeries.X) P) =
      MvPolynomial.eval μ (MvPolynomial.homogeneousComponent e P) := by
  classical
  induction P using MvPolynomial.induction_on' with
  | add P Q hP hQ => simp only [map_add, hP, hQ]
  | monomial s r =>
    have h : (s.prod fun i n ↦ (PowerSeries.C (μ i) * PowerSeries.X : PowerSeries k) ^ n) =
        PowerSeries.C (s.prod fun i n ↦ μ i ^ n) * PowerSeries.X ^ s.degree := by
      simp [Finsupp.prod, Finsupp.degree_apply, mul_pow, Finset.prod_mul_distrib,
        Finset.prod_pow_eq_pow_sum]
    rw [MvPolynomial.aeval_monomial, h, PowerSeries.algebraMap_eq, ← mul_assoc, ← map_mul,
      PowerSeries.coeff_C_mul_X_pow,
      MvPolynomial.homogeneousComponent_of_mem (MvPolynomial.isHomogeneous_monomial r rfl)]
    split_ifs with h1 <;> simp_all [MvPolynomial.eval_monomial]

/-- The values at all points determine a series. -/
theorem eq_zero_of_forall_cartanEval_eq_zero {k : Type*} [Field k] [CharZero k]
    {F : PowerSeries (MvPolynomial I k)} (h : ∀ μ, cartanEval μ F = 0) : F = 0 := by
  classical
  refine PowerSeries.ext fun p ↦ MvPolynomial.ext _ _ fun s ↦ ?_
  rw [map_zero, MvPolynomial.coeff_zero]
  set P := ∑ x ∈ Finset.HasAntidiagonal.antidiagonal (p + s.degree),
    MvPolynomial.homogeneousComponent x.2 (PowerSeries.coeff x.1 F) with hP
  have hP0 : P = 0 := MvPolynomial.funext fun μ ↦ by
    have e := congrArg (PowerSeries.coeff (p + s.degree)) (h μ)
    rw [cartanEval, HAdic.coeff_extend, map_zero] at e
    rw [map_zero, hP, map_sum, ← e]
    exact Finset.sum_congr rfl fun x _ ↦ (coeff_aeval_C_mul_X μ _ _).symm
  have := congrArg (MvPolynomial.coeff s) hP0
  rw [hP, MvPolynomial.coeff_sum, MvPolynomial.coeff_zero,
    Finset.sum_eq_single (p, s.degree)] at this
  · rwa [MvPolynomial.coeff_homogeneousComponent, if_pos rfl] at this
  · intro x hx hne
    rw [MvPolynomial.coeff_homogeneousComponent, if_neg fun e ↦ hne (Prod.ext ?_ e.symm)]
    have := Finset.HasAntidiagonal.mem_antidiagonal.1 hx
    omega
  · simp

/-- Multiples of a power of `t` have values that are multiples of it. -/
theorem X_pow_dvd_cartanEval {k : Type*} [CommRing k] (μ : I → k) {M : ℕ}
    {F : PowerSeries (MvPolynomial I k)}
    (h : (PowerSeries.X : PowerSeries (MvPolynomial I k)) ^ M ∣ F) :
    (PowerSeries.X : PowerSeries k) ^ M ∣ cartanEval μ F := by
  obtain ⟨G, rfl⟩ := h
  rw [map_mul, map_pow, cartanEval, HAdic.extend_X]
  exact Dvd.intro _ rfl

end Canon.FormalQuantumGroup

namespace Canon

/-- A sequence of series whose differences become divisible by all powers of the variable has a
limit. -/
theorem exists_powerSeries_limit {R : Type*} [CommRing R]
    {G : ℕ → PowerSeries R}
    (h : ∀ M, ∀ᶠ n in atTop, (PowerSeries.X : PowerSeries R) ^ M ∣ G (n + 1) - G n) :
    ∃ L, ∀ M, ∀ᶠ n in atTop, (PowerSeries.X : PowerSeries R) ^ M ∣ L - G n := by
  choose n hn using fun p ↦ eventually_atTop.1 (h (p + 1))
  have hconst : ∀ p m, n p ≤ m →
      PowerSeries.coeff p (G m) = PowerSeries.coeff p (G (n p)) := fun p m hm ↦ by
    induction m, hm using Nat.le_induction with
    | base => rfl
    | succ m hm ih =>
      rw [← ih, ← sub_eq_zero, ← map_sub]
      exact PowerSeries.X_pow_dvd_iff.1 (hn p m hm) p p.lt_succ_self
  refine ⟨PowerSeries.mk fun p ↦ PowerSeries.coeff p (G (n p)), fun M ↦ ?_⟩
  refine eventually_atTop.2 ⟨(Finset.range M).sup n, fun m hm ↦ ?_⟩
  refine PowerSeries.X_pow_dvd_iff.2 fun p hp ↦ ?_
  rw [map_sub, PowerSeries.coeff_mk, sub_eq_zero]
  exact (hconst p m ((Finset.le_sup (Finset.mem_range.2 hp)).trans hm)).symm

namespace CartanDatum

open FormalQuantumGroup HabiroRing

variable {I : Type*} [Fintype I] {D : CartanDatum I}

/-- The scaling factors divide `(q; q)_k` for large `k`, with any `(q; q)_N` to spare. -/
theorem exists_forall_mul_binomialScale_dvd (N : ℕ) (κ : I → ℕ) :
    ∃ m, ∀ k, m ≤ k →
      qPochhammer (T 2 : ℤ[T;T⁻¹]) N * D.binomialScale κ ∣ qPochhammer (T 2) k := by
  classical
  obtain ⟨m, hm⟩ := exists_forall_prod_dvd_qPochhammer (T 2 : ℤ[T;T⁻¹])
    ((Finset.range N).disjSum (Finset.univ.sigma fun i ↦ Finset.range (κ i)))
    (Sum.elim (fun j ↦ j + 1) fun x ↦ D.d x.1 * (x.2 + 1)) (by
      rintro (j | x) -
      exacts [j.succ_pos, Nat.mul_pos (D.d_pos _) x.2.succ_pos])
  refine ⟨m, fun k hk ↦ dvd_trans (dvd_of_eq ?_) (hm k hk)⟩
  rw [Finset.prod_disjSum, Finset.prod_sigma]
  simp [qPochhammer, binomialScale, pow_mul, LaurentPolynomial.T_pow, mul_comm (2 : ℤ)]

/-- A scaling factor is not zero. -/
theorem binomialScale_ne_zero (κ : I → ℕ) : D.binomialScale κ ≠ 0 := by
  intro h
  obtain ⟨m, hm⟩ := exists_forall_mul_binomialScale_dvd (D := D) 0 κ
  have h' := hm m le_rfl
  rw [h, mul_zero, zero_dvd_iff] at h'
  exact qPochhammer_T_two_ne_zero m h'

/-- The quotient by the scaling factor of the coefficients of the terms of large index is
divisible by every `(q; q)_N`. -/
theorem eventually_dvd_of_eq_mul {a b : ℕ → ℤ[T;T⁻¹]} (κ : I → ℕ)
    (ha : ∀ k, qPochhammer (T 2) k ∣ a k) (hb : ∀ k, a k = D.binomialScale κ * b k) (N : ℕ) :
    ∀ᶠ k in atTop, qPochhammer (T 2 : ℤ[T;T⁻¹]) N ∣ b k := by
  obtain ⟨m, hm⟩ := exists_forall_mul_binomialScale_dvd (D := D) N κ
  refine eventually_atTop.2 ⟨m, fun k hk ↦ ?_⟩
  refine (mul_dvd_mul_iff_right (binomialScale_ne_zero (D := D) κ)).1 ?_
  rw [mul_comm (b k), ← hb]
  exact (hm k hk).trans (ha k)

/-- Sums of quotients that become divisible by every `(q; q)_N` converge in the Habiro ring. -/
theorem exists_seriesValue_eq_limit {b : ℕ → ℤ[T;T⁻¹]}
    (hb : ∀ N, ∀ᶠ k in atTop, qPochhammer (T 2 : ℤ[T;T⁻¹]) N ∣ b k) :
    ∃ L : HabiroRing ℤ, ∀ M, ∀ᶠ n in atTop, (PowerSeries.X : PowerSeries ℂ) ^ M ∣
      seriesValue (constantCoeff_parameterHom_T 1) L -
        ∑ k ∈ Finset.range n, parameterHom (b k) := by
  obtain ⟨L, hL⟩ := exists_forall_eventually_dvd_sub (R := ℤ) one_pos
    (a := fun n ↦ ∑ k ∈ Finset.range n, mapLaurent (b k)) fun N ↦ (hb N).mono fun k hk ↦ by
      rw [Finset.sum_range_succ, add_sub_cancel_left]
      refine dvd_trans ?_ (map_dvd mapLaurent hk)
      rw [map_qPochhammer, show mapLaurent (T 2) = HabiroRing.q ℤ ^ 2 by
        simp [mapLaurent, zpow_ofNat]]
      exact qPochhammer_dvd_qPochhammer_pow _ 2 N
  refine ⟨L, fun M ↦ (hL M).mono fun n hn ↦ ?_⟩
  have h := map_dvd (seriesValue (constantCoeff_parameterHom_T 1)) hn
  rw [map_sub, map_sum, map_qPochhammer, map_pow, seriesValue_q, pow_one] at h
  simp only [FormalQuantumGroup.seriesValue_mapLaurent] at h
  refine dvd_trans ?_ h
  rw [qPochhammer, ← Finset.card_range M, ← Finset.prod_const, Finset.card_range]
  exact Finset.prod_dvd_prod_of_dvd _ _ fun i _ ↦
    PowerSeries.X_dvd_iff.2 (by simp [constantCoeff_parameterHom_T])

/-- The exponents below `n`. -/
abbrev exponentBox [DecidableEq I] (n : ℕ) : Finset (I → ℕ) :=
  Fintype.piFinset fun _ ↦ Finset.range n

open FormalQuantumGroup in
/-- **Approximants of a completed Cartan part**: `F` takes at the dominant weights the values of
the sum over `k` of the combinations `a k` of the binomials. -/
theorem exists_approximant {v : (HabiroRing ℤ)ˣ} (hv : (v : HabiroRing ℤ) = HabiroRing.q ℤ)
    {a : ℕ → (I → ℕ) →₀ ℤ[T;T⁻¹]} (h1 : ∀ k κ, qPochhammer (T 2) k ∣ a k κ)
    (h2 : ∀ k κ, D.binomialScale κ ∣ a k κ) {F : PowerSeries (MvPolynomial I ℂ)}
    (hF : ∀ l : I → ℤ, 0 ≤ l → HasAdicSum (PowerSeries.X : PowerSeries ℂ)
      (fun k ↦ (a k).sum fun κ c ↦ parameterHom c *
        ∏ i, HAdic.squareParameter (k := ℂ) (evenBinomialValue (D.d i) (κ i) (l i)))
      (cartanEval (fun i ↦ ((D.d i * l i : ℤ) : ℂ)) F)) :
    ∃ g : ℕ → AddMonoidAlgebra (HabiroRing ℤ) (I →₀ ℤ),
      (∀ M, ∀ᶠ n in atTop, g (n + 1) - g n ∈ D.rootPochhammerIdeal (v ^ 2) M) ∧
      (∀ M, ∀ᶠ n in atTop, (PowerSeries.X : PowerSeries (MvPolynomial I ℂ)) ^ M ∣
        F - D.cartanSeries ℂ
          (mapRingHom (I →₀ ℤ) (seriesValue (constantCoeff_parameterHom_T 1)) (g n))) ∧
      ∀ x M, ∀ᶠ n in atTop, (PowerSeries.X : PowerSeries ℂ) ^ M ∣
        cartanEval (fun i ↦ ((D.d i * (x - D.weylVector) i : ℤ) : ℂ)) F -
          D.weightValue (rootParameter ℂ) x
            (mapRingHom (I →₀ ℤ) (seriesValue (constantCoeff_parameterHom_T 1)) (g n)) := by
  classical
  set ψ : HabiroRing ℤ →+* PowerSeries ℂ := seriesValue (constantCoeff_parameterHom_T 1)
  choose b hb using h2
  choose L hL using fun κ ↦ exists_seriesValue_eq_limit
    (eventually_dvd_of_eq_mul κ (fun k ↦ h1 k κ) fun k ↦ hb k κ)
  let g : ℕ → AddMonoidAlgebra (HabiroRing ℤ) (I →₀ ℤ) := fun n ↦
    ∑ κ ∈ exponentBox n, single 0 (L κ) * D.binomialWeightProd (v ^ 2) κ
  have hg : ∀ M, ∀ᶠ n in atTop, g (n + 1) - g n ∈ D.rootPochhammerIdeal (v ^ 2) M := fun M ↦ by
    refine eventually_atTop.2 ⟨2 * M, fun n hn ↦ ?_⟩
    have hsub : exponentBox (I := I) n ⊆ exponentBox (n + 1) :=
      Fintype.piFinset_subset _ _ fun _ ↦ Finset.range_mono n.le_succ
    rw [← Finset.sum_sdiff_eq_sub hsub]
    refine Ideal.sum_mem _ fun κ hκ ↦ Ideal.mul_mem_left _ _ ?_
    simp only [Finset.mem_sdiff, Fintype.mem_piFinset, Finset.mem_range, not_forall, not_lt] at hκ
    obtain ⟨i, hi⟩ := hκ.2
    exact binomialWeightProd_mem_rootPochhammerIdeal (hn.trans hi)
  let G : ℕ → PowerSeries (MvPolynomial I ℂ) := fun n ↦
    D.cartanSeries ℂ (mapRingHom (I →₀ ℤ) ψ (g n))
  have hsq := map_seriesValue_sq hv
  have hG : ∀ M, ∀ᶠ n in atTop,
      (PowerSeries.X : PowerSeries (MvPolynomial I ℂ)) ^ M ∣ G (n + 1) - G n := fun M ↦
    (hg M).mono fun n hn ↦ by
      simp only [G, ← map_sub]
      refine X_pow_dvd_cartanSeries_of_mem_rootPochhammerIdeal ?_
      rw [← hsq]
      refine (Ideal.map_le_iff_le_comap (f := mapRingHom (I →₀ ℤ) ψ)
        (K := D.rootPochhammerIdeal (Units.map (ψ : HabiroRing ℤ →* PowerSeries ℂ) (v ^ 2)) M)).1
        ?_ hn
      rw [rootPochhammerIdeal, Ideal.map_span, Ideal.span_le]
      rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
      refine Ideal.subset_span ⟨i, ?_⟩
      simp [CartanDatum.rootPochhammer, map_prod, ← map_pow]
  obtain ⟨F', hF'⟩ := exists_powerSeries_limit hG
  suffices hFF : F' = F by
    subst hFF
    refine ⟨g, hg, hF', fun x M ↦ (hF' M).mono fun n hn ↦ ?_⟩
    have h := X_pow_dvd_cartanEval (fun i ↦ ((D.d i * (x - D.weylVector) i : ℤ) : ℂ)) hn
    rwa [map_sub, cartanEval_cartanSeries, sub_add_cancel] at h
  refine sub_eq_zero.1 (eq_zero_of_forall_cartanEval_eq_zero fun μ ↦ ?_)
  rw [map_sub, sub_eq_zero]
  refine cartanEval_eq_of_forall_le D 0 (fun l hl ↦ sub_eq_zero.1 ?_) μ
  set w : (I → ℕ) → PowerSeries ℂ := fun κ ↦
    ∏ i, HAdic.squareParameter (k := ℂ) (evenBinomialValue (D.d i) (κ i) (l i)) with hw
  -- the binomials outside a box vanish at the weight
  obtain ⟨n₀, hn₀⟩ : ∃ n₀, ∀ i, 2 * (l i).natAbs + 2 ≤ n₀ :=
    ⟨Finset.univ.sup fun i ↦ 2 * (l i).natAbs + 2,
      fun i ↦ Finset.le_sup (f := fun i ↦ 2 * (l i).natAbs + 2) (Finset.mem_univ i)⟩
  have hzero : ∀ κ : I → ℕ, κ ∉ exponentBox n₀ → w κ = 0 := fun κ hκ ↦ by
    simp only [Fintype.mem_piFinset, Finset.mem_range, not_forall, not_lt] at hκ
    obtain ⟨i, hi⟩ := hκ
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    rw [evenBinomialValue_eq_zero_of_lt (D.d_pos i).ne' (by have := hn₀ i; omega), map_zero]
  have hval : ∀ n, n₀ ≤ n → cartanEval (fun i ↦ ((D.d i * l i : ℤ) : ℂ)) (G n) =
      ∑ κ ∈ exponentBox n₀, ψ (L κ) * (parameterHom (D.binomialScale κ) * w κ) := fun n hn ↦ by
    rw [cartanEval_cartanSeries, map_sum, map_sum, Finset.sum_subset
      (Fintype.piFinset_subset (fun _ : I ↦ Finset.range n₀) (fun _ ↦ Finset.range n)
        fun _ ↦ Finset.range_mono hn) fun κ _ hκ ↦ by rw [hzero κ hκ, mul_zero, mul_zero]]
    refine Finset.sum_congr rfl fun κ _ ↦ ?_
    rw [map_mul, map_mul, mapRingHom_binomialWeightProd, hsq, weightValue_binomialWeightProd]
    simp [hw]
  have hsum : ∀ k, ((a k).sum fun κ c ↦ parameterHom c * w κ) =
      ∑ κ ∈ exponentBox n₀, parameterHom (b k κ) * (parameterHom (D.binomialScale κ) * w κ) :=
    fun k ↦ by
    rw [Finsupp.sum, Finset.sum_subset (Finset.subset_union_left (s₂ := exponentBox n₀))
        fun κ _ hκ ↦ by rw [Finsupp.notMem_support_iff.1 hκ, map_zero, zero_mul],
      ← Finset.sum_subset (Finset.subset_union_right (s₁ := (a k).support))
        fun κ _ hκ ↦ by rw [hzero κ hκ, mul_zero]]
    exact Finset.sum_congr rfl fun κ _ ↦ by rw [hb k κ, map_mul]; ring
  refine series_eq_zero _ fun M ↦ ?_
  obtain ⟨s, hs⟩ := hF l hl M
  obtain ⟨n, hnM, hn, hns, hnL⟩ := ((hF' M).and ((eventually_ge_atTop n₀).and
    ((eventually_ge_atTop (s.sup id + 1)).and
      ((eventually_all_finset (exponentBox n₀)).2 fun κ _ ↦ hL κ M)))).exists
  obtain ⟨y, hy⟩ := hs (Finset.range n) fun i hi ↦
    Finset.mem_range.2 ((Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)).trans_le hns)
  have h3 : (PowerSeries.X : PowerSeries ℂ) ^ M ∣ cartanEval (fun i ↦ ((D.d i * l i : ℤ) : ℂ)) F -
      ∑ k ∈ Finset.range n, (a k).sum fun κ c ↦ parameterHom c * w κ :=
    ⟨y, by simpa [hw] using hy⟩
  have h4 : (PowerSeries.X : PowerSeries ℂ) ^ M ∣
      cartanEval (fun i ↦ ((D.d i * l i : ℤ) : ℂ)) (G n) -
        ∑ k ∈ Finset.range n, (a k).sum fun κ c ↦ parameterHom c * w κ := by
    rw [hval n hn, Finset.sum_congr rfl fun k _ ↦ hsum k, Finset.sum_comm,
      ← Finset.sum_sub_distrib]
    refine Finset.dvd_sum fun κ hκ ↦ ?_
    rw [← Finset.sum_mul, ← sub_mul]
    exact (hnL κ hκ).mul_right _
  have h5 := X_pow_dvd_cartanEval (fun i ↦ ((D.d i * l i : ℤ) : ℂ)) hnM
  rw [map_sub] at h5
  obtain ⟨z, hz⟩ := dvd_sub (dvd_add h5 h4) h3
  refine ⟨z, ?_⟩
  rw [smul_eq_mul, ← hz]
  ring

end CartanDatum

end Canon

end
