import Canon.Other.Proofs.QuantumInvariant.CyclicExpansion
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Uniqueness of the polynomial of a cyclic expansion

When `p` is a power of two, a primitive `2p`-th root `a` satisfies `a ^ p = -1`, and the powers
below `p` are independent as functions of the root. Reducing a cyclic expansion to these powers
shows that its profile term is itself small in the coefficients, so that the Laurent polynomial
is unique.
-/

noncomputable section

open scoped LaurentPolynomial

namespace Canon.CyclicExpansion

/-- A primitive root of order `2p` has `p`-th power `-1`. -/
theorem pow_eq_neg_one {p : ℕ} (hp : p ≠ 0) {a : ℂˣ} (ha : IsPrimitiveRoot a (2 * p)) :
    (a : ℂ) ^ p = -1 :=
  (IsPrimitiveRoot.coe_units_iff.2 ha |>.pow (by omega) (mul_comm 2 p)).eq_neg_one_of_two_right

/-- An integer power of a primitive `2p`-th root, reduced to an exponent below `p`. -/
theorem zpow_reduce {p : ℕ} (hp : p ≠ 0) {a : ℂˣ} (ha : IsPrimitiveRoot a (2 * p)) (m : ℤ) :
    ((a ^ m : ℂˣ) : ℂ) = (-1) ^ (m / p) * (a : ℂ) ^ (m % p).toNat := by
  have h0 : (0 : ℤ) ≤ m % p := Int.emod_nonneg _ (by exact_mod_cast hp)
  rw [← zpow_natCast (a : ℂ), Int.toNat_of_nonneg h0, ← pow_eq_neg_one hp ha, ← zpow_natCast,
    ← zpow_mul, ← zpow_add₀ a.ne_zero, Int.mul_ediv_add_emod, Units.val_zpow_eq_zpow_val]

/-- The class of an exponent modulo `p`. -/
def residue {p : ℕ} (hp : p ≠ 0) (m : ℤ) : Fin p :=
  ⟨(m % p).toNat, by
    have h0 : (0 : ℤ) ≤ m % p := Int.emod_nonneg _ (by exact_mod_cast hp)
    have h1 : m % p < p := Int.emod_lt_of_pos _ (by exact_mod_cast Nat.pos_of_ne_zero hp)
    omega⟩

/-- A finite sum of powers of a primitive `2p`-th root, sorted by the exponents modulo `p`. -/
theorem sum_zpow_eq {ι : Type*} [DecidableEq ι] {p : ℕ} (hp : p ≠ 0) {a : ℂˣ}
    (ha : IsPrimitiveRoot a (2 * p)) (s : Finset ι) (m : ι → ℤ) (w : ι → ℂ) :
    ∑ i ∈ s, w i * ((a ^ m i : ℂˣ) : ℂ) =
      ∑ j : Fin p, (∑ i ∈ s with residue hp (m i) = j, (-1) ^ (m i / p) * w i) *
          (a : ℂ) ^ (j : ℕ) := by
  rw [← Finset.sum_fiberwise s (fun i => residue hp (m i))]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [zpow_reduce hp ha, ← (Finset.mem_filter.1 hi).2]
  simp only [residue]
  ring

/-- For `p` a power of two, the powers `a ^ j`, `j < p`, are independent as functions of the
primitive `2p`-th root `a`. -/
theorem eq_zero_of_forall_sum_eq_zero (k : ℕ) (c : Fin (2 ^ k) → ℂ)
    (h : ∀ a : ℂˣ, IsPrimitiveRoot a (2 * 2 ^ k) → ∑ j, c j * (a : ℂ) ^ (j : ℕ) = 0) : c = 0 := by
  have hN : 0 < 2 * 2 ^ k := by positivity
  set q : Polynomial ℂ := ∑ j : Fin (2 ^ k), Polynomial.monomial (j : ℕ) (c j) with hq
  have hq0 : q = 0 := by
    refine Polynomial.eq_zero_of_degree_lt_of_eval_finset_eq_zero
      (primitiveRoots (2 * 2 ^ k) ℂ) ?_ fun z hz => ?_
    · have hc : (primitiveRoots (2 * 2 ^ k) ℂ).card = 2 ^ k := by
        rw [(Complex.isPrimitiveRoot_exp _ hN.ne').card_primitiveRoots,
          show 2 * 2 ^ k = 2 ^ (k + 1) by ring, Nat.totient_prime_pow_succ Nat.prime_two]
        simp
      rw [hc]
      refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ?_
      refine (Finset.sup_lt_iff (WithBot.bot_lt_coe _)).2 fun j _ => ?_
      exact lt_of_le_of_lt (Polynomial.degree_monomial_le _ _) (by exact_mod_cast j.2)
    · have hz' := (mem_primitiveRoots hN).1 hz
      rw [hq, Polynomial.eval_finsetSum]
      simp only [Polynomial.eval_monomial]
      exact h (hz'.isUnit hN.ne').unit (hz'.isUnit_unit hN.ne')
  funext j
  have := congrArg (fun r => Polynomial.coeff r (j : ℕ)) hq0
  simpa [hq, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, ← Fin.ext_iff,
    Finset.sum_ite_eq'] using this

/-- The value of a Laurent polynomial as a sum over its exponents. -/
theorem bracketEval_eq_sum (a : ℂˣ) (P : ℤ[T;T⁻¹]) :
    bracketEval a P = ∑ l ∈ P.coeff.support, (P.coeff l : ℂ) * ((a ^ l : ℂˣ) : ℂ) := by
  conv_lhs => rw [← AddMonoidAlgebra.sum_coeff_single P]
  rw [Finsupp.sum, map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [LaurentPolynomial.single_eq_C_mul_T]
  simp [bracketEval]

/-- A profile is bounded and vanishes outside a bounded interval. -/
theorem exists_bound {f : ℝ → ℝ} (hf : IsExpansionProfile f) :
    ∃ M R : ℕ, (∀ x, |f x| ≤ M) ∧ ∀ x, (R : ℝ) < |x| → f x = 0 := by
  obtain ⟨hc, hs, -⟩ := hf
  obtain ⟨M, hM⟩ := hs.exists_bound_of_continuous hc
  obtain ⟨R, hR⟩ := hs.isCompact.isBounded.subset_closedBall (0 : ℝ)
  obtain ⟨M', hM'⟩ := exists_nat_ge M
  obtain ⟨R', hR'⟩ := exists_nat_ge R
  refine ⟨M', R', fun x => le_trans (hM x) hM', fun x hx => image_eq_zero_of_notMem_tsupport
    fun hmem => ?_⟩
  have := hR hmem
  rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at this
  linarith

/-- For a power of two `p`, the profile term of a cyclic expansion is a combination of the powers
below `p` with coefficients of size `O(1/p)`. -/
theorem exists_cyclicTerm_eq (β : ℕ) (f : Fin (2 * β) → ℝ → ℝ)
    (hf : ∀ α, IsExpansionProfile (f α)) : ∃ C : ℝ, ∀ p : ℕ, p ≠ 0 → ∃ d : Fin p → ℂ,
      (∀ j, ‖d j‖ ≤ C / p) ∧ ∀ a : ℂˣ, IsPrimitiveRoot a (2 * p) →
        cyclicTerm β f p a = ∑ j, d j * (a : ℂ) ^ (j : ℕ) := by
  classical
  choose M R hM hR using fun α => exists_bound (hf α)
  set R₀ := ∑ α, R α
  set M₀ := ∑ α, M α
  refine ⟨M₀ * (4 * β * R₀ + 4 * β + 2), fun p hp => ?_⟩
  set s : Finset (Fin (2 * β) × ℤ) :=
    Finset.univ ×ˢ Finset.Icc (-(R₀ * p : ℤ)) (R₀ * p : ℤ) with hs
  set m : Fin (2 * β) × ℤ → ℤ := fun i => 2 * (β : ℤ) * i.2 + (i.1 : ℕ) with hm
  set w : Fin (2 * β) × ℤ → ℂ := fun i => (p : ℂ)⁻¹ * (f i.1 (i.2 / p) : ℂ) with hw
  refine ⟨fun j => ∑ i ∈ s with residue hp (m i) = j, (-1) ^ (m i / p) * w i, fun j => ?_,
    fun a ha => ?_⟩
  · have hb : ∀ i, ‖(-1 : ℂ) ^ (m i / p) * w i‖ ≤ M₀ / p := fun i => by
      rw [norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul, hw, norm_mul, norm_inv,
        Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs, div_eq_mul_inv (M₀ : ℝ),
            mul_comm (M₀ : ℝ)]
      refine mul_le_mul le_rfl ((hM _ _).trans ?_) (abs_nonneg _) (inv_nonneg.2 p.cast_nonneg)
      exact_mod_cast Finset.single_le_sum (f := M) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i.1)
    refine (norm_sum_le_of_le _ fun i _ => hb i).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, ← mul_div_assoc, mul_comm]
    gcongr
    have hcard : (s.filter fun i => residue hp (m i) = j).card ≤ 4 * β * R₀ + 4 * β + 2 := by
      refine le_trans (Finset.card_le_card_of_injOn (fun i => m i / (p : ℤ))
        (t := Finset.Icc (-(2 * β * R₀ + 1 : ℤ)) (2 * β * R₀ + 2 * β)) (fun i hi => ?_) ?_) ?_
      · rw [Finset.mem_coe] at hi ⊢
        simp only [hs, hm, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hi ⊢
        have hα : ((i.1 : ℕ) : ℤ) < 2 * (β : ℤ) := by exact_mod_cast i.1.2
        have hp' : (1 : ℤ) ≤ p := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hp
        constructor
        · rw [Int.le_ediv_iff_mul_le (by omega)]
          nlinarith [mul_le_mul_of_nonneg_left hi.1.2.1 (show (0 : ℤ) ≤ 2 * (β : ℤ) by positivity)]
        · refine Int.le_of_lt_add_one ((Int.ediv_lt_iff_lt_mul (by omega)).2 ?_)
          nlinarith [mul_le_mul_of_nonneg_left hi.1.2.2 (show (0 : ℤ) ≤ 2 * (β : ℤ) by positivity)]
      · intro x hx y hy hxy
        rw [Finset.mem_coe, Finset.mem_filter] at hx hy
        have hmod : m x % p = m y % p := by
          have := congrArg Fin.val (hx.2.trans hy.2.symm)
          simp only [residue] at this
          have h1 := Int.emod_nonneg (m x) (show (p : ℤ) ≠ 0 by exact_mod_cast hp)
          have h2 := Int.emod_nonneg (m y) (show (p : ℤ) ≠ 0 by exact_mod_cast hp)
          omega
        have hmm : m x = m y := by
          rw [← Int.mul_ediv_add_emod (m x) p, ← Int.mul_ediv_add_emod (m y) p, hmod,
            show m x / (p : ℤ) = m y / p from hxy]
        simp only [hm] at hmm
        have h1 : ((x.1 : ℕ) : ℤ) < 2 * (β : ℤ) := by exact_mod_cast x.1.2
        have h2 : ((y.1 : ℕ) : ℤ) < 2 * (β : ℤ) := by exact_mod_cast y.1.2
        have e := congrArg (· % (2 * (β : ℤ))) hmm
        simp only [Int.mul_add_emod_self_left] at e
        rw [Int.emod_eq_of_lt (by positivity) h1, Int.emod_eq_of_lt (by positivity) h2] at e
        exact Prod.ext (Fin.ext (by exact_mod_cast e))
          (mul_left_cancel₀ (show 2 * (β : ℤ) ≠ 0 by omega) (by linarith))
      · rw [Int.card_Icc, show (2 * β * R₀ + 2 * β : ℤ) + 1 - -(2 * β * R₀ + 1 : ℤ) =
          ((4 * β * R₀ + 2 * β + 2 : ℕ) : ℤ) by push_cast; ring, Int.toNat_natCast]
        omega
    exact_mod_cast hcard
  · rw [← sum_zpow_eq hp ha s m w, cyclicTerm, Finset.mul_sum, hs, Finset.sum_product]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [finsum_eq_sum_of_support_subset (s := Finset.Icc (-(R₀ * p : ℤ)) (R₀ * p : ℤ)),
      Finset.mul_sum]
    · refine Finset.sum_congr rfl fun n _ => ?_
      simp only [hw, hm]
      ring
    · intro n hn
      simp only [Function.mem_support, ne_eq, mul_eq_zero, Units.ne_zero, false_or,
        Complex.ofReal_eq_zero] at hn
      have hle : |(n : ℝ) / p| ≤ R α := by
        by_contra hc
        exact hn (hR α _ (not_le.1 hc))
      rw [abs_div, Nat.abs_cast, div_le_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero hp)] at hle
      have hRα : R α ≤ R₀ := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ α)
      have : |(n : ℝ)| ≤ ((R₀ * p : ℤ) : ℝ) := by
        push_cast
        exact hle.trans (by gcongr)
      rw [← Int.cast_abs, Int.cast_le] at this
      simpa [Finset.mem_Icc] using abs_le.1 this

/-- Along powers of two, a sequence with a cyclic expansion differs from its Laurent polynomial by
a combination of the powers below `p` with coefficients of size `O(1/p)`. -/
theorem exists_small {t : ℕ → ℂˣ → ℂ} {P : ℤ[T;T⁻¹]} (h : IsCyclicExpansion t P) :
    ∃ (C : ℝ) (k₀ : ℕ), ∀ k ≥ k₀, ∃ d : Fin (2 ^ k) → ℂ, (∀ j, ‖d j‖ ≤ C / (2 ^ k : ℕ)) ∧
      ∀ a : ℂˣ, IsPrimitiveRoot a (2 * 2 ^ k) →
        t (2 ^ k) a = bracketEval a P + ∑ j, d j * (a : ℂ) ^ (j : ℕ) := by
  classical
  obtain ⟨β, f, hf, C, p₀, hC⟩ := h
  obtain ⟨C', hC'⟩ := exists_cyclicTerm_eq β f hf
  refine ⟨C' + 2 * |C|, p₀ + 1, fun k hk => ?_⟩
  have hp : 2 ^ k ≠ 0 := by positivity
  have hk1 : p₀ ≤ 2 ^ k := le_of_lt (lt_of_lt_of_le (by omega) (Nat.lt_two_pow_self).le)
  obtain ⟨c, hc, hta⟩ := hC (2 ^ k) hk1 ((Nat.even_pow' (by omega)).2 even_two)
  obtain ⟨d, hd, hda⟩ := hC' (2 ^ k) hp
  refine ⟨fun j : Fin (2 ^ k) => d j + ∑ n ∈ Finset.univ.filter (fun n : Fin (2 ^ k + 1) =>
    residue hp (n : ℕ) = j), (-1 : ℂ) ^ ((((n : Fin (2 ^ k + 1)) : ℕ) : ℤ) / (2 ^ k : ℕ)) *
        (c n : ℂ), fun j => ?_,
    fun a ha => ?_⟩
  · refine (norm_add_le _ _).trans ?_
    rw [add_div]
    gcongr
    · exact hd j
    refine (norm_sum_le_of_le _ (f := fun n : Fin (2 ^ k + 1) => (-1 : ℂ) ^
        (((n : ℕ) : ℤ) / (2 ^ k : ℕ)) * (c n : ℂ))
      (n := fun _ => |C| / (2 ^ k : ℕ)) fun n _ => ?_).trans ?_
    · rw [norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul, Complex.norm_real,
        Real.norm_eq_abs]
      exact (hc n).trans (div_le_div_of_nonneg_right (le_abs_self C) (by positivity))
    rw [Finset.sum_const, nsmul_eq_mul, ← mul_div_assoc]
    gcongr
    have h2 : (Finset.univ.filter fun n : Fin (2 ^ k + 1) => residue hp (n : ℕ) = j).card ≤ 2 := by
      refine le_trans (Finset.card_le_card_of_injOn (fun n => (n : ℕ) / 2 ^ k)
        (t := Finset.range 2) (fun n _ => ?_) ?_) (by simp)
      · simp only [Finset.mem_coe, Finset.mem_range]
        have := n.2
        exact Nat.div_lt_of_lt_mul (by omega)
      · intro x hx y hy hxy
        rw [Finset.mem_coe, Finset.mem_filter] at hx hy
        have := congrArg Fin.val (hx.2.trans hy.2.symm)
        simp only [residue, ← Int.natCast_mod, Int.toNat_natCast] at this
        exact Fin.ext (by rw [← Nat.div_add_mod (x : ℕ) (2 ^ k), ← Nat.div_add_mod (y : ℕ) (2 ^ k),
          this, show (x : ℕ) / 2 ^ k = (y : ℕ) / 2 ^ k from hxy])
    exact_mod_cast h2
  · rw [hta a ha, hda a ha, add_assoc]
    congr 1
    have e := sum_zpow_eq hp ha Finset.univ (fun n : Fin (2 ^ k + 1) => ((n : ℕ) : ℤ))
      (fun n => (c n : ℂ))
    simp only [zpow_natCast, Units.val_pow_eq_pow_val] at e
    rw [e, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring

/-- A sequence has at most one Laurent polynomial of a cyclic expansion. -/
theorem unique {t : ℕ → ℂˣ → ℂ} {P Q : ℤ[T;T⁻¹]} (hP : IsCyclicExpansion t P)
    (hQ : IsCyclicExpansion t Q) : P = Q := by
  classical
  obtain ⟨C, k₀, hC⟩ := exists_small hP
  obtain ⟨C', k₁, hC'⟩ := exists_small hQ
  refine sub_eq_zero.1 (AddMonoidAlgebra.ext (Finsupp.ext fun l => ?_))
  by_contra hl
  set S := (P - Q).coeff.support with hS
  set D := ∑ i ∈ S, i.natAbs
  obtain ⟨N, hN⟩ := exists_nat_gt ((|C| + |C'|) + 2 * D)
  set k := k₀ + k₁ + N
  obtain ⟨d, hd, hda⟩ := hC k (by omega)
  obtain ⟨d', hd', hda'⟩ := hC' k (by omega)
  have hp : 2 ^ k ≠ 0 := by positivity
  have hk : (|C| + |C'|) + 2 * D < ((2 ^ k : ℕ) : ℝ) :=
    lt_of_lt_of_le hN (by exact_mod_cast (show N ≤ 2 ^ k from
      le_trans (by omega) (Nat.lt_two_pow_self (n := k)).le))
  set e : Fin (2 ^ k) → ℂ := fun j =>
    (∑ i ∈ S with residue hp i = j, (-1 : ℂ) ^ (i / (2 ^ k : ℕ)) * ((P - Q).coeff i : ℂ)) +
        (d j - d' j)
  have he : e = 0 := eq_zero_of_forall_sum_eq_zero k e fun a ha => by
    simp only [e, add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have hs := sum_zpow_eq hp ha S id (fun i => ((P - Q).coeff i : ℂ))
    simp only [id] at hs
    rw [← hs]
    have h1 := hda a ha
    have h2 := hda' a ha
    have h3 : bracketEval a (P - Q) = bracketEval a P - bracketEval a Q := map_sub _ _ _
    rw [bracketEval_eq_sum] at h3
    linear_combination h2 - h1 + h3
  have hmem : l ∈ S := Finsupp.mem_support_iff.2 hl
  have hfib : S.filter (fun i => residue hp i = residue hp l) = {l} := by
    refine Finset.eq_singleton_iff_unique_mem.2 ⟨Finset.mem_filter.2 ⟨hmem, rfl⟩, fun i hi => ?_⟩
    rw [Finset.mem_filter] at hi
    have h := congrArg Fin.val hi.2
    simp only [residue] at h
    have hp' : ((2 ^ k : ℕ) : ℤ) ≠ 0 := by exact_mod_cast hp
    have h1 := Int.emod_nonneg i hp'
    have h2 := Int.emod_nonneg l hp'
    have hdvd : ((2 ^ k : ℕ) : ℤ) ∣ i - l :=
      Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.1 (by omega))
    have hlt : (2 * D : ℕ) < 2 ^ k := by
      have : ((2 * D : ℕ) : ℝ) < ((2 ^ k : ℕ) : ℝ) := by
        push_cast at hk ⊢
        linarith [abs_nonneg C, abs_nonneg C']
      exact_mod_cast this
    have hi' : i.natAbs ≤ D := Finset.single_le_sum (fun _ _ => Nat.zero_le _) hi.1
    have hl' : l.natAbs ≤ D := Finset.single_le_sum (fun _ _ => Nat.zero_le _) hmem
    have := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hdvd (by omega)
    omega
  have h0 := congrFun he (residue hp l)
  simp only [e, hfib, Finset.sum_singleton, Pi.zero_apply] at h0
  have h1 : ‖(-1 : ℂ) ^ (l / (2 ^ k : ℕ)) * ((P - Q).coeff l : ℂ)‖ ≤ (|C| + |C'|) /
      (2 ^ k : ℕ) := by
    rw [show (-1 : ℂ) ^ (l / (2 ^ k : ℕ)) * ((P - Q).coeff l : ℂ) =
      d' (residue hp l) - d (residue hp l) by linear_combination h0, add_div, add_comm]
    exact (norm_sub_le _ _).trans (add_le_add
      ((hd' _).trans (div_le_div_of_nonneg_right (le_abs_self _) (by positivity)))
      ((hd _).trans (div_le_div_of_nonneg_right (le_abs_self _) (by positivity))))
  rw [norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul, Complex.norm_intCast,
    le_div_iff₀ (by positivity)] at h1
  have h4 : (1 : ℝ) ≤ |(((P - Q).coeff l : ℤ) : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs hl
  nlinarith [Nat.cast_nonneg (α := ℝ) D]

end Canon.CyclicExpansion

end
