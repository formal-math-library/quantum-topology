import Canon.Published.Heights.PolynomialIndex
import Canon.Published.Polynomial.HasseDerivative.Sanity

/-!
# Tests for the index of a polynomial along a product of hyperplanes

* The index is at least `θ` exactly when all derivatives of weighted order less than `θ` vanish on
  the product of the hyperplanes.
* The index is infinite for the zero polynomial and finite for all others; the index of a sum is at
  least the minimum of the two indices and that of a product at least their sum.
* The index of the linear form `L_h` is `1 / d_h`.
* Along coordinate hyperplanes the index is the minimum of `∑ h, a_h / d_h` over the monomials of
  the polynomial, where `a_h` is the exponent of the variable that vanishes in the block `h`.
* For two blocks of two variables with `d = (2, 3)` the index of `x₀ ^ 2 y₁ + x₁ y₀ ^ 3` along
  `x₀ = y₀ = 0` is `1`.
-/

noncomputable section

namespace Published.Heights.PolynomialIndexSanity

open MvPolynomial Published.Polynomial Published.Polynomial.HasseDerivativeSanity

open scoped ENNReal NNReal

variable {ι n K : Type*} [Fintype ι] [Fintype n] [Field K]
  (d : ι → ℝ≥0) (L : ι → Module.Dual K (n → K))

/-- The index is at least `θ` exactly when all Hasse derivatives of weighted order less than `θ`
vanish on the product of the hyperplanes. -/
theorem le_index_iff (P : MvPolynomial (ι × n) K) (θ : ℝ≥0∞) : θ ≤ index d L P ↔
    ∀ I : ι × n →₀ ℕ, weightedOrder d I < θ →
      ∀ x ∈ hyperplaneProduct L, eval x (mvHasseDeriv I P) = 0 := by
  unfold index
  rw [le_iInf₂_iff]
  refine forall_congr' fun I => ?_
  constructor
  · intro h hI x hx
    by_contra h0
    exact absurd (h ⟨x, hx, h0⟩) (not_le.2 hI)
  · rintro h ⟨x, hx, h0⟩
    by_contra hI
    exact h0 (h (not_le.1 hI) x hx)

/-- The index of the zero polynomial is infinite. -/
theorem index_zero : index d L 0 = ⊤ := by
  rw [eq_top_iff, le_index_iff]
  intro I _ x _
  rw [map_zero, map_zero]

/-- The value of a Hasse derivative at the origin is a coefficient. -/
theorem eval_zero_mvHasseDeriv {σ R : Type*} [CommSemiring R] (I : σ →₀ ℕ)
    (P : MvPolynomial σ R) : eval 0 (mvHasseDeriv I P) = coeff I P := by
  classical
  induction P using MvPolynomial.induction_on' with
  | monomial J r =>
    rw [mvHasseDeriv_monomial, eval_monomial, coeff_monomial]
    split_ifs with h
    · subst h
      rw [tsub_self, Finsupp.prod_zero_index, mul_one, Finsupp.prod,
        Finset.prod_congr rfl fun g _ => Nat.choose_self (J g)]
      simp
    · by_cases hle : J ≤ I
      · obtain ⟨g, hg⟩ : ∃ g, J g < I g := by
          by_contra hc
          push Not at hc
          exact h (le_antisymm hle hc)
        rw [Finsupp.prod, Finset.prod_eq_zero (i := g)
          (Finsupp.mem_support_iff.2 (Nat.ne_zero_of_lt hg)) (Nat.choose_eq_zero_of_lt hg)]
        simp
      · obtain ⟨g, hg⟩ : ∃ g, I g < J g := by
          by_contra hc
          push Not at hc
          exact hle hc
        have hg' : (J - I) g ≠ 0 := by
          rw [Finsupp.tsub_apply]
          omega
        have h0 : ((J - I).prod fun g e => (0 : σ → R) g ^ e) = 0 :=
          Finset.prod_eq_zero (Finsupp.mem_support_iff.2 hg') (zero_pow hg')
        rw [h0, mul_zero]
  | add p q hp hq => rw [map_add, map_add, coeff_add, hp, hq]

/-- The index is at most the weighted order of every monomial of `P`. -/
theorem index_le (P : MvPolynomial (ι × n) K) {I : ι × n →₀ ℕ} (hI : coeff I P ≠ 0) :
    index d L P ≤ weightedOrder d I :=
  iInf₂_le I ⟨0, fun h => (L h).map_zero, by rwa [eval_zero_mvHasseDeriv]⟩

/-- For positive weights the index of a non-zero polynomial is finite. -/
theorem index_lt_top (hd : ∀ h, d h ≠ 0) {P : MvPolynomial (ι × n) K} (hP : P ≠ 0) :
    index d L P < ⊤ := by
  obtain ⟨I, hI⟩ := ne_zero_iff.1 hP
  refine (index_le d L P hI).trans_lt ?_
  refine ENNReal.sum_lt_top.2 fun h _ => ?_
  exact ENNReal.div_lt_top (ENNReal.natCast_ne_top _) (by simpa using hd h)

/-- The index of a sum is at least the minimum of the two indices. -/
theorem min_le_index_add (P Q : MvPolynomial (ι × n) K) :
    min (index d L P) (index d L Q) ≤ index d L (P + Q) := by
  rw [le_index_iff]
  intro I hI x hx
  rw [map_add, map_add, (le_index_iff d L P _).1 le_rfl I (hI.trans_le (min_le_left _ _)) x hx,
    (le_index_iff d L Q _).1 le_rfl I (hI.trans_le (min_le_right _ _)) x hx, add_zero]

/-- The weighted order is additive. -/
theorem weightedOrder_add (I J : ι × n →₀ ℕ) :
    weightedOrder d (I + J) = weightedOrder d I + weightedOrder d J := by
  simp only [weightedOrder, ← Finset.sum_add_distrib, ← ENNReal.add_div, ← Nat.cast_add,
    Finsupp.add_apply]

/-- The index of a product is at least the sum of the two indices. -/
theorem add_le_index_mul (P Q : MvPolynomial (ι × n) K) :
    index d L P + index d L Q ≤ index d L (P * Q) := by
  classical
  rw [le_index_iff]
  intro I hI x hx
  rw [mvHasseDeriv_mul, map_sum]
  refine Finset.sum_eq_zero fun p hp => ?_
  rw [map_mul]
  rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 hp, weightedOrder_add] at hI
  rcases lt_or_lt_of_add_lt_add hI with h | h
  · rw [(le_index_iff d L P _).1 le_rfl _ h x hx, zero_mul]
  · rw [(le_index_iff d L Q _).1 le_rfl _ h x hx, mul_zero]

/-- The weighted order of a power of one variable. -/
theorem weightedOrder_single (g : ι × n) (a : ℕ) :
    weightedOrder d (Finsupp.single g a) = a / (d g.1 : ℝ≥0∞) := by
  classical
  rw [weightedOrder, Finset.sum_eq_single g.1]
  · rw [Finset.sum_eq_single g.2]
    · simp
    · intro j _ hj
      exact Finsupp.single_eq_of_ne fun h => hj (congrArg Prod.snd h)
    · exact fun h => absurd (Finset.mem_univ _) h
  · intro h _ hh
    rw [Finset.sum_eq_zero fun j _ =>
      Finsupp.single_eq_of_ne fun h' => hh (congrArg Prod.fst h'), Nat.cast_zero,
      ENNReal.zero_div]
  · exact fun h => absurd (Finset.mem_univ _) h

/-- A Hasse derivative of positive order of a variable vanishes, except for the derivative of order
one in this variable. -/
theorem mvHasseDeriv_X {σ R : Type*} [CommSemiring R] {I : σ →₀ ℕ} {g : σ} (h0 : I ≠ 0)
    (hg : I ≠ Finsupp.single g 1) : mvHasseDeriv I (X g : MvPolynomial σ R) = 0 := by
  classical
  rw [X, mvHasseDeriv_monomial]
  obtain ⟨k, hk⟩ : ∃ k, Finsupp.single g 1 k < I k := by
    by_contra hc
    push Not at hc
    have hI : I = Finsupp.single g (I g) := by
      ext k
      rcases eq_or_ne g k with rfl | hk
      · rw [Finsupp.single_eq_same]
      · have := hc k
        rw [Finsupp.single_eq_of_ne' hk] at this ⊢
        exact Nat.le_zero.1 this
    have h1 : I g ≤ 1 := by simpa using hc g
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 h1 with h | h
    · exact h0 (by rw [hI, h, Finsupp.single_zero])
    · exact hg (by rw [hI, h])
  rw [Finsupp.prod, Finset.prod_eq_zero (i := k) (Finsupp.mem_support_iff.2 (Nat.ne_zero_of_lt hk))
    (Nat.choose_eq_zero_of_lt hk), Nat.cast_zero, mul_zero, map_zero]

section LinearForm

variable [DecidableEq n]

/-- The linear form `l` in the variables of the block `h`. -/
def linearForm (h : ι) (l : Module.Dual K (n → K)) : MvPolynomial (ι × n) K :=
  ∑ j, C (l (Pi.single j 1)) * X (h, j)

omit [Fintype ι] in
/-- The value of a linear form in the variables of a block. -/
theorem eval_linearForm (h : ι) (l : Module.Dual K (n → K)) (x : ι × n → K) :
    eval x (linearForm h l) = l (fun j => x (h, j)) := by
  rw [linearForm, map_sum]
  conv_rhs => rw [pi_eq_sum_univ' fun j => x (h, j), map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, eval_C, eval_X, map_smul, smul_eq_mul, mul_comm]

/-- The index of the linear form `L_h` is `1 / d_h`. -/
theorem index_linearForm (h : ι) (hL : L h ≠ 0) :
    index d L (linearForm h (L h)) = (d h : ℝ≥0∞)⁻¹ := by
  classical
  refine le_antisymm ?_ ?_
  · obtain ⟨j, hj⟩ : ∃ j, L h (Pi.single j 1) ≠ 0 := by
      by_contra hc
      push Not at hc
      exact hL (LinearMap.pi_ext' fun j => LinearMap.ext_ring (hc j))
    refine (index_le d L _ (I := Finsupp.single (h, j) 1) ?_).trans_eq ?_
    · rw [linearForm, coeff_sum, Finset.sum_eq_single j]
      · simpa [coeff_C_mul] using hj
      · intro k _ hk
        rw [coeff_C_mul, coeff_X, if_neg, mul_zero]
        intro e
        exact hk (congrArg Prod.snd ((Finsupp.single_left_inj one_ne_zero).1 e))
      · exact fun hj => absurd (Finset.mem_univ _) hj
    · rw [weightedOrder_single, Nat.cast_one, one_div]
  · rw [le_index_iff]
    intro I hI x hx
    by_cases h0 : I = 0
    · rw [h0, mvHasseDeriv_zero, eval_linearForm]
      exact hx h
    · rw [linearForm, map_sum, map_sum]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [C_mul', map_smul, mvHasseDeriv_X h0, smul_zero, map_zero]
      rintro rfl
      rw [weightedOrder_single, Nat.cast_one, one_div] at hI
      exact lt_irrefl _ hI

end LinearForm

/-- The coefficients of a Hasse derivative after some of the variables are set to zero. -/
theorem coeff_bind₁_mvHasseDeriv {σ R : Type*} [CommSemiring R] (p : σ → Prop) [DecidablePred p]
    (I : σ →₀ ℕ) (P : MvPolynomial σ R) :
    coeff (I - I.filter p)
      (bind₁ (fun g => if p g then 0 else X g) (mvHasseDeriv (I.filter p) P)) = coeff I P := by
  classical
  induction P using MvPolynomial.induction_on' with
  | add P Q hP hQ => rw [map_add, map_add, coeff_add, coeff_add, hP, hQ]
  | monomial A r =>
    rw [mvHasseDeriv_monomial, bind₁_monomial, coeff_C_mul, coeff_monomial]
    by_cases hA : ∀ g, p g → A g = I g
    · have h1 : ((I.filter p).prod fun g k => (A g).choose k) = 1 := by
        refine Finset.prod_eq_one fun g hg => ?_
        have hg' : p g := (Finset.mem_filter.1 hg).2
        simp only [Finsupp.filter_apply_pos _ _ hg', hA g hg', Nat.choose_self]
      have h2 : (∏ g ∈ (A - I.filter p).support, (if p g then 0 else X g : MvPolynomial σ R) ^
          (A - I.filter p) g) = monomial (A - I.filter p) 1 := by
        rw [monomial_eq, C_1, one_mul]
        refine Finset.prod_congr rfl fun g hg => ?_
        rw [if_neg]
        intro hg'
        rw [Finsupp.mem_support_iff, Finsupp.tsub_apply, Finsupp.filter_apply_pos _ _ hg', hA g hg',
          Nat.sub_self] at hg
        exact hg rfl
      have h3 : A - I.filter p = I - I.filter p ↔ A = I := by
        refine ⟨fun h => ?_, fun h => by rw [h]⟩
        ext g
        by_cases hg : p g
        · exact hA g hg
        · simpa [Finsupp.filter_apply_neg _ _ hg] using DFunLike.congr_fun h g
      rw [h1, h2, Nat.cast_one, mul_one, coeff_monomial, mul_ite, mul_one, mul_zero]
      exact if_congr h3 rfl rfl
    · push Not at hA
      obtain ⟨g, hg, hne⟩ := hA
      rw [if_neg fun h => hne (by rw [h])]
      rcases lt_or_gt_of_ne hne with h | h
      · have h1 : ((I.filter p).prod fun g k => (A g).choose k) = 0 := by
          refine Finset.prod_eq_zero (i := g) ?_ ?_
          · exact Finset.mem_filter.2 ⟨Finsupp.mem_support_iff.2 (Nat.ne_zero_of_lt h), hg⟩
          · simp only [Finsupp.filter_apply_pos _ _ hg, Nat.choose_eq_zero_of_lt h]
        rw [h1, Nat.cast_zero, mul_zero, zero_mul]
      · have h1 : (A - I.filter p) g ≠ 0 := by
          rw [Finsupp.tsub_apply, Finsupp.filter_apply_pos _ _ hg]
          omega
        rw [Finset.prod_eq_zero (Finsupp.mem_support_iff.2 h1), coeff_zero, mul_zero]
        rw [if_pos hg, zero_pow h1]

/-- The index along the coordinate hyperplanes `x_{h j_h} = 0` is the minimum of `∑ h, a_h / d_h`
over the monomials of `P`, where `a_h` is the exponent of `x_{h j_h}`. -/
theorem index_proj [Infinite K] (j : ι → n) (P : MvPolynomial (ι × n) K) :
    index d (fun h => LinearMap.proj (j h)) P =
      ⨅ I ∈ P.support, ∑ h, (I (h, j h) : ℝ≥0∞) / d h := by
  classical
  refine le_antisymm (le_iInf₂ fun I hI => ?_) ?_
  · have hw : weightedOrder d (I.filter fun g => g.2 = j g.1) =
        ∑ h, (I (h, j h) : ℝ≥0∞) / d h := by
      refine Finset.sum_congr rfl fun h _ => ?_
      rw [Finset.sum_eq_single (j h)]
      · rw [Finsupp.filter_apply_pos (fun g => g.2 = j g.1) I rfl]
      · exact fun k _ hk => Finsupp.filter_apply_neg _ _ hk
      · exact fun h' => absurd (Finset.mem_univ _) h'
    rw [← hw]
    refine iInf₂_le _ ?_
    by_contra hc
    push Not at hc
    refine mem_support_iff.1 hI ?_
    have h0 : bind₁ (fun g => if g.2 = j g.1 then 0 else X g)
        (mvHasseDeriv (I.filter fun g => g.2 = j g.1) P) = 0 := by
      refine MvPolynomial.funext fun y => ?_
      rw [map_zero, ← coe_aeval_eq_eval, RingHom.coe_coe, aeval_bind₁]
      refine hc _ fun h => ?_
      rw [LinearMap.proj_apply, if_pos rfl, map_zero]
    rw [← coeff_bind₁_mvHasseDeriv (fun g => g.2 = j g.1), h0, coeff_zero]
  · rw [le_index_iff]
    intro J hJ x hx
    rw [P.as_sum, map_sum, map_sum]
    refine Finset.sum_eq_zero fun I hI => ?_
    obtain ⟨h, hh⟩ : ∃ h, J (h, j h) < I (h, j h) := by
      by_contra hc
      push Not at hc
      refine hJ.not_ge ((iInf₂_le I hI).trans (Finset.sum_le_sum fun h _ => ?_))
      gcongr
      exact (hc h).trans (Finset.single_le_sum (f := fun k => J (h, k)) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ (j h)))
    have h0 : (I - J) (h, j h) ≠ 0 := by
      rw [Finsupp.tsub_apply]
      omega
    have hx0 : x (h, j h) = 0 := hx h
    have h1 : ((I - J).prod fun g k => x g ^ k) = 0 :=
      Finset.prod_eq_zero (Finsupp.mem_support_iff.2 h0) (by simp only [hx0, zero_pow h0])
    rw [mvHasseDeriv_monomial, eval_monomial, h1, mul_zero]

/-- The polynomial `x₀ ^ 2 y₁ + x₁ y₀ ^ 3` has index `1` along `x₀ = y₀ = 0` for the weights `1 / 2`
and `1 / 3`. -/
theorem index_example :
    index ![2, 3] (fun _ => LinearMap.proj 0)
      (X (0, 0) ^ 2 * X (1, 1) + X (0, 1) * X (1, 0) ^ 3 : MvPolynomial (Fin 2 × Fin 2) ℚ) = 1 := by
  let A : Fin 2 × Fin 2 →₀ ℕ := Finsupp.single (0, 0) 2 + Finsupp.single (1, 1) 1
  let B : Fin 2 × Fin 2 →₀ ℕ := Finsupp.single (0, 1) 1 + Finsupp.single (1, 0) 3
  have hP : (X (0, 0) ^ 2 * X (1, 1) + X (0, 1) * X (1, 0) ^ 3 : MvPolynomial (Fin 2 × Fin 2) ℚ) =
      monomial A 1 + monomial B 1 := by
    rw [X_pow_eq_monomial, X_pow_eq_monomial, X, X, monomial_mul, monomial_mul, one_mul]
  have hAB : B ≠ A := fun h => by simpa [A, B] using DFunLike.congr_fun h (0, 0)
  have hA : ∑ h, (A (h, 0) : ℝ≥0∞) / (![2, 3] h : ℝ≥0) = 1 := by
    simpa [A, Fin.sum_univ_two] using ENNReal.div_self two_ne_zero ENNReal.ofNat_ne_top
  have hB : ∑ h, (B (h, 0) : ℝ≥0∞) / (![2, 3] h : ℝ≥0) = 1 := by
    simpa [B, Fin.sum_univ_two] using ENNReal.div_self three_ne_zero ENNReal.ofNat_ne_top
  rw [index_proj (n := Fin 2) (j := fun _ => 0), hP]
  refine le_antisymm ((iInf₂_le A ?_).trans_eq hA) (le_iInf₂ fun I hI => ?_)
  · rw [mem_support_iff, coeff_add, coeff_monomial, coeff_monomial, if_pos rfl, if_neg hAB]
    simp
  · by_cases h1 : A = I
    · rw [← h1, hA]
    · by_cases h2 : B = I
      · rw [← h2, hB]
      · rw [mem_support_iff, coeff_add, coeff_monomial, coeff_monomial, if_neg h1, if_neg h2] at hI
        simp at hI

end Published.Heights.PolynomialIndexSanity

end
