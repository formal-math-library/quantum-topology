import Canon.Other.Proofs.Lemmas.QuantumGroup.Scattering.RankOne
import Canon.Other.Proofs.Lemmas.QuantumGroup.QuantumSeed.Frame

/-!
# Theta functions of quantum seeds

An exponent which is non-negative at the mutable indices has its monomial as theta function, a
seed with one mutable index has the exchanged variable among its theta functions, and there is at
most one theta function for each exponent.
-/

noncomputable section

open scoped LaurentPolynomial

namespace Canon.QuantumSeed

open Matrix Finset

section Series

variable {ι : Type*} [Fintype ι] {ex : Finset ι} (B : Matrix ι ex ℤ) (Λ : Matrix ι ι ℤ)

lemma seriesPairing_nonneg {x : ι → ℤ}
    (h : ∀ j, 0 ≤ seriesPairing B Λ (Finsupp.single j 1) x) (n : ex →₀ ℕ) :
    0 ≤ seriesPairing B Λ n x := by
  induction n using Finsupp.induction with
  | zero => simp
  | single_add j l n _ _ ih =>
    rw [seriesPairing_add, seriesPairing_single]
    exact add_nonneg (mul_nonneg (by omega) (h j)) ih

open Classical in
theorem isThetaSeries_one (hΛ : ∀ i j, Λ i j = -Λ j i) {m : ι → ℤ}
    (h : ∀ j, 0 ≤ seriesPairing B Λ (Finsupp.single j 1) m) :
    IsThetaSeries B Λ m seriesOne := by
  obtain ⟨g, hg, -⟩ := existsUnique_isScatteringSeries B Λ hΛ
  refine ⟨g, hg, fun n => ?_⟩
  have hf := isFactorizationAt_factors B Λ (m + seriesExponent B n) hg.1
  set a := leftFactor B Λ (m + seriesExponent B n) g
  refine ⟨a, _, _, transported B Λ m a seriesOne, hf,
    transported_spec B Λ m hf.left_zero _, ?_⟩
  have hu := transported_spec B Λ m hf.left_zero seriesOne
  rw [one_seriesMul] at hu
  set u := transported B Λ m a seriesOne
  have hu0 : u 0 = 1 := by
    have := congrFun hu 0
    simpa [seriesMul_zero_apply, seriesTwist_zero, hf.left_zero] using this
  have key : ∀ d k, seriesDegree k ≤ d → k ≠ 0 → u k ≠ 0 →
      seriesPairing B Λ k (m + seriesExponent B n) < 0 := by
    intro d
    induction d with
    | zero => intro k hk hk0; exact absurd (seriesDegree_eq_zero.1 (by omega)) hk0
    | succ d ih =>
      intro k hk hk0 huk
      by_contra hge
      have hak : a k = 0 := by_contra fun h' => hge (hf.left_neg k hk0 h')
      have e := congrFun hu k
      rw [seriesMul_apply B Λ _ _ hk0, seriesTwist_zero, hf.left_zero, hu0, hak, seriesTwist, hak,
        mul_zero, zero_mul, one_mul, zero_add] at e
      have hmid : mulMiddle B Λ (seriesTwist B Λ m a) u k = 0 := by
        refine Finset.sum_eq_zero fun p hp => ?_
        simp only [mem_filter, mem_antidiagonal] at hp
        obtain ⟨hp, h1, h2⟩ := hp
        by_contra hne
        have h3 : a p.1 ≠ 0 := fun h3 => hne (by simp [seriesTwist, h3])
        have h4 : u p.2 ≠ 0 := fun h4 => hne (by simp [h4])
        have hd := seriesDegree_add p.1 p.2
        rw [hp] at hd
        have := seriesDegree_eq_zero.not.2 h1
        refine hge ?_
        rw [← hp, seriesPairing_add]
        linarith [hf.left_neg _ h1 h3, ih p.2 (by omega) h2 h4]
      rw [hmid, add_zero] at e
      exact huk e
  rcases eq_or_ne n 0 with rfl | hn
  · simpa [seriesOne] using hu0
  · simp only [seriesOne, if_neg hn]
    by_contra hne
    have := key _ n le_rfl hn hne
    rw [seriesPairing_add_right, seriesPairing_self B Λ hΛ, add_zero] at this
    exact absurd this (not_lt.2 (seriesPairing_nonneg B Λ h n))

end Series

variable {ι : Type*} [DecidableEq ι] [Fintype ι] {ex : Finset ι}
  {k : Type*} [CommRing k] {v : kˣ} {F : Type*} [DivisionRing F] [Algebra k F]
  (S : QuantumSeed v F ex)

lemma seriesExponent_single_one (j : ex) :
    seriesExponent S.B (Finsupp.single j 1) = fun l => S.B l j := by
  classical
  ext l
  simp [seriesExponent, Matrix.mulVec, dotProduct, Finsupp.single_apply, apply_ite Nat.cast]

lemma seriesPairing_seed (j : ex) (x : ι → ℤ) :
    seriesPairing S.B S.Λ (Finsupp.single j 1) x = x j * S.compatDiag j := by
  rw [seriesPairing, seriesExponent_single_one]
  exact S.pairing_col x j

lemma compatCoeff_seed (j : ex) : compatCoeff S.B S.Λ j = S.compatDiag j :=
  (S.compatible.choose_spec.2 j j).trans (if_pos rfl)

/-- The embedding of `ℤ[v^(±1)]` in `ℚ(v)` is injective. -/
lemma eval₂_qUnit_injective :
    Function.Injective (LaurentPolynomial.eval₂ (Int.castRingHom (RatFunc ℚ)) qUnit) := by
  refine (injective_iff_map_eq_zero _).2 fun p hp => ?_
  obtain ⟨l, q, hq⟩ := LaurentPolynomial.exists_T_pow p
  have h := congrArg (LaurentPolynomial.eval₂ (Int.castRingHom (RatFunc ℚ)) qUnit) hq
  rw [map_mul, hp, zero_mul, LaurentPolynomial.eval₂_toLaurent] at h
  have e : ∀ r : Polynomial ℤ, r.eval₂ (Int.castRingHom (RatFunc ℚ)) qUnit =
      algebraMap (Polynomial ℚ) (RatFunc ℚ) (r.map (Int.castRingHom ℚ)) := fun r => by
    induction r using Polynomial.induction_on' with
    | add a b ha hb => rw [Polynomial.eval₂_add, ha, hb, Polynomial.map_add, map_add]
    | monomial a b =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.eval₂_mul, Polynomial.eval₂_C,
        Polynomial.eval₂_X_pow, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C,
        Polynomial.map_X, map_mul, map_pow, RatFunc.algebraMap_X, RatFunc.algebraMap_C]
      simp [qUnit]
  rw [e, map_eq_zero_iff _ (RatFunc.algebraMap_injective ℚ),
    Polynomial.map_eq_zero_iff (RingHom.injective_int _)] at h
  rw [h, map_zero] at hq
  exact (LaurentPolynomial.isUnit_T (l : ℤ)).mul_left_eq_zero.1 hq.symm

variable {S}

/-- There is at most one theta function for each exponent. -/
theorem IsThetaFunction.unique {m : ι → ℤ} {θ θ' : F} (h : S.IsThetaFunction m θ)
    (h' : S.IsThetaFunction m θ') : θ = θ' := by
  classical
  obtain ⟨s, P, hs, hP, rfl⟩ := h
  obtain ⟨t, P', ht, hP', rfl⟩ := h'
  obtain rfl : P = P' := funext fun n => eval₂_qUnit_injective <|
    congrFun ((existsUnique_isThetaSeries S.B S.Λ m S.Λ_skew).unique hP hP') n
  rw [Finset.sum_subset (Finset.subset_union_left (s₁ := s) (s₂ := t))
      fun n _ hn => by rw [hs n hn, map_zero, zero_smul],
    Finset.sum_subset (Finset.subset_union_right (s₁ := s) (s₂ := t))
      fun n _ hn => by rw [ht n hn, map_zero, zero_smul]]

/-- An exponent which is non-negative at the mutable indices gives its monomial. -/
theorem isThetaFunction_monomial {m : ι → ℤ} (h : ∀ j ∈ ex, 0 ≤ m j) :
    S.IsThetaFunction m (S.M m) := by
  classical
  refine ⟨{0}, fun n => if n = 0 then 1 else 0, fun n hn => by simp at hn; simp [hn], ?_, ?_⟩
  · convert isThetaSeries_one S.B S.Λ S.Λ_skew (m := m) fun j => ?_ using 1
    · ext n; unfold seriesOne; split_ifs <;> simp_all
    · rw [seriesPairing_seed]
      exact mul_nonneg (h j j.2) (S.compatDiag_pos j).le
  · simp [S.M_zero]

/-- With one mutable index the exchanged variable is a theta function. -/
theorem isThetaFunction_exchange {i : ex} (hex : ∀ j : ex, j = i) :
    S.IsThetaFunction (S.exchangeNeg i) (S.M (S.exchangePos i) + S.M (S.exchangeNeg i)) := by
  classical
  have hd := S.compatDiag_pos i
  have hne : (Finsupp.single i 1 : ex →₀ ℕ) ≠ 0 := by simp
  refine ⟨{0, Finsupp.single i 1}, fun n => if n = 0 then 1 else
      if n = Finsupp.single i 1 then LaurentPolynomial.T (S.compatDiag i) else 0,
    fun n hn => by simp at hn; simp [hn.1, hn.2], ?_, ?_⟩
  · convert isThetaSeries_exchange S.B S.Λ i hex S.Λ_skew (by rw [compatCoeff_seed]; exact hd)
      (m := S.exchangeNeg i) ?_ using 1
    · ext n
      split_ifs <;> simp_all [wallUnit, compatCoeff_seed]
    · rw [seriesPairing_seed, exchangeNeg_apply_self, compatCoeff_seed]; ring
  · rw [Finset.sum_pair hne.symm]
    simp only [↓reduceIte, if_neg hne, map_one, one_smul, seriesExponent_zero, S.M_zero, mul_one,
      seriesExponent_single_one, LaurentPolynomial.eval₂_T]
    rw [S.M_mul_M, pairing_col, exchangeNeg_apply_self, units_zpow_smul_smul,
      show S.compatDiag i + -1 * S.compatDiag i = 0 by ring, units_zpow_zero_smul,
      add_comm (S.M (S.exchangePos i)), ← exchangePos_sub_exchangeNeg, add_sub_cancel]

end Canon.QuantumSeed
