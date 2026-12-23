/-
One coefficient tells the theta functions of a finite set apart.
-/
import Canon.Skein.MullerBracelet.Proofs.Positivity.SeedPositive

/-!
# Theta functions near a chamber

Let finitely many theta functions of a seed and an exponent `r` be given. In a seed whose chamber
comes near `r` there is one monomial whose coefficient is one in the theta function of `r` and zero
in the others.

## Main results

* `FurtherProofs.exists_coeff_eq_ite`
-/

noncomputable section

open Function Canon Canon.MarkedSurface Canon.QuantumSeed
open scoped LaurentPolynomial

namespace FurtherProofs

variable {ι D : Type*} [DecidableEq ι] [Fintype ι] {ex : Finset ι} [DivisionRing D]
  [Algebra ℤ[T;T⁻¹] D] {Q Q' : QuantumSeed halfVariable D ex}

/-- The embedding of the Laurent polynomials in the rational functions. -/
abbrev toRatFunc : ℤ[T;T⁻¹] →+* RatFunc ℚ :=
  LaurentPolynomial.eval₂ (Int.castRingHom (RatFunc ℚ)) qUnit

theorem map_halfVariable_eq : toRatFunc (halfVariable : ℤ[T;T⁻¹]) = (qUnit : RatFunc ℚ) := by
  simp [halfVariable]

/-- The coefficients of an expansion on the Weyl ordered monomials. -/
theorem exists_coeff_eq_weylCoeff {m : ι → ℤ} {P : (ex →₀ ℕ) → ℤ[T;T⁻¹]} {f : D}
    (h : Q.IsExpansion m P f) :
    ∃ L : (ι → ℤ) →₀ ℤ[T;T⁻¹], Finsupp.linearCombination ℤ[T;T⁻¹] Q.M L = f ∧
      ∀ a, toRatFunc (L a) = weylCoeff Q.B Q.Λ m (toRatFunc ∘ P) a := by
  classical
  obtain ⟨s, hs, rfl⟩ := h
  let e : (ex →₀ ℕ) ↪ (ι → ℤ) :=
    ⟨fun n => m + seriesExponent Q.B n, fun _ _ h => Q.seriesExponent_injective (add_left_cancel h)⟩
  let l : (ex →₀ ℕ) →₀ ℤ[T;T⁻¹] := Finsupp.onFinset s
    (fun n => ((halfVariable ^ seriesPairing Q.B Q.Λ n m : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) * P n)
    fun n hn => by_contra fun h => hn (by rw [hs n h, mul_zero])
  refine ⟨l.embDomain e, ?_, fun a => ?_⟩
  · rw [Finsupp.linearCombination_embDomain, Finsupp.linearCombination_apply]
    refine (Finsupp.onFinset_sum _ fun n => zero_smul ℤ[T;T⁻¹] (Q.M (e n))).trans
      (Finset.sum_congr rfl fun n _ => ?_)
    rw [Q.M_mul_M, smul_smul, mul_comm (P n)]
    rfl
  · by_cases ha : a ∈ Set.range e
    · obtain ⟨n, rfl⟩ := ha
      rw [Finsupp.embDomain_apply_self]
      show toRatFunc (_ * _) = weylCoeff Q.B Q.Λ m (toRatFunc ∘ P) (m + seriesExponent Q.B n)
      rw [weylCoeff_apply Q.seriesExponent_injective, map_mul,
        map_units_zpow halfVariable toRatFunc map_halfVariable_eq]
      rfl
    · rw [Finsupp.embDomain_of_notMem_range _ _ _ ha, map_zero, weylCoeff]
      exact (Function.extend_apply' (f := e) _ (0 : (ι → ℤ) → RatFunc ℚ) a ha).symm

/-- The sign of a number with three digits is the sign of the first digit that is not zero. -/
theorem sign_digits {K M x y z : ℤ} (hx : x ≠ 0) (hy : y ∈ Set.Ico 0 K)
    (hz : z ∈ Set.Ioo (-M) M) : (M * (K * x + y) + z).sign = x.sign := by
  have hM : 0 < M := by linarith [hz.1, hz.2]
  have hK : 0 < K := hy.1.trans_lt hy.2
  rcases hx.lt_or_gt with h | h
  · have h₁ : K * x ≤ K * -1 := mul_le_mul_of_nonneg_left (by omega) hK.le
    have h₂ : M * (K * x + y) ≤ M * -1 := mul_le_mul_of_nonneg_left (by linarith [hy.2]) hM.le
    rw [Int.sign_eq_neg_one_of_neg h, Int.sign_eq_neg_one_of_neg (by linarith [hz.2])]
  · have h₁ : K * 1 ≤ K * x := mul_le_mul_of_nonneg_left h hK.le
    have h₂ : M * 1 ≤ M * (K * x + y) := mul_le_mul_of_nonneg_left (by linarith [hy.1]) hM.le
    rw [Int.sign_eq_one_of_pos h, Int.sign_eq_one_of_pos (by linarith [hz.1])]

/-- **One coefficient tells theta functions apart.** Finitely many theta functions `θ j` of
exponents `m j` and an exponent `r` are given. In every seed whose chamber holds `K r + 1`, for `K`
large, there is an exponent at which the coefficient of `θ j` is one if `m j = r` and zero
otherwise. -/
theorem exists_coeff_eq_ite {J : Type*} (s : Finset J) {m : J → ι → ℤ} {θ : J → D}
    (hθ : ∀ j ∈ s, Q.IsThetaFunction (m j) (θ j))
    (hu : ∀ j ∈ s, θ j ∈ Q.quantumUpperClusterAlgebra) (r : ι → ℤ) :
    ∃ K₀ : ℤ, ∀ K, K₀ < K → ∀ (Q' : QuantumSeed halfVariable D ex) (x' : ι → ℤ),
      Relation.ReflTransGen IsTropicalStep (Q, K • r + 1) (Q', x') → (∀ i ∈ ex, 0 ≤ x' i) →
      (∀ j ∈ s, ∃ m' P', Q'.IsPointedExpansion m' P' (θ j)) → ∃ a, ∀ j ∈ s,
        ∀ L : (ι → ℤ) →₀ ℤ[T;T⁻¹], Finsupp.linearCombination ℤ[T;T⁻¹] Q'.M L = θ j →
          L a = if m j = r then 1 else 0 := by
  classical
  obtain ⟨g, hg, -⟩ := existsUnique_isScatteringSeries Q.B Q.Λ Q.Λ_skew
  let N : J → ℤ := fun j => if h : ∃ n, m j + seriesExponent Q.B n = r then
    seriesPairing Q.B Q.Λ h.choose 1 else 0
  obtain ⟨K₀, hK₀⟩ := (s.image N).exists_le
  refine ⟨K₀, fun K hK Q' x' hchain hx' hexp => ?_⟩
  obtain ⟨G, p, hG, -, -, hseen⟩ := exists_isSeenThrough map_halfVariable_eq hchain hx'
  obtain ⟨a, ha⟩ := hG r
  refine ⟨a, fun j hj L hL => ?_⟩
  obtain ⟨P, hP, hPθ⟩ := (hθ j hj).isPointedExpansion
  obtain ⟨m', P', hP'⟩ := hexp j hj
  obtain ⟨L', hL', hcoef⟩ := exists_coeff_eq_weylCoeff hP'.isExpansion
  obtain rfl : L = L' :=
    Q'.linearIndependent_M.finsuppLinearCombination_injective (hL.trans hL'.symm)
  refine eval₂_qUnit_injective ?_
  have hone : ∀ k : ex →₀ ℕ, 0 ≤ seriesPairing Q.B Q.Λ k 1 :=
    seriesPairing_nonneg _ _ fun i => by
      rw [seriesPairing_seed, Pi.one_apply, one_mul]
      exact (Q.compatDiag_pos i).le
  by_cases hn : ∃ n, m j + seriesExponent Q.B n = r
  swap
  · rw [hcoef, hseen 0 le_rfl g hg _ (hu j hj) _ _ _ _ hP.isExpansion hP'.isExpansion,
      Function.comp_apply, ha, weylCoeff, Function.extend_apply' _ _ _ hn, Pi.zero_apply, if_neg,
      map_zero]
    exact fun h => hn ⟨0, by rw [seriesExponent_zero, add_zero, h]⟩
  have hNj : N j = seriesPairing Q.B Q.Λ hn.choose 1 := dif_pos hn
  obtain ⟨n, hn', hNn⟩ : ∃ n, m j + seriesExponent Q.B n = r ∧ seriesPairing Q.B Q.Λ n 1 < K :=
    ⟨_, hn.choose_spec, hNj ▸ (hK₀ _ (Finset.mem_image_of_mem N hj)).trans_lt hK⟩
  have hle : ∀ k ≤ n, seriesPairing Q.B Q.Λ k 1 < K := fun k hk => by
    obtain ⟨l, rfl⟩ := exists_add_of_le hk
    rw [seriesPairing_add] at hNn
    linarith [hone l]
  obtain ⟨M, hM⟩ := ((Finset.HasAntidiagonal.antidiagonal n).image fun q =>
    |seriesPairing Q.B Q.Λ q.1 (G p)|).exists_le
  have hM' : ∀ k ≤ n, |seriesPairing Q.B Q.Λ k (G p)| < M + 1 := fun k hk => by
    obtain ⟨l, hl⟩ := exists_add_of_le hk
    exact Int.lt_add_one_iff.2 (hM _ (Finset.mem_image.2
      ⟨(k, l), Finset.HasAntidiagonal.mem_antidiagonal.2 hl.symm, rfl⟩))
  have hM0 : 0 ≤ M + 1 := (abs_nonneg _).trans (hM' n le_rfl).le
  have hseries : toRatFunc ∘ (fun n => LaurentPolynomial.eval₂ (Int.castRingHom ℤ[T;T⁻¹])
      halfVariable (P n)) = ratSeries P :=
    funext fun n => congrArg toRatFunc (eval₂_halfVariable (P n))
  have hstep : transported Q.B Q.Λ (m j) (leftFactor Q.B Q.Λ r g) (ratSeries P) n =
      seriesOne n := by
    have := (isThetaSeries_iff Q.B Q.Λ (m j) Q.Λ_skew hg _).1 hPθ n
    rw [thetaStep, hn'] at this
    linear_combination this
  have hpair : ∀ k, seriesPairing Q.B Q.Λ k ((M + 1) • (K • r + 1) + G p) =
      (M + 1) * (K * seriesPairing Q.B Q.Λ k r + seriesPairing Q.B Q.Λ k 1) +
        seriesPairing Q.B Q.Λ k (G p) := fun k => by
    rw [seriesPairing_smul_add, seriesPairing_smul_add]
  have hsign := fun k hk (h : seriesPairing Q.B Q.Λ k r ≠ 0) =>
    sign_digits h ⟨hone k, hle k hk⟩ (abs_lt.1 (hM' k hk))
  rw [hcoef, hseen _ hM0 g hg _ (hu j hj) _ _ _ _ hP.isExpansion hP'.isExpansion,
    Function.comp_apply, ha, ← hn', weylCoeff_apply Q.seriesExponent_injective, hseries,
    transported_leftFactor_apply_eq Q.B Q.Λ (m j) Q.Λ_skew hg.1 (ratSeries P), hn', hstep]
  · by_cases h0 : n = 0
    · subst h0
      rw [seriesExponent_zero, add_zero] at hn'
      simp [seriesOne, hn']
    · have hne : m j ≠ r := fun h => h0 <| Q.seriesExponent_injective <| by
        rw [seriesExponent_zero]
        exact add_eq_left.1 (hn'.trans h.symm)
      simp [seriesOne, h0, hne]
  · intro k hk hneg
    rw [hn'] at hneg ⊢
    rw [hpair, ← Int.sign_eq_neg_one_iff_neg, hsign k hk hneg.ne, Int.sign_eq_neg_one_of_neg hneg]
  · intro k hk hpos
    rw [hn'] at hpos ⊢
    rw [hpair, ← Int.sign_eq_one_iff_pos, hsign k hk hpos.ne', Int.sign_eq_one_of_pos hpos]

end FurtherProofs

end
