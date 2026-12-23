import Canon.Probability.Finite.RandomVariable
import Mathlib.Probability.Distributions.Binomial

open scoped ENNReal

namespace ProbabilityFiniteRandomVariableSanity

open PMF

/-- The fair die, with face `k + 1` at index `k : Fin 6`. -/
noncomputable def die : PMF (Fin 6) := uniformOfFintype (Fin 6)

/-- Two fair dice (Shoup, Example 8.16). -/
noncomputable def dice : PMF (Fin 6 × Fin 6) := uniformOfFintype (Fin 6 × Fin 6)

/-- The value `s ∈ {1, …, 6}` of the first die. -/
def face₁ (ω : Fin 6 × Fin 6) : ℕ := (ω.1 : ℕ) + 1

/-- The value `t ∈ {1, …, 6}` of the second die. -/
def face₂ (ω : Fin 6 × Fin 6) : ℕ := (ω.2 : ℕ) + 1

lemma six_mul_inv_thirtySix : (6 : ℝ≥0∞) * (36 : ℝ≥0∞)⁻¹ = 6⁻¹ := by
  rw [show (36 : ℝ≥0∞) = 6 * 6 by norm_num, ENNReal.mul_inv (Or.inl (by norm_num))
    (Or.inl (by norm_num)), ← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num),
    one_mul]

lemma toOuterMeasure_preimage_singleton {α β : Type*} (P : PMF α) (X : α → β) (b : β) :
    P.toOuterMeasure (X ⁻¹' {b}) = P.map X b := by
  rw [← toOuterMeasure_map_apply, toOuterMeasure_apply_singleton]

/-- Test of `nt-def-random-variable` (Example 8.16): the value `X(s, t) = s` of the first of
two dice is a random variable with image `{1, …, 6}`.
See more: Shoup, A Computational Introduction to Number Theory and Algebra, §8.3, unnumbered.
Catalogue: nt-def-random-variable. -/
theorem range_face₁ : Set.range face₁ = Set.Icc 1 6 := by
  ext n
  constructor
  · rintro ⟨⟨a, b⟩, rfl⟩
    simp only [face₁, Set.mem_Icc]
    omega
  · rintro ⟨h1, h6⟩
    exact ⟨(⟨n - 1, by omega⟩, 0), by simp only [face₁]; omega⟩

/-- Test of `nt-def-distribution-of-a-random-variable` (Example 8.16): the distribution of
the first of two dice is the uniform distribution on the six faces.
See more: Shoup, A Computational Introduction to Number Theory and Algebra, §8.3, unnumbered.
Catalogue: nt-def-distribution-of-a-random-variable. -/
theorem dice_map_fst : dice.map Prod.fst = uniformOfFintype (Fin 6) := by
  ext a
  rw [map_apply, tsum_fintype, Fintype.sum_prod_type]
  simp only [dice, uniformOfFintype_apply, Fintype.card_prod, Fintype.card_fin]
  norm_num [six_mul_inv_thirtySix]

/-- Test of `nt-con-combining-random-variables` (Example 8.18): for two dice, the random
variable `Z = X + Y` giving the sum of the two faces takes the value `7` with probability
`1/6`.
See more: Shoup, A Computational Introduction to Number Theory and Algebra, §8.3, unnumbered.
Catalogue: nt-con-combining-random-variables. -/
theorem dice_map_add_seven : dice.map (face₁ + face₂) 7 = 6⁻¹ := by
  rw [← toOuterMeasure_preimage_singleton,
    show (face₁ + face₂) ⁻¹' {7} = ↑(Finset.univ.filter fun ω => face₁ ω + face₂ ω = 7) by
      ext ω; simp, toOuterMeasure_apply_finset]
  simp only [dice, uniformOfFintype_apply, Fintype.card_prod, Fintype.card_fin,
    Finset.sum_const, nsmul_eq_mul,
    show (Finset.univ.filter fun ω => face₁ ω + face₂ ω = 7).card = 6 by decide]
  norm_num [six_mul_inv_thirtySix]

/-- Test of `nt-def-indicator-random-variable` (Example 8.17): the indicator variable `X` of
an event `A` has the distribution of a Bernoulli trial, `P[X = 1] = P[A]` and
`P[X = 0] = 1 - P[A]`, and the indicator variable of the whole sample space is the constant `1`.
See more: Shoup, A Computational Introduction to Number Theory and Algebra, Example 8.17.
Catalogue: nt-def-indicator-random-variable. -/
theorem indicator_distribution {α : Type*} (P : PMF α) (A : Set α) :
    P.map (A.indicator 1 : α → ℕ) 1 = P.toOuterMeasure A ∧
      P.map (A.indicator 1 : α → ℕ) 0 = 1 - P.toOuterMeasure A ∧
      (Set.univ : Set α).indicator (1 : α → ℕ) = 1 := by
  have h1 : (A.indicator 1 : α → ℕ) ⁻¹' {1} = A := by
    ext ω; by_cases h : ω ∈ A <;> simp [h]
  have h0 : (A.indicator 1 : α → ℕ) ⁻¹' {0} = Aᶜ := by
    ext ω; by_cases h : ω ∈ A <;> simp [h]
  have hsum : P.toOuterMeasure A + P.toOuterMeasure Aᶜ = 1 := by
    rw [toOuterMeasure_apply, toOuterMeasure_apply, ← ENNReal.tsum_add]
    simp_rw [Set.indicator_self_add_compl_apply]
    exact P.tsum_coe
  refine ⟨?_, ?_, Set.indicator_univ _⟩
  · rw [← toOuterMeasure_preimage_singleton, h1]
  · rw [← toOuterMeasure_preimage_singleton, h0]
    refine ENNReal.eq_sub_of_add_eq
      (ne_top_of_le_ne_top ENNReal.one_ne_top (hsum ▸ le_self_add)) ?_
    rw [add_comm, hsum]

/-- Instance of `nt-def-essentially-equal-distributions-of-random-variables`: random variables
with different images can have essentially equal distributions. `X` takes the values `5` and
`7` on a space where the point giving `7` has probability `0`; `Y` is the constant `5`.
See more: Shoup, A Computational Introduction to Number Theory and Algebra, §8.3, unnumbered
(p. 222).
Catalogue: nt-def-essentially-equal-distributions-of-random-variables. -/
theorem identDistrib_of_ne_range :
    IdentDistrib (PMF.pure (0 : Fin 2)) ![5, 7] (PMF.pure ()) (fun _ => (5 : ℕ)) ∧
      Set.range ![(5 : ℕ), 7] ≠ Set.range (fun _ : Unit => (5 : ℕ)) := by
  refine ⟨fun s => ?_, fun h => ?_⟩
  · rw [toOuterMeasure_pure_apply, toOuterMeasure_pure_apply]
    simp
  · have h7 : (7 : ℕ) ∈ Set.range (fun _ : Unit => (5 : ℕ)) := h ▸ ⟨1, rfl⟩
    simp at h7

/-- Characterisation of `nt-def-essentially-equal-distributions-of-random-variables`: `X` and
`Y` have essentially equal distributions exactly when their distributions `P.map X` and
`Q.map Y` are equal as distributions on the common codomain.
See more: Shoup, A Computational Introduction to Number Theory and Algebra, §8.3, unnumbered
(p. 222).
Catalogue: nt-def-essentially-equal-distributions-of-random-variables. -/
theorem identDistrib_iff_map_eq {α β γ : Type*} (P : PMF α) (X : α → γ) (Q : PMF β)
    (Y : β → γ) : IdentDistrib P X Q Y ↔ P.map X = Q.map Y := by
  simp only [IdentDistrib, toOuterMeasure_preimage_singleton]
  exact ⟨fun h => PMF.ext h, fun h s => by rw [h]⟩

/-- Non-instance of `nt-def-essentially-equal-distributions-of-random-variables`: the outcome
of a fair coin and the sure outcome `true` do not have essentially equal distributions.
See more: Shoup, A Computational Introduction to Number Theory and Algebra, §8.3, unnumbered
(p. 222).
Catalogue: nt-def-essentially-equal-distributions-of-random-variables. -/
theorem not_identDistrib_coin_pure :
    ¬ IdentDistrib (uniformOfFintype Bool) id (PMF.pure true) id := by
  intro h
  have hf := h false
  rw [Set.preimage_id, toOuterMeasure_apply_singleton,
    toOuterMeasure_apply_singleton, uniformOfFintype_apply, pure_apply_of_ne _ _ (by decide)]
    at hf
  simp at hf

/-- Test of `nt-def-uniformly-distributed-random-variable` (Example 8.16): for two dice, the
first die `X` is uniformly distributed over the six faces, and the pair `(X, Y)` is uniformly
distributed over the 36 pairs of faces.
See more: Shoup, A Computational Introduction to Number Theory and Algebra, §8.3, unnumbered
(p. 222).
Catalogue: nt-def-uniformly-distributed-random-variable. -/
theorem isUniform_dice :
    IsUniform dice Prod.fst Finset.univ ∧
      IsUniform dice (Function.prod Prod.fst Prod.snd) Finset.univ := by
  refine ⟨⟨Finset.univ_nonempty, dice_map_fst⟩, ⟨Finset.univ_nonempty, ?_⟩⟩
  rw [show Function.prod (Prod.fst : Fin 6 × Fin 6 → Fin 6) Prod.snd = id from rfl, map_id]
  rfl

/-- Degenerate case of `nt-def-uniformly-distributed-random-variable`: no random variable is
uniformly distributed over the empty set.
See more: Shoup, A Computational Introduction to Number Theory and Algebra, §8.3, unnumbered
(p. 222).
Catalogue: nt-def-uniformly-distributed-random-variable. -/
theorem not_isUniform_empty {α β : Type*} (P : PMF α) (X : α → β) : ¬ IsUniform P X ∅ :=
  fun ⟨hs, _⟩ => Finset.not_nonempty_empty hs

/-- Non-instance of `nt-def-uniformly-distributed-random-variable`: the face of a fair die is
not uniformly distributed over `{1, 2}` (indices `{0, 1}`), although it gives both faces the
same probability: it also takes other values.
See more: Shoup, A Computational Introduction to Number Theory and Algebra, §8.3, unnumbered
(p. 222).
Catalogue: nt-def-uniformly-distributed-random-variable. -/
theorem not_isUniform_die_pair : ¬ IsUniform die id {0, 1} := by
  rintro ⟨hs, h⟩
  have h2 := DFunLike.congr_fun h 2
  rw [map_id, die, uniformOfFintype_apply, uniformOfFinset_apply_of_notMem hs (by decide)] at h2
  simp at h2

/-- For `n = 1` the binomial distribution is the
Bernoulli trial, `P[X = 1] = p` and `P[X = 0] = q`.
See more: Shoup, A Computational Introduction to Number Theory and Algebra, §8.3, unnumbered,
prose (p. 223).
Catalogue: nt-def-binomial-distribution. -/
theorem binomialDist_one (p : unitInterval) :
    binomialDist 1 p 1 = bernoulliTrial p true ∧ binomialDist 1 p 0 = bernoulliTrial p false := by
  simp only [binomialDist, map_apply, tsum_fintype]
  rw [← (Equiv.funUnique (Fin 1) Bool).symm.sum_comp,
    ← (Equiv.funUnique (Fin 1) Bool).symm.sum_comp, Fintype.sum_bool, Fintype.sum_bool]
  simp [PMF.pi, ofFintype_apply]

/-- Degenerate case of `nt-def-binomial-distribution`: with `n = 0` repetitions the number of
successes is `0` surely.
See more: Shoup, A Computational Introduction to Number Theory and Algebra, §8.3, unnumbered,
prose (p. 223).
Catalogue: nt-def-binomial-distribution. -/
theorem binomialDist_zero (p : unitInterval) : binomialDist 0 p = PMF.pure 0 := by
  ext k
  simp [binomialDist, map_apply, tsum_fintype, PMF.pi, ofFintype_apply, pure_apply]

/-- Degenerate case of `nt-def-binomial-distribution`: with success probability `p = 1` every
one of the `n` trials succeeds, so the number of successes is `n` surely.
See more: Shoup, A Computational Introduction to Number Theory and Algebra, §8.3, unnumbered,
prose (p. 223).
Catalogue: nt-def-binomial-distribution. -/
theorem binomialDist_one_prob (n : ℕ) : binomialDist n 1 = PMF.pure n := by
  have hB : bernoulliTrial 1 = PMF.pure true := by
    ext b
    cases b <;> simp [bernoulliTrial, ofFintype_apply, pure_apply, unitInterval.symm_one]
  have hpi : PMF.pi (fun _ : Fin n => PMF.pure true) = PMF.pure fun _ => true := by
    ext ω
    simp only [PMF.pi, ofFintype_apply, pure_apply]
    by_cases h : ω = fun _ => true
    · subst h
      simp
    · obtain ⟨i, hi⟩ : ∃ i, ω i ≠ true := not_forall.1 fun hc => h (funext hc)
      rw [if_neg h]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)
  rw [binomialDist, hB, hpi, pure_map]
  simp

/-- The number of outcomes `ω : Fin n → Bool` of `n` trials with exactly `k` successes is
`C(n, k)`: the set of successful trials is a `k`-element subset of `Fin n`. -/
lemma card_filter_card_filter_eq (n k : ℕ) :
    (Finset.univ.filter fun ω : Fin n → Bool =>
      (Finset.univ.filter (ω · = true)).card = k).card = n.choose k := by
  classical
  have h : (Finset.univ.filter fun ω : Fin n → Bool =>
      (Finset.univ.filter (ω · = true)).card = k).card =
        (Finset.powersetCard k (Finset.univ : Finset (Fin n))).card := by
    refine Finset.card_nbij' (fun ω => Finset.univ.filter (ω · = true))
      (fun s i => decide (i ∈ s)) ?_ ?_ ?_ ?_
    · intro ω hω
      simpa [Finset.mem_powersetCard] using hω
    · intro s hs
      simpa [Finset.mem_powersetCard] using hs
    · intro ω _
      funext i
      simp
    · intro s _
      ext i
      simp
  rw [h, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- Characterisation of `nt-def-binomial-distribution`: the number of successes `X` among `n`
Bernoulli trials with success probability `p` satisfies `P[X = k] = C(n, k) p^k q^{n-k}` with
`q = 1 - p`. For `k > n` both sides are `0`, since `C(n, k) = 0`.
See more: Shoup, A Computational Introduction to Number Theory and Algebra, §8.3, unnumbered,
prose (p. 223).
Catalogue: nt-def-binomial-distribution. -/
theorem binomialDist_apply (n k : ℕ) (p : unitInterval) :
    binomialDist n p k =
      ENNReal.ofReal ((n.choose k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (n - k)) := by
  classical
  have hp : ENNReal.ofReal (p : ℝ) = (unitInterval.toNNReal p : ℝ≥0∞) :=
    ENNReal.ofReal_eq_coe_nnreal _
  have hq : ENNReal.ofReal (1 - (p : ℝ)) =
      (unitInterval.toNNReal (unitInterval.symm p) : ℝ≥0∞) := by
    rw [← unitInterval.coe_symm_eq]
    exact ENNReal.ofReal_eq_coe_nnreal _
  have hterm : ∀ ω : Fin n → Bool, (PMF.pi fun _ : Fin n => bernoulliTrial p) ω =
      ENNReal.ofReal p ^ (Finset.univ.filter (ω · = true)).card *
        ENNReal.ofReal (1 - p) ^ (n - (Finset.univ.filter (ω · = true)).card) := by
    intro ω
    simp only [PMF.pi, ofFintype_apply, bernoulliTrial, Bool.cond_eq_ite]
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const, hp, hq]
    congr 2
    have h := Finset.card_filter_add_card_filter_not (s := Finset.univ) (ω · = true)
    rw [Finset.card_univ, Fintype.card_fin] at h
    omega
  rw [binomialDist, map_apply, tsum_fintype]
  simp_rw [eq_comm (a := k)]
  rw [← Finset.sum_filter]
  rw [Finset.sum_congr rfl fun ω hω => by
    rw [hterm, (Finset.mem_filter.1 hω).2]]
  rw [Finset.sum_const, card_filter_card_filter_eq, nsmul_eq_mul,
    ENNReal.ofReal_mul (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg p.2.1 _)),
    ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ENNReal.ofReal_natCast, ENNReal.ofReal_pow p.2.1,
    ENNReal.ofReal_pow (unitInterval.one_minus_nonneg p), mul_assoc]

/-- Characterisation of `nt-def-binomial-distribution`: agreement with Mathlib. As a measure on
`ℕ`, the binomial distribution is Mathlib's `ProbabilityTheory.binomial n p` (`Bin(n, p)`).
See more: Shoup, A Computational Introduction to Number Theory and Algebra, §8.3, unnumbered,
prose (p. 223).
Catalogue: nt-def-binomial-distribution. -/
theorem binomialDist_toMeasure (n : ℕ) (p : unitInterval) :
    (binomialDist n p).toMeasure = ProbabilityTheory.binomial n p := by
  refine MeasureTheory.Measure.ext_of_singleton fun k => ?_
  rw [toMeasure_apply_singleton _ _ (measurableSet_singleton k), binomialDist_apply,
    ProbabilityTheory.binomial_singleton]

/-- Characterisation of `nt-def-conditional-distribution`: the conditional distribution of `X`
given `B` gives `s` the conditional probability `P[X = s | B]`.
See more: Shoup, A Computational Introduction to Number Theory and Algebra, §8.3, unnumbered,
prose (p. 224).
Catalogue: nt-def-conditional-distribution. -/
theorem condDistrib_apply_eq_condProb {α β : Type*} (P : PMF α) (B : Set α)
    (h : ∃ a ∈ B, a ∈ P.support) (X : α → β) (s : β) :
    condDistrib P B h X s = P.condProb (X ⁻¹' {s}) B := by
  rw [condDistrib, ← toOuterMeasure_preimage_singleton]
  symm
  rw [condProb, toOuterMeasure_apply, toOuterMeasure_apply, toOuterMeasure_apply,
    div_eq_mul_inv, ← ENNReal.tsum_mul_right]
  refine tsum_congr fun x => ?_
  by_cases hA : x ∈ X ⁻¹' {s} <;> by_cases hB : x ∈ B <;> simp [hA, hB]

/-- Degenerate case of `nt-def-conditional-distribution`: given the event `X = s`, the
conditional distribution of `X` is the point mass at `s`.
See more: Shoup, A Computational Introduction to Number Theory and Algebra, §8.3, unnumbered,
prose (p. 224).
Catalogue: nt-def-conditional-distribution. -/
theorem condDistrib_preimage_self {α β : Type*} (P : PMF α) (X : α → β) (s : β)
    (h : ∃ a ∈ X ⁻¹' {s}, a ∈ P.support) : condDistrib P (X ⁻¹' {s}) h X = PMF.pure s := by
  ext c
  rw [condDistrib, map_apply, pure_apply]
  by_cases hc : c = s
  · subst hc
    rw [if_pos rfl, ← (P.filter _ h).tsum_coe]
    refine tsum_congr fun a => ?_
    split_ifs with ha
    · rfl
    · exact (filter_apply_eq_zero_of_notMem h fun h' => ha h'.symm).symm
  · rw [if_neg hc]
    refine ENNReal.tsum_eq_zero.2 fun a => ?_
    split_ifs with ha
    · exact filter_apply_eq_zero_of_notMem h fun h' => hc (ha.trans h')
    · rfl

/-- Degenerate case of `nt-def-conditional-distribution`: conditioning on the whole sample
space gives the (unconditional) distribution of `X`.
See more: Shoup, A Computational Introduction to Number Theory and Algebra, §8.3, unnumbered,
prose (p. 224).
Catalogue: nt-def-conditional-distribution. -/
theorem condDistrib_univ {α β : Type*} (P : PMF α) (h : ∃ a ∈ Set.univ, a ∈ P.support)
    (X : α → β) : condDistrib P Set.univ h X = P.map X := by
  have hf : P.filter Set.univ h = P := by
    ext a
    simp [filter_apply]
  rw [condDistrib, hf]

end ProbabilityFiniteRandomVariableSanity
