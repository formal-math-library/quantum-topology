import Canon.Probability.Finite.Basic

open scoped ENNReal

namespace ProbabilityFiniteBasicSanity

open PMF

/-- The fair die, with face `k + 1` at index `k : Fin 6`. -/
noncomputable def die : PMF (Fin 6) := uniformOfFintype (Fin 6)

/-- The outcome `0` of the sample space `{0} ⊆ ℕ`. -/
def z0 : ({0} : Set ℕ) := ⟨0, by simp⟩

/-- The outcome `0` of the sample space `{0, 1} ⊆ ℕ`. -/
def z01 : ({0, 1} : Set ℕ) := ⟨0, by simp⟩

/-- The outcome `1` of the sample space `{1} ⊆ ℕ`. -/
def z1 : ({1} : Set ℕ) := ⟨1, by simp⟩

lemma die_toOuterMeasure (s : Finset (Fin 6)) : die.toOuterMeasure s = s.card / 6 := by
  rw [die, toOuterMeasure_apply_finset]
  simp [div_eq_mul_inv]

/-- Test of `nt-def-probability-distribution-finite-sample-space` (fair die): a probability
distribution on a six-point sample space that gives every outcome the same probability gives
each outcome probability `1/6`.
See more: Shoup, A Computational Introduction to Number Theory and Algebra, §8.1, unnumbered
(opening definition).
Catalogue: nt-def-probability-distribution-finite-sample-space. -/
theorem pmf_fin_six_of_constant (P : PMF (Fin 6)) (h : ∀ a b, P a = P b) (a : Fin 6) :
    P a = 1 / 6 := by
  have h1 : ∑ b : Fin 6, P b = 1 := by rw [← tsum_fintype (L := .unconditional _)]; exact P.tsum_coe
  rw [Finset.sum_congr rfl (fun b _ => h b a), Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at h1
  rw [one_div]
  exact ENNReal.eq_inv_of_mul_eq_one_left (by rw [mul_comm]; exact h1)

/-- Test of `nt-def-uniform-distribution-on-a-finite-set` (fair die): the uniform
distribution on a six-point sample space gives each outcome probability `1/6`.
See more: Shoup, A Computational Introduction to Number Theory and Algebra, Example 8.2.
Catalogue: nt-def-uniform-distribution-on-a-finite-set. -/
theorem uniform_die (a : Fin 6) : uniformOfFintype (Fin 6) a = 1 / 6 := by
  simp [uniformOfFintype_apply]

/-- Test of `nt-def-event-probability-theory` (Example 8.4): under the fair die the event
that the face is odd, `{1, 3, 5}` (indices `{0, 2, 4}`), has probability `1/2`.
See more: Shoup, A Computational Introduction to Number Theory and Algebra, §8.1, unnumbered
(p. 208, prose).
Catalogue: nt-def-event-probability-theory. -/
theorem die_odd : die.toOuterMeasure ↑({0, 2, 4} : Finset (Fin 6)) = 1 / 2 := by
  rw [die_toOuterMeasure, show ({0, 2, 4} : Finset (Fin 6)).card = 3 by decide,
    Nat.cast_ofNat, ENNReal.div_eq_div_iff] <;> norm_num

/-- Test of `nt-def-conditional-probability-distribution` (Example 8.9): conditioning the
uniform distribution on `Ω` on a non-empty event `B` gives the uniform distribution on `B`.
See more: Shoup, A Computational Introduction to Number Theory and Algebra, §8.2, unnumbered.
Catalogue: nt-def-conditional-probability-distribution. -/
theorem filter_uniformOfFintype {Ω : Type*} [Fintype Ω] [Nonempty Ω] (B : Finset Ω)
    (hB : B.Nonempty) (h : ∃ a ∈ (B : Set Ω), a ∈ (uniformOfFintype Ω).support) :
    (uniformOfFintype Ω).filter B h = uniformOfFinset B hB := by
  ext a
  have hsum : ∑' a', (B : Set Ω).indicator (uniformOfFintype Ω) a' =
      (B.card : ℝ≥0∞) / Fintype.card Ω := by
    rw [← toOuterMeasure_apply, toOuterMeasure_uniformOfFintype_apply]
    simp
  rw [filter_apply, hsum]
  by_cases ha : a ∈ B
  · have hc0 : (Fintype.card Ω : ℝ≥0∞) ≠ 0 := by simp
    rw [Set.indicator_of_mem (Finset.mem_coe.2 ha), uniformOfFintype_apply,
      uniformOfFinset_apply_of_mem hB ha,
      ENNReal.inv_div (Or.inl (ENNReal.natCast_ne_top _)) (Or.inl hc0), div_eq_mul_inv,
      ← mul_assoc, ENNReal.inv_mul_cancel hc0 (ENNReal.natCast_ne_top _), one_mul]
  · rw [uniformOfFinset_apply_of_notMem hB ha]
    simp [ha]

/-- Test of `nt-def-bernoulli-trial` (fair coin): the Bernoulli trial with `p = 1/2` gives
success and failure probability `1/2` each.
See more: Shoup, A Computational Introduction to Number Theory and Algebra, §8.1, Example 8.3.
Catalogue: nt-def-bernoulli-trial. -/
theorem bernoulliTrial_fair (p : unitInterval) (hp : (p : ℝ) = 1 / 2) :
    bernoulliTrial p true = 2⁻¹ ∧ bernoulliTrial p false = 2⁻¹ := by
  have h1 : unitInterval.toNNReal p = 2⁻¹ :=
    NNReal.eq (by rw [unitInterval.coe_toNNReal, hp]; norm_num)
  have h2 : unitInterval.toNNReal (unitInterval.symm p) = 2⁻¹ :=
    NNReal.eq (by rw [unitInterval.coe_toNNReal, unitInterval.coe_symm_eq, hp]; norm_num)
  simp [bernoulliTrial, ofFintype_apply, h1, h2]

/-- Degenerate case of `nt-def-bernoulli-trial`: with success probability `p = 1` the trial is
sure success, the point mass at `true`.
See more: Shoup, A Computational Introduction to Number Theory and Algebra, §8.1, Example 8.3.
Catalogue: nt-def-bernoulli-trial. -/
theorem bernoulliTrial_one : bernoulliTrial 1 = PMF.pure true := by
  ext b
  cases b <;> simp [bernoulliTrial, ofFintype_apply, pure_apply, unitInterval.symm_one]

/-- Agreement for `nt-def-bernoulli-trial`: the measure of the Bernoulli trial with success
probability `p` is Mathlib's Bernoulli measure `Ber(true, false, p)`.
See more: Shoup, A Computational Introduction to Number Theory and Algebra, §8.1, Example 8.3.
Catalogue: nt-def-bernoulli-trial. -/
theorem bernoulliTrial_toMeasure (p : unitInterval) :
    (bernoulliTrial p).toMeasure = ProbabilityTheory.bernoulliMeasure true false p := by
  classical
  ext s hs
  rw [toMeasure_apply_fintype, ProbabilityTheory.bernoulliMeasure_apply p hs, Fintype.sum_bool]
  by_cases ht : true ∈ s <;> by_cases hf : false ∈ s <;>
    simp [ht, hf, bernoulliTrial, ofFintype_apply, ← ENNReal.coe_add]

/-- Degenerate case of `nt-con-product-distribution-product-probability-space`: the product of
the point masses at `a` and at `b` is the point mass at `(a, b)`.
See more: Shoup, A Computational Introduction to Number Theory and Algebra, §8.1, unnumbered
(p. 211, two-distribution case; generalized p. 212).
Catalogue: nt-con-product-distribution-product-probability-space. -/
theorem prod_pure_pure {α β : Type*} [Fintype α] [Fintype β] (a : α) (b : β) :
    (PMF.pure a).prod (PMF.pure b) = PMF.pure (a, b) := by
  ext ⟨x, y⟩
  by_cases hx : x = a <;> by_cases hy : y = b <;>
    simp [hx, hy, PMF.prod, ofFintype_apply, pure_apply]

/-- Characterisation of `nt-con-product-distribution-product-probability-space` (independence):
under `P₁ P₂` the rectangle `A ×ˢ B` has probability `P₁[A] · P₂[B]`.
See more: Shoup, A Computational Introduction to Number Theory and Algebra, §8.1, unnumbered
(p. 211, two-distribution case; generalized p. 212).
Catalogue: nt-con-product-distribution-product-probability-space. -/
theorem prod_toOuterMeasure_prod {α β : Type*} [Fintype α] [Fintype β] (P : PMF α) (Q : PMF β)
    (A : Set α) (B : Set β) :
    (P.prod Q).toOuterMeasure (A ×ˢ B) = P.toOuterMeasure A * Q.toOuterMeasure B := by
  rw [toOuterMeasure_apply_fintype, toOuterMeasure_apply_fintype, toOuterMeasure_apply_fintype,
    Fintype.sum_mul_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  by_cases ha : a ∈ A <;> by_cases hb : b ∈ B <;>
    simp [ha, hb, PMF.prod, ofFintype_apply]

/-- Test of `nt-con-product-distribution-product-probability-space` (Example 8.8): `n`
independent fair coin tosses give each of the `2^n` outcomes probability `2^{-n}`.
See more: Shoup, A Computational Introduction to Number Theory and Algebra, §8.1, unnumbered
(p. 211, two-distribution case; generalized p. 212).
Catalogue: nt-con-product-distribution-product-probability-space. -/
theorem pi_fair_coins (n : ℕ) (ω : Fin n → Bool) :
    PMF.pi (fun _ : Fin n => uniformOfFintype Bool) ω = (2 ^ n)⁻¹ := by
  simp [PMF.pi, ofFintype_apply, uniformOfFintype_apply, Finset.prod_const, ENNReal.inv_pow]

/-- Degenerate case of `nt-con-product-distribution-product-probability-space`: over any finite
index, the product of the point masses at `x i` is the point mass at the tuple `x`.
See more: Shoup, A Computational Introduction to Number Theory and Algebra, §8.1, unnumbered
(p. 211, two-distribution case; generalized p. 212).
Catalogue: nt-con-product-distribution-product-probability-space. -/
theorem pi_pure {ι : Type*} [Fintype ι] {Ω : ι → Type*} [∀ i, Fintype (Ω i)]
    (x : ∀ i, Ω i) : PMF.pi (fun i => PMF.pure (x i)) = PMF.pure x := by
  ext ω
  simp only [PMF.pi, ofFintype_apply, pure_apply]
  classical
  by_cases h : ω = x
  · subst h
    simp
  · obtain ⟨i, hi⟩ : ∃ i, ω i ≠ x i := not_forall.1 fun hc => h (funext hc)
    rw [if_neg h]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

/-- Instance of `nt-def-essentially-equal-probability-distributions`: the sure outcome `0` on
the sample space `{0}` is essentially equal to the sure outcome `0` on the larger sample space
`{0, 1}`.
See more: Shoup, A Computational Introduction to Number Theory and Algebra, §8.1, unnumbered
(p. 212, prose, continues onto next page).
Catalogue: nt-def-essentially-equal-probability-distributions. -/
theorem essentiallyEqual_pure_zero : EssentiallyEqual (PMF.pure z0) (PMF.pure z01) := by
  refine ⟨?_, ?_⟩
  · rw [support_pure, support_pure, Set.image_singleton, Set.image_singleton]
    rfl
  · intro ω ω' h hs
    rw [mem_support_pure_iff] at hs
    subst hs
    have : ω' = z01 := Subtype.ext h.symm
    subst this
    simp

/-- Non-instance of `nt-def-essentially-equal-probability-distributions`: the sure outcome `0`
on the sample space `{0}` and the sure outcome `1` on the sample space `{1}` are not
essentially equal.
See more: Shoup, A Computational Introduction to Number Theory and Algebra, §8.1, unnumbered
(p. 212, prose, continues onto next page).
Catalogue: nt-def-essentially-equal-probability-distributions. -/
theorem not_essentiallyEqual_pure_zero_one : ¬ EssentiallyEqual (PMF.pure z0) (PMF.pure z1) := by
  rintro ⟨h, -⟩
  rw [support_pure, support_pure, Set.image_singleton, Set.image_singleton] at h
  have h01 := Set.singleton_eq_singleton_iff.1 h
  simp [z0, z1] at h01

/-- Test of `nt-def-conditional-probability` (Example 8.10): under the fair die, the
probability that the face is at most `2` given that it is odd is `1/3`.
See more: Shoup, A Computational Introduction to Number Theory and Algebra, §8.2, unnumbered.
Catalogue: nt-def-conditional-probability. -/
theorem die_condProb :
    die.condProb ↑({0, 1} : Finset (Fin 6)) ↑({0, 2, 4} : Finset (Fin 6)) = 1 / 3 := by
  rw [condProb, ← Finset.coe_inter, die_toOuterMeasure, die_toOuterMeasure,
    show (({0, 1} : Finset (Fin 6)) ∩ {0, 2, 4}).card = 1 by decide,
    show ({0, 2, 4} : Finset (Fin 6)).card = 3 by decide, Nat.cast_one, Nat.cast_ofNat,
    ENNReal.div_eq_div_iff]
  · rw [mul_one, ← mul_div_assoc, mul_one]
  all_goals simp [ENNReal.div_eq_top]

/-- Agreement for `nt-def-conditional-probability`: when `P[B] ≠ 0`, `P[A | B]` is the
probability of `A` under the conditional distribution `P.filter B` (Shoup's
`∑_{ω ∈ A} P(ω | B)`).
See more: Shoup, A Computational Introduction to Number Theory and Algebra, §8.2, unnumbered.
Catalogue: nt-def-conditional-probability. -/
theorem condProb_eq_filter {α : Type*} (P : PMF α) (A B : Set α)
    (h : ∃ a ∈ B, a ∈ P.support) : P.condProb A B = (P.filter B h).toOuterMeasure A := by
  rw [condProb, toOuterMeasure_apply, toOuterMeasure_apply, toOuterMeasure_apply,
    div_eq_mul_inv, ← ENNReal.tsum_mul_right]
  refine tsum_congr fun x => ?_
  by_cases hA : x ∈ A <;> by_cases hB : x ∈ B <;> simp [hA, hB]

/-- Degenerate case of `nt-def-conditional-probability`: when `P[B] = 0` (where Shoup leaves
`P[A | B]` undefined) the value is `0`.
See more: Shoup, A Computational Introduction to Number Theory and Algebra, §8.2, unnumbered.
Catalogue: nt-def-conditional-probability. -/
theorem condProb_of_null {α : Type*} (P : PMF α) (A B : Set α) (hB : P.toOuterMeasure B = 0) :
    P.condProb A B = 0 := by
  rw [condProb, hB, MeasureTheory.measure_mono_null Set.inter_subset_right hB, ENNReal.zero_div]

end ProbabilityFiniteBasicSanity
