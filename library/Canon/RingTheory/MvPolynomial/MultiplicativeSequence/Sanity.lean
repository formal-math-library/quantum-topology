import Canon.RingTheory.MvPolynomial.MultiplicativeSequence
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Canon.RingTheory.MvPolynomial.Symmetric.Partition

open MvPolynomial

namespace MultiplicativeSequenceSanity

/-- The partition `1 + 1 + 1 + 1` of `4`. -/
def p1111 : Nat.Partition 4 := ⟨{1, 1, 1, 1}, by intro i hi; simp at hi; omega, rfl⟩

/-- The partition `1 + 1 + 2` of `4`. -/
def p211 : Nat.Partition 4 := ⟨{2, 1, 1}, by intro i hi; simp at hi; omega, rfl⟩

/-- The partition `2 + 2` of `4`. -/
def p22 : Nat.Partition 4 := ⟨{2, 2}, by intro i hi; simp at hi; omega, rfl⟩

/-- The partition `1 + 3` of `4`. -/
def p31 : Nat.Partition 4 := ⟨{3, 1}, by intro i hi; simp at hi; omega, rfl⟩

/-- The partition `4` of `4`. -/
def p4 : Nat.Partition 4 := ⟨{4}, by intro i hi; simp at hi; omega, rfl⟩

/-- The integer `4` has exactly five partitions, `1+1+1+1, 1+1+2, 2+2, 1+3, 4`. -/
theorem card_partition_four : Fintype.card (Nat.Partition 4) = 5 := by
  have key : ∀ μ : Nat.Partition 4,
      μ ∈ ({p1111, p211, p22, p31, p4} : Finset (Nat.Partition 4)) := by
    rintro ⟨parts, hpos, hsum⟩
    obtain ⟨l, rfl⟩ : ∃ l : List ℕ, (l : Multiset ℕ) = parts := Quot.exists_rep parts
    have hpos' : ∀ i ∈ l, 0 < i := fun i hi => hpos (Multiset.mem_coe.mpr hi)
    have hsum' : l.sum = 4 := by rw [← Multiset.sum_coe]; exact hsum
    simp only [Finset.mem_insert, Finset.mem_singleton, Nat.Partition.ext_iff]
    rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, l⟩⟩⟩⟩⟩
    · simp at hsum'
    · simp at hsum'; subst hsum'; decide
    · have := hpos' a (by simp); have := hpos' b (by simp); simp at hsum'
      rcases (by omega : (a = 1 ∧ b = 3) ∨ (a = 2 ∧ b = 2) ∨ (a = 3 ∧ b = 1)) with
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
    · have := hpos' a (by simp); have := hpos' b (by simp); have := hpos' c (by simp)
      simp at hsum'
      rcases (by omega : (a = 2 ∧ b = 1 ∧ c = 1) ∨ (a = 1 ∧ b = 2 ∧ c = 1) ∨
          (a = 1 ∧ b = 1 ∧ c = 2)) with
        ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> decide
    · have := hpos' a (by simp); have := hpos' b (by simp); have := hpos' c (by simp)
      have := hpos' d (by simp); simp at hsum'
      obtain ⟨rfl, rfl, rfl, rfl⟩ : a = 1 ∧ b = 1 ∧ c = 1 ∧ d = 1 := by omega
      decide
    · have := hpos' a (by simp); have := hpos' b (by simp); have := hpos' c (by simp)
      have := hpos' d (by simp); have := hpos' e (by simp); simp at hsum'; omega
  rw [← Finset.card_univ, ← Finset.eq_univ_of_forall key]
  decide

/-- The identity sequence `K_n = x_n` (`K₀ = 1`) of Milnor–Stasheff's Example 1 with `λ = 1`. -/
noncomputable def idSeq : (n : ℕ) → MvPolynomial (Fin n) ℚ
  | 0 => 1
  | n + 1 => X (Fin.last n)

/-- The identity sequence takes every element with leading term `1` to itself: `K(a) = a`. -/
theorem evalPolySeq_idSeq {A : Type} [CommRing A] [Algebra ℚ A] (a : PowerSeries A)
    (ha : PowerSeries.constantCoeff a = 1) : PowerSeries.evalPolySeq idSeq a = a := by
  ext n
  rw [PowerSeries.evalPolySeq, PowerSeries.coeff_mk]
  rcases n with _ | n
  · rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, ha]
    exact map_one _
  · simp [idSeq]

/-- Test (Example 1, `λ = 1`): the identity sequence `K_n = x_n`, for which `K(a) = a`, is a
multiplicative sequence. -/
theorem exists_multiplicativeSequence_idSeq :
    ∃ K : MultiplicativeSequence ℚ, ∀ n, K.poly (n + 1) = X (Fin.last n) := by
  refine ⟨⟨idSeq, rfl, fun n => ?_, fun A _ _ a b ha hb => ?_⟩, fun n => rfl⟩
  · rcases n with _ | n
    · exact isWeightedHomogeneous_of_isEmpty ℚ (fun i : Fin 0 => (i : ℕ) + 1) (idSeq 0)
    · have h := isWeightedHomogeneous_X ℚ (fun i : Fin (n + 1) => (i : ℕ) + 1) (Fin.last n)
      simp only [Fin.val_last] at h
      exact h
  · rw [evalPolySeq_idSeq _ (by rw [map_mul, ha, hb, one_mul]), evalPolySeq_idSeq _ ha,
      evalPolySeq_idSeq _ hb]

/-- Non-instance: the zero sequence (`K(ab) = 0 = K(a) K(b)` trivially) is not a multiplicative
sequence, because `K₀ = 1`. -/
theorem not_exists_poly_eq_zero : ¬ ∃ K : MultiplicativeSequence ℚ, K.poly = fun _ => 0 := by
  rintro ⟨K, hK⟩
  have h := K.poly_zero
  rw [hK] at h
  exact zero_ne_one h

/-- Non-instance: no multiplicative sequence has `K₂ = x₁` (the multiplicative `K(a) = a(t²)`
has), because `K₂` is homogeneous of degree `2`. -/
theorem not_exists_poly_two_eq_X_zero : ¬ ∃ K : MultiplicativeSequence ℚ, K.poly 2 = X 0 := by
  rintro ⟨K, hK⟩
  have h2 := K.isWeightedHomogeneous 2
  rw [hK] at h2
  have h1 := isWeightedHomogeneous_X ℚ (fun i : Fin 2 => (i : ℕ) + 1) 0
  have := IsWeightedHomogeneous.inj_right (X_ne_zero _) h2 h1
  simp at this

/-- The partition `1 + 1 + ⋯ + 1` of `n`. -/
def ones (n : ℕ) : n.Partition where
  parts := Multiset.replicate n 1
  parts_pos hi := by rw [Multiset.eq_of_mem_replicate hi]; exact Nat.one_pos
  parts_sum := by simp

/-- A partition all of whose parts are `1` is `1 + ⋯ + 1`. -/
theorem eq_ones {n : ℕ} (μ : n.Partition) (h : ∀ p ∈ μ.parts, p = 1) : μ = ones n := by
  ext1
  have hr := Multiset.eq_replicate_card.mpr h
  have hc : Multiset.card μ.parts = n := by
    have := μ.parts_sum
    rw [hr, Multiset.sum_replicate, smul_eq_mul, mul_one] at this
    exact this
  rw [hr, hc]
  rfl

/-- Every partition of `2` is `2` or `1 + 1`. -/
theorem partition_two_cases (μ : Nat.Partition 2) :
    μ = Nat.Partition.indiscrete 2 ∨ μ = ones 2 := by
  obtain ⟨parts, hpos, hsum⟩ := μ
  obtain ⟨l, rfl⟩ : ∃ l : List ℕ, (l : Multiset ℕ) = parts := Quot.exists_rep parts
  have hpos' : ∀ i ∈ l, 0 < i := fun i hi => hpos (Multiset.mem_coe.mpr hi)
  have hsum' : l.sum = 2 := by rw [← Multiset.sum_coe]; exact hsum
  simp only [Nat.Partition.ext_iff]
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩
  · simp at hsum'
  · simp at hsum'; subst hsum'; decide
  · have := hpos' a (by simp); have := hpos' b (by simp); simp at hsum'
    obtain ⟨rfl, rfl⟩ : a = 1 ∧ b = 1 := by omega
    decide
  · have := hpos' a (by simp); have := hpos' b (by simp); have := hpos' c (by simp)
    simp at hsum'; omega

/-- `Σ t₁ ⋯ t_n = t₁ ⋯ t_n`: the monomial symmetric function of `1 + ⋯ + 1` in `n` variables. -/
theorem msymm_ones (R : Type*) [CommRing R] (n : ℕ) :
    msymm (Fin n) R (ones n) = ∏ i, X i := by
  let s₀ : Sym (Fin n) n := ⟨Finset.univ.val, by simp⟩
  have hs₀ : Nat.Partition.ofSym s₀ = ones n := by
    ext1
    show (Finset.univ.val : Multiset (Fin n)).dedup.map
      (fun a => Multiset.count a Finset.univ.val) = Multiset.replicate n 1
    rw [Multiset.dedup_eq_self.mpr Finset.univ.nodup,
      Multiset.map_congr rfl fun a ha => Multiset.count_eq_one_of_mem Finset.univ.nodup ha,
      Multiset.map_const', Finset.card_val, Finset.card_univ, Fintype.card_fin]
  have huniq : ∀ x : {a : Sym (Fin n) n // Nat.Partition.ofSym a = ones n}, x = ⟨s₀, hs₀⟩ := by
    rintro ⟨x, hx⟩
    apply Subtype.ext
    apply Sym.ext
    have hcount : ∀ a ∈ (x : Multiset (Fin n)), Multiset.count a x = 1 := by
      intro a ha
      have hmem : Multiset.count a (x : Multiset (Fin n)) ∈
          (x : Multiset (Fin n)).dedup.map (fun b => Multiset.count b x) :=
        Multiset.mem_map_of_mem _ (Multiset.mem_dedup.mpr ha)
      have hp : (x : Multiset (Fin n)).dedup.map (fun b => Multiset.count b x) =
          Multiset.replicate n 1 := congrArg Nat.Partition.parts hx
      rw [hp] at hmem
      exact Multiset.eq_of_mem_replicate hmem
    have hnd : (x : Multiset (Fin n)).Nodup := Multiset.nodup_iff_count_le_one.mpr fun a => by
      by_cases ha : a ∈ (x : Multiset (Fin n))
      · exact (hcount a ha).le
      · rw [Multiset.count_eq_zero.mpr ha]; exact zero_le_one
    have hfin : (⟨x, hnd⟩ : Finset (Fin n)) = Finset.univ :=
      Finset.eq_univ_of_card _ (by rw [Finset.card_mk, Fintype.card_fin]; exact x.2)
    exact congrArg Finset.val hfin
  rw [msymm, Fintype.sum_eq_single ⟨s₀, hs₀⟩ fun x hx => absurd (huniq x) hx]
  rfl

/-- `e_n(t₁, …, t_n) = t₁ ⋯ t_n`. -/
theorem esymm_fin_self (R : Type*) [CommRing R] (n : ℕ) : esymm (Fin n) R n = ∏ i, X i := by
  have h := Finset.powersetCard_self (Finset.univ : Finset (Fin n))
  rw [Finset.card_univ, Fintype.card_fin] at h
  simp [esymm, h]

/-- `Σ t₁² = t₁² + t₂²` in two variables. -/
theorem msymm_fin_two_indiscrete :
    msymm (Fin 2) ℚ (Nat.Partition.indiscrete 2) = X 0 ^ 2 + X 1 ^ 2 := by
  rw [msymm, ← Finset.sum_subtype
    (Finset.univ.filter fun a : Sym (Fin 2) 2 => Nat.Partition.ofSym a = .indiscrete 2)
    (by simp) (fun a : Sym (Fin 2) 2 => (a.1.map X).prod)]
  have : (Finset.univ.filter fun a : Sym (Fin 2) 2 => Nat.Partition.ofSym a = .indiscrete 2) =
      {Sym.replicate 2 0, Sym.replicate 2 1} := by decide
  rw [this, Finset.sum_pair (by decide)]
  simp [Sym.coe_replicate, sq]

/-- Inverting the fundamental theorem: for a symmetric `S`, the polynomial `P` with
`P(e₁(t), …, e_n(t)) = S(t)` is `P`. (States nothing about `PowerSeries.multiplicativeSequence`.) -/
theorem esymmAlgEquiv_symm_eq_iff (n : ℕ) (S : MvPolynomial (Fin n) ℚ)
    (hS : S ∈ symmetricSubalgebra (Fin n) ℚ) (P : MvPolynomial (Fin n) ℚ) :
    (esymmAlgEquiv (Fin n) ℚ (Fintype.card_fin n)).symm ⟨S, hS⟩ = P ↔
      S = aeval (fun i : Fin n => esymm (Fin n) ℚ ((i : ℕ) + 1)) P := by
  rw [AlgEquiv.symm_apply_eq, Subtype.ext_iff, esymmAlgEquiv_apply, esymmAlgHom_apply]

/-- The multiplicative sequence belonging to `f(t) = 1 + t` is the identity sequence
`K_n = x_n` of Example 1 with `λ = 1`. -/
theorem multiplicativeSequence_one_add_X (n : ℕ) :
    (1 + PowerSeries.X : PowerSeries ℚ).multiplicativeSequence (n + 1) = X (Fin.last n) := by
  rw [PowerSeries.multiplicativeSequence, esymmAlgEquiv_symm_eq_iff, aeval_X, Fin.val_last,
    Fintype.sum_eq_single (ones (n + 1)), esymm_fin_self, ← msymm_ones]
  · simp [ones]
  · intro μ hμ
    obtain ⟨p, hp, hp1⟩ : ∃ p ∈ μ.parts, p ≠ 1 := by
      by_contra hc
      exact hμ (eq_ones μ fun p hp => by_contra fun h1 => hc ⟨p, hp, h1⟩)
    have hp0 : p ≠ 0 := (μ.parts_pos hp).ne'
    have h0 : PowerSeries.coeff p (1 + PowerSeries.X : PowerSeries ℚ) = 0 := by
      simp [PowerSeries.coeff_one, PowerSeries.coeff_X, hp0, hp1]
    rw [Multiset.prod_eq_zero (Multiset.mem_map.mpr ⟨p, hp, h0⟩), zero_smul]

/-- Characterisation in degree one (`K(1 + t) = f(t)`): `K₁ = λ₁ x₁`. -/
theorem multiplicativeSequence_one (f : PowerSeries ℚ) :
    f.multiplicativeSequence 1 = C (PowerSeries.coeff 1 f) * X 0 := by
  have hp : (Nat.Partition.indiscrete 1).parts = {1} := by decide
  rw [PowerSeries.multiplicativeSequence, esymmAlgEquiv_symm_eq_iff,
    Fintype.sum_eq_single (Nat.Partition.indiscrete 1) fun μ h => absurd (Subsingleton.elim μ _) h,
    hp, Multiset.map_singleton,
    Multiset.prod_singleton, msymm_one, map_mul, aeval_C, aeval_X, Algebra.smul_def]
  simp [esymm_one]

/-- Characterisation in degree two (Milnor–Stasheff's `K_n = Σ λ_I s_I` with `s₂ = x₁² - 2x₂`,
`s_{1,1} = x₂`): `K₂ = λ₂ (x₁² - 2 x₂) + λ₁² x₂`. -/
theorem multiplicativeSequence_two (f : PowerSeries ℚ) :
    f.multiplicativeSequence 2 =
      C (PowerSeries.coeff 2 f) * (X 0 ^ 2 - 2 * X 1) + C (PowerSeries.coeff 1 f ^ 2) * X 1 := by
  have hp : (Nat.Partition.indiscrete 2).parts = {2} := by decide
  rw [PowerSeries.multiplicativeSequence, esymmAlgEquiv_symm_eq_iff,
    Fintype.sum_eq_add (Nat.Partition.indiscrete 2) (ones 2)
    (by decide) fun μ hμ => ((partition_two_cases μ).elim hμ.1 hμ.2).elim, hp,
    msymm_fin_two_indiscrete, msymm_ones]
  simp [ones, esymm_one, esymm_fin_self, Fin.sum_univ_two, Fin.prod_univ_two, Algebra.smul_def]
  ring

/-- `T₁ = c₁ / 2`. -/
theorem toddPoly_one : toddPoly 1 = C (1 / 2 : ℚ) * X 0 := by
  rw [toddPoly, multiplicativeSequence_one]
  congr 2
  norm_num [bernoulli'PowerSeries, bernoulli'_one]

/-- `T₂ = (c₁² + c₂) / 12`. -/
theorem toddPoly_two : toddPoly 2 = C (1 / 12 : ℚ) * (X 0 ^ 2 + X 1) := by
  rw [toddPoly, multiplicativeSequence_two]
  have h1 : PowerSeries.coeff 1 (bernoulli'PowerSeries ℚ) ^ 2 = 3 * (1 / 12) := by
    norm_num [bernoulli'PowerSeries, bernoulli'_one]
  have h2 : PowerSeries.coeff 2 (bernoulli'PowerSeries ℚ) = 1 / 12 := by
    norm_num [bernoulli'PowerSeries, bernoulli'_two, Nat.factorial]
  rw [h1, h2, map_mul, map_ofNat]
  ring

/-- Agreement: the Todd polynomials belong to the unique power series `f` with
`f(t) (1 - e^{-t}) = t`, i.e. `f(t) = t / (1 - e^{-t})`. -/
theorem toddPoly_eq_of_mul (f : PowerSeries ℚ)
    (hf : f * (1 - PowerSeries.evalNegHom (PowerSeries.exp ℚ)) = PowerSeries.X) (n : ℕ) :
    toddPoly n = f.multiplicativeSequence n := by
  have he := PowerSeries.exp_mul_exp_neg_eq_one (A := ℚ)
  have h : bernoulli'PowerSeries ℚ * (PowerSeries.exp ℚ - 1) *
      PowerSeries.evalNegHom (PowerSeries.exp ℚ) =
      PowerSeries.X * PowerSeries.exp ℚ * PowerSeries.evalNegHom (PowerSeries.exp ℚ) := by
    rw [bernoulli'PowerSeries_mul_exp_sub_one]
  have hB : bernoulli'PowerSeries ℚ * (1 - PowerSeries.evalNegHom (PowerSeries.exp ℚ)) =
      PowerSeries.X := by
    calc _ = bernoulli'PowerSeries ℚ * (PowerSeries.exp ℚ - 1) *
          PowerSeries.evalNegHom (PowerSeries.exp ℚ) := by rw [mul_assoc, sub_mul, he, one_mul]
      _ = PowerSeries.X := by rw [h, mul_assoc, he, mul_one]
  have hne : (1 - PowerSeries.evalNegHom (PowerSeries.exp ℚ) : PowerSeries ℚ) ≠ 0 := by
    intro h0
    have := congrArg (PowerSeries.coeff 1) h0
    simp [PowerSeries.evalNegHom, PowerSeries.coeff_exp] at this
  rw [toddPoly, mul_right_cancel₀ hne (hB.trans hf.symm)]

/-- Mathlib's `bernoulli 4 = -1/30`. -/
theorem bernoulli_four : bernoulli 4 = -1 / 30 := by
  rw [bernoulli_eq_bernoulli'_of_ne_one (by norm_num), bernoulli'_four]

/-- `L₁ = p₁ / 3`. -/
theorem hirzebruchLPoly_one : hirzebruchLPoly 1 = C (1 / 3 : ℚ) * X 0 := by
  rw [hirzebruchLPoly, multiplicativeSequence_one, PowerSeries.coeff_mk]
  congr 2
  norm_num [bernoulli_two]

/-- `L₂ = (7 p₂ - p₁²) / 45`. -/
theorem hirzebruchLPoly_two : hirzebruchLPoly 2 = C (1 / 45 : ℚ) * (7 * X 1 - X 0 ^ 2) := by
  rw [hirzebruchLPoly, multiplicativeSequence_two, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
  have h1 : ((2 : ℚ) ^ (2 * 1) * bernoulli (2 * 1) / ((2 * 1).factorial : ℚ)) ^ 2 =
      5 * (1 / 45) := by
    norm_num [bernoulli_two, Nat.factorial]
  have h2 : (2 : ℚ) ^ (2 * 2) * bernoulli (2 * 2) / ((2 * 2).factorial : ℚ) = -(1 / 45) := by
    norm_num [bernoulli_four, Nat.factorial]
  rw [h1, h2, map_neg, map_mul, map_ofNat]
  ring

namespace ScaledPrep

variable {Λ : Type*} [CommRing Λ]

/-- The polynomials `K₀ = 1`, `K_n = λⁿ x_n` (`x_n` is `X (Fin.last (n - 1))`). -/
noncomputable def scaledPoly (c : Λ) : (n : ℕ) → MvPolynomial (Fin n) Λ
  | 0 => 1
  | n + 1 => monomial (Finsupp.single (Fin.last n) 1) (c ^ (n + 1))

/-- On an element with leading term `1`, the sequence `K_n = λⁿ x_n` is the rescaling
`a(t) ↦ a(λ t)`. -/
theorem evalPolySeq_scaledPoly (c : Λ) {A : Type*} [CommRing A] [Algebra Λ A]
    (a : PowerSeries A) (ha : PowerSeries.constantCoeff a = 1) :
    PowerSeries.evalPolySeq (scaledPoly c) a = PowerSeries.rescale (algebraMap Λ A c) a := by
  ext n
  rw [PowerSeries.evalPolySeq, PowerSeries.coeff_mk, PowerSeries.coeff_rescale]
  rcases n with _ | n
  · rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, ha, pow_zero, mul_one]
    exact map_one _
  · simp [scaledPoly, aeval_monomial, map_pow]

/-- Milnor–Stasheff §19, Example 1: the multiplicative sequence `K_n = λⁿ x_n` belonging to
`f(t) = 1 + λ t`, with `K(a) = a(λ t)`. -/
noncomputable def scaledSeq (c : Λ) : MultiplicativeSequence Λ where
  poly := scaledPoly c
  poly_zero := rfl
  isWeightedHomogeneous n := by
    rcases n with _ | n
    · exact isWeightedHomogeneous_of_isEmpty Λ (fun i : Fin 0 => (i : ℕ) + 1) (scaledPoly c 0)
    · refine isWeightedHomogeneous_monomial _ _ _ ?_
      simp [Finsupp.weight_apply, Finsupp.sum_single_index]
  evalPolySeq_mul A _ _ a b ha hb := by
    rw [evalPolySeq_scaledPoly c _ (by rw [map_mul, ha, hb, one_mul]),
      evalPolySeq_scaledPoly c _ ha, evalPolySeq_scaledPoly c _ hb, map_mul]

end ScaledPrep

/-- The concrete multiplicative sequence over `ℚ` with `λ = 2`: `K_n = 2ⁿ x_n`, the
multiplicative sequence belonging to `f(t) = 1 + 2t` (Milnor–Stasheff §19, Example 1, p. 221),
with `K(a) = a(2t)`. It is neither the identity sequence nor constant in degree `≥ 1`.
Catalogue: ht-def-multiplicative-sequence. -/
noncomputable def seqTwo_prepWitness : MultiplicativeSequence ℚ :=
  ScaledPrep.scaledSeq 2

/-- Agreement (Milnor–Stasheff Definition 6.6, Davis–Kirk Definition 10.45): Mathlib's
`Nat.Partition n` is the source's partition of `n`. An `n`-tuple `(i₁, …, i_n)` of naturals is
the tuple of multiplicities `i_k = μ.parts.count k` of exactly one `μ : Nat.Partition n` iff
`i₁ + 2 i₂ + ⋯ + n i_n = n`.
Catalogue: ht-def-integer-partition. -/
theorem partition_agreement (n : ℕ) (i : Fin n → ℕ) :
    (∃! μ : Nat.Partition n, ∀ k : Fin n, μ.parts.count ((k : ℕ) + 1) = i k) ↔
      ∑ k : Fin n, ((k : ℕ) + 1) * i k = n := by
  classical
  have hsum : ∀ μ : Nat.Partition n,
      ∑ k : Fin n, ((k : ℕ) + 1) * μ.parts.count ((k : ℕ) + 1) = n := by
    intro μ
    have hsub : μ.parts.toFinset ⊆ Finset.univ.image fun k : Fin n => (k : ℕ) + 1 := by
      intro p hp
      rw [Multiset.mem_toFinset] at hp
      have h1 := μ.parts_pos hp
      have h2 := Nat.Partition.le_of_mem_parts hp
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨⟨p - 1, by omega⟩, by simp only; omega⟩
    have h := Finset.sum_multiset_count_of_subset _ _ hsub
    rw [Finset.sum_image fun a _ b _ hab => Fin.ext (by simpa using hab), μ.parts_sum] at h
    simpa only [smul_eq_mul, mul_comm] using h.symm
  have hext : ∀ μ ν : Nat.Partition n,
      (∀ k : Fin n, μ.parts.count ((k : ℕ) + 1) = ν.parts.count ((k : ℕ) + 1)) → μ = ν := by
    intro μ ν h
    ext1
    ext p
    by_cases hp : 1 ≤ p ∧ p ≤ n
    · have hk := h ⟨p - 1, by omega⟩
      simp only [Nat.sub_add_cancel hp.1] at hk
      exact hk
    · rw [Multiset.count_eq_zero.mpr, Multiset.count_eq_zero.mpr]
      · exact fun hm => hp ⟨ν.parts_pos hm, Nat.Partition.le_of_mem_parts hm⟩
      · exact fun hm => hp ⟨μ.parts_pos hm, Nat.Partition.le_of_mem_parts hm⟩
  constructor
  · rintro ⟨μ, hμ, -⟩
    have h := hsum μ
    simp only [hμ] at h
    exact h
  · intro hi
    have hcount : ∀ k : Fin n, (∑ j : Fin n, Multiset.replicate (i j) ((j : ℕ) + 1)).count
        ((k : ℕ) + 1) = i k := by
      intro k
      rw [Multiset.count_sum', Finset.sum_eq_single k]
      · simp
      · intro b _ hb
        rw [Multiset.count_replicate, if_neg]
        intro hbk
        exact hb (Fin.ext (by omega))
      · simp
    let μ : Nat.Partition n :=
      { parts := ∑ j : Fin n, Multiset.replicate (i j) ((j : ℕ) + 1)
        parts_pos := by
          intro p hp
          obtain ⟨j, -, hj⟩ := Multiset.mem_sum.mp hp
          rw [Multiset.eq_of_mem_replicate hj]
          omega
        parts_sum := by
          rw [Multiset.sum_sum]
          simp only [Multiset.sum_replicate, smul_eq_mul]
          simpa only [mul_comm] using hi }
    exact ⟨μ, hcount, fun ν hν => hext ν μ fun k => (hν k).trans (hcount k).symm⟩

/-- Agreement (Milnor–Stasheff §16, p. 189): for partitions `J = j₁, …, j_s` of `k` and
`K = k₁, …, k_t` of `l`, `Nat.Partition.add J K` is the juxtaposition `JK`: its parts are
`j₁, …, j_s, k₁, …, k_t`, and it is a partition of `(j₁ + ⋯ + j_s) + (k₁ + ⋯ + k_t)`.
Catalogue: ht-not-juxtaposition-of-partitions. -/
theorem partition_add_agreement {k l : ℕ} (J : Nat.Partition k) (K : Nat.Partition l)
    (js ks : List ℕ) (hJ : J.parts = js) (hK : K.parts = ks) :
    (Nat.Partition.add J K).parts = ((js ++ ks : List ℕ) : Multiset ℕ) ∧
      k + l = js.sum + ks.sum := by
  refine ⟨?_, ?_⟩
  · rw [← Multiset.coe_add, ← hJ, ← hK]
    rfl
  · rw [← J.parts_sum, ← K.parts_sum, hJ, hK, Multiset.sum_coe, Multiset.sum_coe]

end MultiplicativeSequenceSanity
