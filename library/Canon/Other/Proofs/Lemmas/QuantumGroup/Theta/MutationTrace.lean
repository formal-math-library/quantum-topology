import Canon.Other.Proofs.Lemmas.QuantumGroup.Theta.SeriesAlgebra

/-!
# The logarithm as a trace

For a skew-symmetric pairing, the series supported in the degrees pairing to zero with `B n` have
a trace, their coefficient at `n`. Hence the coefficient of the logarithm at `n` is, up to an
additive degree, that of the logarithmic derivative, and it is additive on products.

## Main statements

* `Canon.QuantumSeed.degree_mul_seriesLog`;
* `Canon.QuantumSeed.seriesLog_seriesMul`.
-/

noncomputable section

namespace Canon.QuantumSeed

open Matrix Finset

variable {ι : Type*} [Fintype ι] {ex : Finset ι} (B : Matrix ι ex ℤ) (Λ : Matrix ι ι ℤ)

/-- The degrees which pair to zero with `B n`. -/
def IsCentralFor (n : ex →₀ ℕ) (f : (ex →₀ ℕ) → RatFunc ℚ) : Prop :=
  ∀ p, f p ≠ 0 → seriesPairing B Λ p (seriesExponent B n) = 0

variable {B Λ}

lemma IsCentralFor.one (n : ex →₀ ℕ) : IsCentralFor B Λ n seriesOne := fun p hp => by
  classical
  by_cases h : p = 0
  · simp [h]
  · exact absurd (by simp [seriesOne, h]) hp

lemma IsCentralFor.mul {n : ex →₀ ℕ} {f g : (ex →₀ ℕ) → RatFunc ℚ}
    (hf : IsCentralFor B Λ n f) (hg : IsCentralFor B Λ n g) :
    IsCentralFor B Λ n (seriesMul B Λ f g) := fun p hp => by
  classical
  obtain ⟨⟨a, b⟩, hab, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hp
  rw [mem_antidiagonal] at hab
  rw [← hab, seriesPairing_add, hf a fun h => hne (by simp [h]),
    hg b fun h => hne (by simp [h]), add_zero]

lemma IsCentralFor.sub {n : ex →₀ ℕ} {f g : (ex →₀ ℕ) → RatFunc ℚ}
    (hf : IsCentralFor B Λ n f) (hg : IsCentralFor B Λ n g) : IsCentralFor B Λ n (f - g) :=
  fun p hp => by
    by_cases h : f p = 0
    · exact hg p fun h' => hp (by simp [Pi.sub_apply, h, h'])
    · exact hf p h

lemma IsCentralFor.pow {n : ex →₀ ℕ} {f : (ex →₀ ℕ) → RatFunc ℚ} (hf : IsCentralFor B Λ n f)
    (k : ℕ) : IsCentralFor B Λ n (seriesPow B Λ f k) := by
  induction k with
  | zero => exact IsCentralFor.one n
  | succ k ih => exact ih.mul hf

/-- Two central series commute at `n`. -/
theorem seriesMul_comm_apply (hΛ : ∀ i j, Λ i j = -Λ j i) {n : ex →₀ ℕ}
    {f g : (ex →₀ ℕ) → RatFunc ℚ} (hf : IsCentralFor B Λ n f) :
    seriesMul B Λ f g n = seriesMul B Λ g f n := by
  classical
  refine Finset.sum_bij' (fun p _ => p.swap) (fun p _ => p.swap) (fun p hp => ?_)
    (fun p hp => ?_) (fun p _ => rfl) (fun p _ => rfl) fun p hp => ?_
  · simpa [add_comm] using hp
  · simpa [add_comm] using hp
  rw [mem_antidiagonal] at hp
  simp only [Prod.fst_swap, Prod.snd_swap]
  by_cases h : f p.1 = 0
  · simp [h]
  have h1 := hf _ h
  rw [← hp, seriesExponent_add, seriesPairing_add_right, seriesPairing_self B Λ hΛ, zero_add]
    at h1
  rw [seriesPairing_exponent_comm B Λ hΛ p.2 p.1, h1, neg_zero]
  ring

variable (B Λ)

/-- The derivation which multiplies the coefficient at `n` by the degree `deg n`. -/
def degreeDerivation (deg : (ex →₀ ℕ) →+ ℕ) (f : (ex →₀ ℕ) → RatFunc ℚ) (n : ex →₀ ℕ) :
    RatFunc ℚ :=
  (deg n : RatFunc ℚ) * f n

variable (deg : (ex →₀ ℕ) →+ ℕ)

omit [Fintype ι] in
@[simp] lemma degreeDerivation_one : degreeDerivation deg (seriesOne (ex := ex)) = 0 := by
  classical
  ext n
  by_cases h : n = 0 <;> simp [degreeDerivation, seriesOne, h]

lemma degreeDerivation_seriesMul (f g : (ex →₀ ℕ) → RatFunc ℚ) :
    degreeDerivation deg (seriesMul B Λ f g) =
      seriesMul B Λ (degreeDerivation deg f) g + seriesMul B Λ f (degreeDerivation deg g) := by
  classical
  ext n
  simp only [degreeDerivation, seriesMul, Pi.add_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [← mem_antidiagonal.1 hp, map_add, Nat.cast_add]
  ring

omit [Fintype ι] in
lemma degreeDerivation_sub (f g : (ex →₀ ℕ) → RatFunc ℚ) :
    degreeDerivation deg (f - g) = degreeDerivation deg f - degreeDerivation deg g := by
  ext n; simp [degreeDerivation, mul_sub]

variable {B Λ deg}

lemma IsCentralFor.derivation {n : ex →₀ ℕ} {f : (ex →₀ ℕ) → RatFunc ℚ}
    (hf : IsCentralFor B Λ n f) : IsCentralFor B Λ n (degreeDerivation deg f) :=
  fun p hp => hf p fun h => hp (by simp [degreeDerivation, h])

lemma seriesPow_succ_left (h : (ex →₀ ℕ) → RatFunc ℚ) (k : ℕ) :
    seriesPow B Λ h (k + 1) = seriesMul B Λ h (seriesPow B Λ h k) := by
  induction k with
  | zero => simp [seriesPow, one_seriesMul, seriesMul_one]
  | succ k ih =>
    calc seriesPow B Λ h (k + 1 + 1) = seriesMul B Λ (seriesPow B Λ h (k + 1)) h := rfl
      _ = seriesMul B Λ h (seriesMul B Λ (seriesPow B Λ h k) h) := by rw [ih, seriesMul_assoc]
      _ = seriesMul B Λ h (seriesPow B Λ h (k + 1)) := rfl

lemma seriesPow_add (h : (ex →₀ ℕ) → RatFunc ℚ) (j k : ℕ) :
    seriesPow B Λ h (j + k) = seriesMul B Λ (seriesPow B Λ h j) (seriesPow B Λ h k) := by
  induction k with
  | zero => simp [seriesPow, seriesMul_one]
  | succ k ih => rw [← add_assoc, seriesPow, ih, seriesMul_assoc]; rfl

lemma seriesMul_sub_left (f g h : (ex →₀ ℕ) → RatFunc ℚ) :
    seriesMul B Λ (f - g) h = seriesMul B Λ f h - seriesMul B Λ g h := by
  rw [eq_sub_iff_add_eq, ← add_seriesMul, sub_add_cancel]

/-- At `n` the derivative of a power is the power rule. -/
lemma derivation_pow_mul_apply (hΛ : ∀ i j, Λ i j = -Λ j i) {n : ex →₀ ℕ}
    {h : (ex →₀ ℕ) → RatFunc ℚ} (hh : IsCentralFor B Λ n h) (k : ℕ) :
    ∀ j, seriesMul B Λ (degreeDerivation deg (seriesPow B Λ h (k + 1))) (seriesPow B Λ h j) n =
      (k + 1 : ℕ) * seriesMul B Λ (seriesPow B Λ h (k + j)) (degreeDerivation deg h) n := by
  induction k with
  | zero =>
    intro j
    simp only [seriesPow, one_seriesMul, Nat.cast_one, one_mul, zero_add]
    exact seriesMul_comm_apply hΛ hh.derivation
  | succ k ih =>
    intro j
    rw [seriesPow, degreeDerivation_seriesMul, add_seriesMul, Pi.add_apply, seriesMul_assoc,
      ← seriesPow_succ_left, ih, seriesMul_assoc, seriesMul_comm_apply hΛ (hh.pow (k + 1)),
      seriesMul_assoc, ← seriesPow_add, seriesMul_comm_apply hΛ hh.derivation,
      show j + (k + 1) = k + 1 + j by omega, show k + (j + 1) = k + 1 + j by omega]
    push_cast
    ring

lemma seriesPow_eq_zero_of_lt {h : (ex →₀ ℕ) → RatFunc ℚ} (h0 : h 0 = 0) (k : ℕ) :
    ∀ p, seriesDegree p < k → seriesPow B Λ h k p = 0 := by
  classical
  induction k with
  | zero => intro p hp; omega
  | succ k ih =>
    intro p hp
    refine Finset.sum_eq_zero fun q hq => ?_
    rw [mem_antidiagonal] at hq
    by_cases hq2 : q.2 = 0
    · simp [hq2, h0]
    · have := seriesDegree_add q.1 q.2
      rw [hq] at this
      have := seriesDegree_eq_zero.not.2 hq2
      simp [ih q.1 (by omega)]

/-- The coefficient at `n` of the logarithm of a central series `f` is, up to the degree of `n`,
that of `i * δ f`, where `i` is an inverse of `f` and `δ` the derivation of the degree. -/
theorem degree_mul_seriesLog (hΛ : ∀ i j, Λ i j = -Λ j i) {n : ex →₀ ℕ}
    {f i : (ex →₀ ℕ) → RatFunc ℚ} (hf : IsCentralFor B Λ n f) (hf0 : f 0 = 1)
    (hi : seriesMul B Λ i f = seriesOne) :
    (deg n : RatFunc ℚ) * seriesLog B Λ f n = seriesMul B Λ i (degreeDerivation deg f) n := by
  classical
  set h := f - seriesOne with hh
  have hc : IsCentralFor B Λ n h := hf.sub (IsCentralFor.one n)
  have h0 : h 0 = 0 := by simp [hh, hf0, seriesOne]
  have hd : degreeDerivation deg f = degreeDerivation deg h := by
    simp [hh, degreeDerivation_sub]
  rw [hd]
  set T : ℕ → RatFunc ℚ := fun j => seriesMul B Λ (seriesPow B Λ h j) (degreeDerivation deg h) n
    with hT
  set U : ℕ → RatFunc ℚ := fun j =>
    seriesMul B Λ (seriesMul B Λ i (seriesPow B Λ h j)) (degreeDerivation deg h) n with hU
  have hstep : ∀ j, U j = T j - U (j + 1) := fun j => by
    have e : seriesMul B Λ i h = seriesOne - i := by
      rw [eq_sub_iff_add_eq]
      conv_rhs => rw [← hi, show f = h + seriesOne by simp [hh], seriesMul_add, seriesMul_one]
    simp only [hU, hT]
    rw [seriesPow_succ_left, ← seriesMul_assoc B Λ i h, e, seriesMul_sub_left, one_seriesMul,
      seriesMul_sub_left, Pi.sub_apply]
    ring
  have hlast : U (seriesDegree n) = 0 := by
    refine Finset.sum_eq_zero fun q hq => ?_
    rw [mem_antidiagonal] at hq
    by_cases hq2 : q.2 = 0
    · simp [hq2, degreeDerivation]
    · have := seriesDegree_add q.1 q.2
      rw [hq] at this
      have := seriesDegree_eq_zero.not.2 hq2
      have : seriesMul B Λ i (seriesPow B Λ h (seriesDegree n)) q.1 = 0 := by
        refine Finset.sum_eq_zero fun r hr => ?_
        rw [mem_antidiagonal] at hr
        have := seriesDegree_add r.1 r.2
        rw [hr] at this
        rw [seriesPow_eq_zero_of_lt h0 (seriesDegree n) r.2 (by omega), mul_zero]
      simp [this]
  have hsum : ∀ N, U 0 = (∑ j ∈ Finset.range N, (-1) ^ j * T j) + (-1) ^ N * U N := fun N => by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [ih, Finset.sum_range_succ, hstep N]
      ring
  have hU0 : U 0 = seriesMul B Λ i (degreeDerivation deg h) n := by
    simp [hU, seriesPow, seriesMul_one]
  rw [← hU0, hsum (seriesDegree n), hlast, mul_zero, add_zero, seriesLog, Finset.mul_sum]
  rw [show Finset.Icc 1 (∑ j, n j) =
      (Finset.range (seriesDegree n)).map (addRightEmbedding 1) by
    ext l
    simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range, addRightEmbedding_apply,
      seriesDegree]
    constructor
    · exact fun hl => ⟨l - 1, by omega, by omega⟩
    · rintro ⟨a, ha, rfl⟩
      omega,
    Finset.sum_map]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hp := derivation_pow_mul_apply (deg := deg) hΛ hc j 0
  simp only [seriesPow, seriesMul_one, add_zero] at hp
  simp only [addRightEmbedding_apply, hT]
  change (deg n : RatFunc ℚ) * ((-1) ^ (j + 1 + 1) / ((j + 1 : ℕ) : RatFunc ℚ) *
    seriesPow B Λ h (j + 1) n) = _
  have hj : ((j + 1 : ℕ) : RatFunc ℚ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hd' : (deg n : RatFunc ℚ) * seriesPow B Λ h (j + 1) n =
      ((j + 1 : ℕ) : RatFunc ℚ) * seriesMul B Λ (seriesPow B Λ h j) (degreeDerivation deg h) n := hp
  field_simp
  linear_combination ((-1 : RatFunc ℚ) ^ j) * hd'

/-- At a degree of non-zero `deg` the logarithm is additive on central series with two-sided
inverses. -/
theorem seriesLog_seriesMul (hΛ : ∀ i j, Λ i j = -Λ j i) {n : ex →₀ ℕ} (hn : deg n ≠ 0)
    {f f' g g' : (ex →₀ ℕ) → RatFunc ℚ} (hf : IsCentralFor B Λ n f) (hf0 : f 0 = 1)
    (hf' : seriesMul B Λ f' f = seriesOne) (hg : IsCentralFor B Λ n g) (hg0 : g 0 = 1)
    (hg' : seriesMul B Λ g' g = seriesOne) (hg'' : seriesMul B Λ g g' = seriesOne) :
    seriesLog B Λ (seriesMul B Λ f g) n = seriesLog B Λ f n + seriesLog B Λ g n := by
  refine mul_left_cancel₀ (Nat.cast_ne_zero.2 hn : (deg n : RatFunc ℚ) ≠ 0) ?_
  have hinv : seriesMul B Λ (seriesMul B Λ g' f') (seriesMul B Λ f g) = seriesOne := by
    rw [seriesMul_assoc, ← seriesMul_assoc B Λ f', hf', one_seriesMul, hg']
  rw [mul_add, degree_mul_seriesLog hΛ (hf.mul hg) (by simp [seriesMul_zero_apply, hf0, hg0]) hinv,
    degree_mul_seriesLog hΛ hf hf0 hf', degree_mul_seriesLog hΛ hg hg0 hg',
    degreeDerivation_seriesMul]
  have h1 : seriesMul B Λ (seriesMul B Λ g' f') (seriesMul B Λ (degreeDerivation deg f) g) n =
      seriesMul B Λ f' (degreeDerivation deg f) n := by
    have e : seriesMul B Λ (seriesMul B Λ g' f') (seriesMul B Λ (degreeDerivation deg f) g) =
        seriesMul B Λ (seriesMul B Λ g' (seriesMul B Λ f' (degreeDerivation deg f))) g := by
      rw [seriesMul_assoc, seriesMul_assoc B Λ g' _ g, ← seriesMul_assoc B Λ f']
    rw [e, ← seriesMul_comm_apply hΛ hg, ← seriesMul_assoc, hg'', one_seriesMul]
  have h2 : seriesMul B Λ (seriesMul B Λ g' f') (seriesMul B Λ f (degreeDerivation deg g)) =
      seriesMul B Λ g' (degreeDerivation deg g) := by
    rw [seriesMul_assoc, ← seriesMul_assoc B Λ f', hf', one_seriesMul]
  rw [← h1, ← congrFun h2 n, seriesMul_add, Pi.add_apply]

end Canon.QuantumSeed
