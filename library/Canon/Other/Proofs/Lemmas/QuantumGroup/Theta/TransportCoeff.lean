import Canon.Other.Proofs.Lemmas.QuantumGroup.Theta.MutationTransport

/-!
# Transport in Weyl ordered monomials

The coefficient of `z^α` in `z^m u`, the monomials Weyl ordered, forgets the exponent `m`. In these
coefficients the products with a series `a` on either side, and so the series transported by `a`,
do not depend on `m`. This allows transported series of two seeds to be compared.

## Main definitions

* `Canon.QuantumSeed.weylCoeff`, `Canon.QuantumSeed.weylMul`.
-/

noncomputable section

namespace Canon.QuantumSeed

open Matrix Finset

variable {ι : Type*} [Fintype ι] {ex : Finset ι} (B : Matrix ι ex ℤ) (Λ : Matrix ι ι ℤ)

/-- The coefficient of the monomial of exponent `α` in `∑ u n z^m z^(B n)`. -/
def weylCoeff (m : ι → ℤ) (u : (ex →₀ ℕ) → RatFunc ℚ) : (ι → ℤ) → RatFunc ℚ :=
  Function.extend (fun n => m + seriesExponent B n)
    (fun n => ((qUnit ^ seriesPairing B Λ n m : (RatFunc ℚ)ˣ) : RatFunc ℚ) * u n) 0

/-- The Weyl ordered coefficients of the product of `w` with the series `a`, on the right for
`s = 1` and on the left for `s = -1`. -/
def weylMul (s : ℤ) (w : (ι → ℤ) → RatFunc ℚ) (a : (ex →₀ ℕ) → RatFunc ℚ) (α : ι → ℤ) :
    RatFunc ℚ :=
  ∑ᶠ q, ((qUnit ^ (s * seriesPairing B Λ q α) : (RatFunc ℚ)ˣ) : RatFunc ℚ) *
    w (α - seriesExponent B q) * a q

variable {B Λ} {m : ι → ℤ}

lemma weylCoeff_apply (hB : Function.Injective (seriesExponent B)) (u : (ex →₀ ℕ) → RatFunc ℚ)
    (n : ex →₀ ℕ) : weylCoeff B Λ m u (m + seriesExponent B n) =
      ((qUnit ^ seriesPairing B Λ n m : (RatFunc ℚ)ˣ) : RatFunc ℚ) * u n :=
  Function.Injective.extend_apply (fun _ _ h => hB (add_left_cancel h)) _ _ n

lemma exists_of_weylCoeff_ne_zero (hB : Function.Injective (seriesExponent B))
    {u : (ex →₀ ℕ) → RatFunc ℚ} {α : ι → ℤ} (h : weylCoeff B Λ m u α ≠ 0) :
    ∃ n, α = m + seriesExponent B n ∧ u n ≠ 0 := by
  by_cases hα : ∃ n, m + seriesExponent B n = α
  · obtain ⟨n, rfl⟩ := hα
    rw [weylCoeff_apply hB] at h
    exact ⟨n, rfl, right_ne_zero_of_mul h⟩
  · exact absurd (Function.extend_apply' _ _ _ hα) h

lemma weylCoeff_injective (hB : Function.Injective (seriesExponent B)) :
    Function.Injective (weylCoeff B Λ m) := fun u u' h => funext fun n => by
  have e := congrFun h (m + seriesExponent B n)
  rw [weylCoeff_apply hB, weylCoeff_apply hB] at e
  exact mul_left_cancel₀ (Units.ne_zero _) e

open Classical in
/-- Weyl ordered coefficients of a product with a series: the general rule. -/
private lemma weylMul_weylCoeff (hB : Function.Injective (seriesExponent B)) (s : ℤ)
    (u a w : (ex →₀ ℕ) → RatFunc ℚ)
    (hw : ∀ n, ((qUnit ^ seriesPairing B Λ n m : (RatFunc ℚ)ˣ) : RatFunc ℚ) * w n =
      ∑ p ∈ antidiagonal n, ((qUnit ^ (s * seriesPairing B Λ p.2 (m + seriesExponent B n) +
        seriesPairing B Λ p.1 m) : (RatFunc ℚ)ˣ) : RatFunc ℚ) * u p.1 * a p.2) :
    weylMul B Λ s (weylCoeff B Λ m u) a = weylCoeff B Λ m w := by
  funext α
  have key : ∀ q, weylCoeff B Λ m u (α - seriesExponent B q) ≠ 0 →
      ∃ p, α = m + seriesExponent B (p + q) := fun q hq => by
    obtain ⟨p, hp, -⟩ := exists_of_weylCoeff_ne_zero hB hq
    exact ⟨p, by rw [seriesExponent_add, ← add_assoc, ← hp, sub_add_cancel]⟩
  by_cases hα : ∃ n, m + seriesExponent B n = α
  · obtain ⟨n, rfl⟩ := hα
    rw [weylCoeff_apply hB, hw, weylMul,
      finsum_eq_sum_of_support_subset _ (s := (antidiagonal n).image Prod.snd)]
    · rw [Finset.sum_image fun p hp p' hp' h => ?_]
      · refine Finset.sum_congr rfl fun p hp => ?_
        rw [← mem_antidiagonal.1 hp, seriesExponent_add, ← add_assoc, add_sub_cancel_right,
          weylCoeff_apply hB, coe_qUnit_zpow_add]
        ring
      · rw [Finset.mem_coe, mem_antidiagonal] at hp hp'
        exact Prod.ext (add_right_cancel (b := p.2) (by rw [hp]; rw [h]; exact hp'.symm)) h
    · intro q hq
      obtain ⟨p, hp⟩ := key q (right_ne_zero_of_mul (left_ne_zero_of_mul hq))
      exact Finset.mem_coe.2 (Finset.mem_image.2
        ⟨(p, q), mem_antidiagonal.2 (hB (add_left_cancel hp)).symm, rfl⟩)
  · rw [show weylCoeff B Λ m w α = 0 from Function.extend_apply' _ _ _ hα, weylMul]
    refine finsum_eq_zero_of_forall_eq_zero fun q => ?_
    by_contra h
    obtain ⟨p, hp⟩ := key q (right_ne_zero_of_mul (left_ne_zero_of_mul h))
    exact hα ⟨_, hp.symm⟩

/-- The product on the right in Weyl ordered coefficients. -/
theorem weylMul_one_weylCoeff (hB : Function.Injective (seriesExponent B))
    (hΛ : ∀ i j, Λ i j = -Λ j i) (u a : (ex →₀ ℕ) → RatFunc ℚ) :
    weylMul B Λ 1 (weylCoeff B Λ m u) a = weylCoeff B Λ m (seriesMul B Λ u a) := by
  classical
  refine weylMul_weylCoeff hB 1 u a _ fun n => ?_
  rw [seriesMul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [← mem_antidiagonal.1 hp, seriesExponent_add, seriesPairing_add, seriesPairing_add_right,
    seriesPairing_add_right, seriesPairing_self B Λ hΛ, add_zero]
  simp only [coe_qUnit_zpow_add, one_mul]
  ring

/-- The product on the left in Weyl ordered coefficients. -/
theorem weylMul_neg_one_weylCoeff (hB : Function.Injective (seriesExponent B))
    (hΛ : ∀ i j, Λ i j = -Λ j i) (u a : (ex →₀ ℕ) → RatFunc ℚ) :
    weylMul B Λ (-1) (weylCoeff B Λ m u) a =
      weylCoeff B Λ m (seriesMul B Λ (seriesTwist B Λ m a) u) := by
  classical
  refine weylMul_weylCoeff hB (-1) u a _ fun n => ?_
  rw [seriesMul, Finset.mul_sum]
  refine Finset.sum_nbij' Prod.swap Prod.swap (fun p hp => ?_) (fun p hp => ?_) (fun p _ => rfl)
    (fun p _ => rfl) fun p hp => ?_
  · simpa [add_comm] using hp
  · simpa [add_comm] using hp
  have h := seriesPairing_exponent_comm B Λ hΛ p.2 p.1
  rw [← mem_antidiagonal.1 hp, seriesExponent_add, seriesPairing_add]
  simp only [Prod.fst_swap, Prod.snd_swap, seriesTwist, seriesPairing_add_right,
    seriesPairing_self B Λ hΛ, h]
  rw [show -1 * (seriesPairing B Λ p.1 m + (0 + seriesPairing B Λ p.1 (seriesExponent B p.2))) +
      seriesPairing B Λ p.2 m = seriesPairing B Λ p.1 m + seriesPairing B Λ p.2 m +
      (-seriesPairing B Λ p.1 (seriesExponent B p.2) + -2 * seriesPairing B Λ p.1 m) by ring]
  simp only [coe_qUnit_zpow_add]
  ring

/-- The transported series in Weyl ordered coefficients. -/
theorem weylMul_weylCoeff_transported (hB : Function.Injective (seriesExponent B))
    (hΛ : ∀ i j, Λ i j = -Λ j i) {a : (ex →₀ ℕ) → RatFunc ℚ} (ha : a 0 = 1)
    (P : (ex →₀ ℕ) → RatFunc ℚ) :
    weylMul B Λ (-1) (weylCoeff B Λ m (transported B Λ m a P)) a =
      weylMul B Λ 1 (weylCoeff B Λ m P) a := by
  rw [weylMul_neg_one_weylCoeff hB hΛ, weylMul_one_weylCoeff hB hΛ, transported_spec B Λ m ha]

/-- Coefficients supported in `m + B ℕ` which solve the equation of the transported series are
its coefficients. -/
theorem eq_weylCoeff_transported (hB : Function.Injective (seriesExponent B))
    (hΛ : ∀ i j, Λ i j = -Λ j i) {a : (ex →₀ ℕ) → RatFunc ℚ} (ha : a 0 = 1)
    {P : (ex →₀ ℕ) → RatFunc ℚ} {w : (ι → ℤ) → RatFunc ℚ}
    (hw : ∀ α, w α ≠ 0 → ∃ n, α = m + seriesExponent B n)
    (h : weylMul B Λ (-1) w a = weylMul B Λ 1 (weylCoeff B Λ m P) a) :
    w = weylCoeff B Λ m (transported B Λ m a P) := by
  set u : (ex →₀ ℕ) → RatFunc ℚ := fun n =>
    ((qUnit ^ (-seriesPairing B Λ n m) : (RatFunc ℚ)ˣ) : RatFunc ℚ) *
      w (m + seriesExponent B n) with hu
  have hwu : w = weylCoeff B Λ m u := funext fun α => by
    by_cases hα : ∃ n, m + seriesExponent B n = α
    · obtain ⟨n, rfl⟩ := hα
      rw [weylCoeff_apply hB, hu]
      simp only [← mul_assoc, ← coe_qUnit_zpow_add, add_neg_cancel, zpow_zero, Units.val_one,
        one_mul]
    · rw [weylCoeff, Function.extend_apply' _ _ _ hα, Pi.zero_apply]
      exact by_contra fun h0 => hα <| (hw α h0).imp fun _ => Eq.symm
  rw [hwu, weylMul_neg_one_weylCoeff hB hΛ, weylMul_one_weylCoeff hB hΛ] at h
  rw [hwu, eq_transported B Λ m ha (weylCoeff_injective hB h)]

variable {Q : AddSubmonoid (ex →₀ ℕ)}

/-- Transport by a series supported in `Q` adds degrees of `Q`. -/
lemma exists_add_of_transported_ne_zero {a : (ex →₀ ℕ) → RatFunc ℚ} (ha : a 0 = 1)
    (haQ : IsSupportedIn Q a) {P : (ex →₀ ℕ) → RatFunc ℚ} {n : ex →₀ ℕ}
    (h : transported B Λ m a P n ≠ 0) : ∃ p, P p ≠ 0 ∧ ∃ q ∈ Q, p + q = n := by
  classical
  have h0 : seriesTwist B Λ m a 0 = 1 := by rw [seriesTwist_zero, ha]
  obtain ⟨i, -, -, hi⟩ := exists_seriesMul_eq_one B Λ h0
  have hiQ : IsSupportedIn Q i :=
    IsSupportedIn.inverse (fun p hp => by simp [seriesTwist, haQ p hp]) h0 hi
  rw [← one_seriesMul B Λ (transported B Λ m a P), ← hi, seriesMul_assoc,
    transported_spec B Λ m ha] at h
  obtain ⟨⟨q, r⟩, hqr, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  obtain ⟨⟨p, q'⟩, hpq, hne'⟩ := Finset.exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul hne)
  rw [mem_antidiagonal] at hqr hpq
  exact ⟨p, right_ne_zero_of_mul (left_ne_zero_of_mul hne'), q + q',
    Q.add_mem (hiQ.mem (right_ne_zero_of_mul (left_ne_zero_of_mul hne)))
      (haQ.mem (right_ne_zero_of_mul hne')), by rw [← hqr, ← hpq]; abel⟩

/-- Transport by a product is transport by the factors in turn. -/
theorem transported_seriesMul {a b : (ex →₀ ℕ) → RatFunc ℚ} (ha : a 0 = 1) (hb : b 0 = 1)
    (P : (ex →₀ ℕ) → RatFunc ℚ) :
    transported B Λ m (seriesMul B Λ a b) P =
      transported B Λ m b (transported B Λ m a P) := by
  refine (eq_transported B Λ m (by simp [seriesMul_zero_apply, ha, hb]) ?_).symm
  rw [seriesTwist_mul, seriesMul_assoc, transported_spec B Λ m hb, ← seriesMul_assoc,
    transported_spec B Λ m ha, seriesMul_assoc]

end Canon.QuantumSeed
