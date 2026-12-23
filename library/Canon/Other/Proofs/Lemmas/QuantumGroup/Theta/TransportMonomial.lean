import Canon.Other.Proofs.Lemmas.QuantumGroup.Theta.SeriesAlgebra

/-!
# Monomials among the series of a compatible pair

The series with one coefficient multiply like the monomials `z^(B n)`, and one of them passes a
series at the price of moving the twist by its exponent.

## Main definitions

* `Canon.QuantumSeed.seriesMonomial`.
-/

noncomputable section

namespace Canon.QuantumSeed

open Matrix Finset

variable {ι : Type*} [Fintype ι] {ex : Finset ι} (B : Matrix ι ex ℤ) (Λ : Matrix ι ι ℤ)

open Classical in
/-- The series of the monomial `z^(B a)`. -/
def seriesMonomial (a : ex →₀ ℕ) : (ex →₀ ℕ) → RatFunc ℚ :=
  Pi.single a 1

lemma sum_seriesMul {α : Type*} (s : Finset α) (f : α → (ex →₀ ℕ) → RatFunc ℚ)
    (g : (ex →₀ ℕ) → RatFunc ℚ) :
    seriesMul B Λ (∑ a ∈ s, f a) g = ∑ a ∈ s, seriesMul B Λ (f a) g :=
  map_sum (AddMonoidHom.mk' (seriesMul B Λ · g) fun _ _ => add_seriesMul B Λ _ _ g) f s

lemma seriesMul_sum {α : Type*} (s : Finset α) (f : α → (ex →₀ ℕ) → RatFunc ℚ)
    (g : (ex →₀ ℕ) → RatFunc ℚ) :
    seriesMul B Λ g (∑ a ∈ s, f a) = ∑ a ∈ s, seriesMul B Λ g (f a) :=
  map_sum (AddMonoidHom.mk' (seriesMul B Λ g) (seriesMul_add B Λ g)) f s

lemma seriesTwist_sum (m : ι → ℤ) {α : Type*} (s : Finset α)
    (f : α → (ex →₀ ℕ) → RatFunc ℚ) :
    seriesTwist B Λ m (∑ a ∈ s, f a) = ∑ a ∈ s, seriesTwist B Λ m (f a) :=
  funext fun n => by simp [seriesTwist, Finset.mul_sum]

lemma seriesTwist_smul (m : ι → ℤ) (r : RatFunc ℚ) (f : (ex →₀ ℕ) → RatFunc ℚ) :
    seriesTwist B Λ m (r • f) = r • seriesTwist B Λ m f :=
  funext fun n => by simp only [seriesTwist, Pi.smul_apply, smul_eq_mul]; ring

lemma seriesTwist_add (m m' : ι → ℤ) (f : (ex →₀ ℕ) → RatFunc ℚ) :
    seriesTwist B Λ (m + m') f = seriesTwist B Λ m' (seriesTwist B Λ m f) :=
  funext fun n => by
    simp only [seriesTwist, seriesPairing_add_right, mul_add, coe_qUnit_zpow_add]; ring

lemma seriesTwist_injective (m : ι → ℤ) :
    Function.Injective (seriesTwist B Λ (ex := ex) m) := fun _ _ h =>
  funext fun n => mul_left_cancel₀ (Units.ne_zero _) (congrFun h n)

open Classical in
lemma seriesTwist_monomial (m : ι → ℤ) (a : ex →₀ ℕ) :
    seriesTwist B Λ m (seriesMonomial a) =
      ((qUnit ^ (-2 * seriesPairing B Λ a m) : (RatFunc ℚ)ˣ) : RatFunc ℚ) • seriesMonomial a := by
  ext n
  rcases eq_or_ne n a with rfl | h <;> simp [seriesTwist, seriesMonomial, *]

open Classical in
lemma seriesMonomial_mul_apply (a : ex →₀ ℕ) (h : (ex →₀ ℕ) → RatFunc ℚ) (n : ex →₀ ℕ) :
    seriesMul B Λ (seriesMonomial a) h n = if a ≤ n then
      ((qUnit ^ seriesPairing B Λ (n - a) (seriesExponent B a) : (RatFunc ℚ)ˣ) : RatFunc ℚ) *
        h (n - a) else 0 := by
  split_ifs with hle
  · rw [seriesMul, Finset.sum_eq_single (a, n - a)]
    · simp [seriesMonomial]
    · rintro ⟨p, q⟩ hp hne
      rcases eq_or_ne p a with rfl | hpa
      · refine absurd ?_ hne
        rw [← mem_antidiagonal.1 hp, add_tsub_cancel_left]
      · simp [seriesMonomial, hpa]
    · exact fun h' => absurd (mem_antidiagonal.2 (add_tsub_cancel_of_le hle)) h'
  · refine Finset.sum_eq_zero fun p hp => ?_
    have : p.1 ≠ a := fun h' => hle (h' ▸ mem_antidiagonal.1 hp ▸ le_self_add)
    simp [seriesMonomial, this]

open Classical in
lemma seriesMul_monomial_apply (a : ex →₀ ℕ) (h : (ex →₀ ℕ) → RatFunc ℚ) (n : ex →₀ ℕ) :
    seriesMul B Λ h (seriesMonomial a) n = if a ≤ n then
      ((qUnit ^ seriesPairing B Λ a (seriesExponent B (n - a)) : (RatFunc ℚ)ˣ) : RatFunc ℚ) *
        h (n - a) else 0 := by
  split_ifs with hle
  · rw [seriesMul, Finset.sum_eq_single (n - a, a)]
    · simp [seriesMonomial]
    · rintro ⟨p, q⟩ hp hne
      rcases eq_or_ne q a with rfl | hqa
      · refine absurd ?_ hne
        rw [← mem_antidiagonal.1 hp, add_tsub_cancel_right]
      · simp [seriesMonomial, hqa]
    · exact fun h' => absurd (mem_antidiagonal.2 (tsub_add_cancel_of_le hle)) h'
  · refine Finset.sum_eq_zero fun p hp => ?_
    have : p.2 ≠ a := fun h' => hle (h' ▸ mem_antidiagonal.1 hp ▸ le_add_self)
    simp [seriesMonomial, this]

lemma seriesMonomial_mul_monomial (a b : ex →₀ ℕ) :
    seriesMul B Λ (seriesMonomial a) (seriesMonomial b) =
      ((qUnit ^ seriesPairing B Λ b (seriesExponent B a) : (RatFunc ℚ)ˣ) : RatFunc ℚ) •
        seriesMonomial (a + b) := by
  classical
  ext n
  rw [seriesMonomial_mul_apply, Pi.smul_apply, smul_eq_mul]
  rcases eq_or_ne n (a + b) with rfl | h
  · simp [seriesMonomial]
  · split_ifs with hle
    · have : n - a ≠ b := fun e => h (by rw [← e, add_tsub_cancel_of_le hle])
      simp [seriesMonomial, h, this]
    · simp [seriesMonomial, h]

/-- A monomial passes a series. -/
lemma seriesMonomial_mul_twist (hΛ : ∀ i j, Λ i j = -Λ j i) (a : ex →₀ ℕ) (q : ι → ℤ)
    (h : (ex →₀ ℕ) → RatFunc ℚ) :
    seriesMul B Λ (seriesMonomial a) (seriesTwist B Λ (q + seriesExponent B a) h) =
      seriesMul B Λ (seriesTwist B Λ q h) (seriesMonomial a) := by
  classical
  ext n
  rw [seriesMonomial_mul_apply, seriesMul_monomial_apply]
  split_ifs with hle
  · have hc : seriesPairing B Λ a (seriesExponent B (n - a)) =
        -seriesPairing B Λ (n - a) (seriesExponent B a) := by
      have h2 := seriesPairing_self B Λ hΛ (a + (n - a))
      rw [seriesExponent_add, seriesPairing_add, seriesPairing_add_right, seriesPairing_add_right,
        seriesPairing_self B Λ hΛ, seriesPairing_self B Λ hΛ] at h2
      omega
    simp only [seriesTwist, seriesPairing_add_right, ← mul_assoc, ← coe_qUnit_zpow_add, hc]
    congr 3
    ring
  · rfl

end Canon.QuantumSeed
