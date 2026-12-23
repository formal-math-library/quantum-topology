/-
Adapted from Mathlib, with changes (Apache License 2.0, see third_party/mathlib/LICENSE):
Mathlib/RingTheory/MvPowerSeries/Basic.lean
  Copyright (c) 2019 Johan Commelin. Authors: Johan Commelin, Kenny Lau
-/
import Canon.Other.Proofs.Lemmas.QuantumGroup.Scattering.Series

/-!
# The algebra of series of a compatible pair

The twisted product of series is bilinear, associative and unital, a series with constant term one
has an inverse, and conjugation by a monomial is multiplicative. The product in a degree only sees
the degrees below it in the componentwise order, and with it the factors at a point and transport.

## Main results

* `Canon.QuantumSeed.seriesMul_assoc`, `Canon.QuantumSeed.seriesTwist_mul`;
* `Canon.QuantumSeed.exists_seriesMul_eq_one`.
-/

noncomputable section

namespace Canon.QuantumSeed

open Matrix Finset

variable {ι : Type*} [Fintype ι] {ex : Finset ι} (B : Matrix ι ex ℤ) (Λ : Matrix ι ι ℤ)

lemma coe_qUnit_zpow_add (a b : ℤ) :
    ((qUnit ^ (a + b) : (RatFunc ℚ)ˣ) : RatFunc ℚ) =
      ((qUnit ^ a : (RatFunc ℚ)ˣ) : RatFunc ℚ) * ((qUnit ^ b : (RatFunc ℚ)ˣ) : RatFunc ℚ) := by
  rw [zpow_add, Units.val_mul]

/-- For a skew-symmetric matrix the pairing of two degrees changes sign when they are
exchanged. -/
lemma seriesPairing_exponent_comm (hΛ : ∀ i j, Λ i j = -Λ j i) (p q : ex →₀ ℕ) :
    seriesPairing B Λ p (seriesExponent B q) = -seriesPairing B Λ q (seriesExponent B p) := by
  have h := seriesPairing_self B Λ hΛ (p + q)
  rw [seriesExponent_add, seriesPairing_add_right, seriesPairing_add, seriesPairing_add,
    seriesPairing_self B Λ hΛ, seriesPairing_self B Λ hΛ] at h
  omega

lemma seriesMul_add (f g h : (ex →₀ ℕ) → RatFunc ℚ) :
    seriesMul B Λ f (g + h) = seriesMul B Λ f g + seriesMul B Λ f h := by
  classical
  ext n
  simp only [seriesMul, Pi.add_apply, mul_add, Finset.sum_add_distrib]

lemma add_seriesMul (f g h : (ex →₀ ℕ) → RatFunc ℚ) :
    seriesMul B Λ (f + g) h = seriesMul B Λ f h + seriesMul B Λ g h := by
  classical
  ext n
  simp only [seriesMul, Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib]

lemma seriesMul_smul (r : RatFunc ℚ) (f g : (ex →₀ ℕ) → RatFunc ℚ) :
    seriesMul B Λ f (r • g) = r • seriesMul B Λ f g := by
  classical
  ext n
  simp only [seriesMul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

lemma smul_seriesMul (r : RatFunc ℚ) (f g : (ex →₀ ℕ) → RatFunc ℚ) :
    seriesMul B Λ (r • f) g = r • seriesMul B Λ f g := by
  classical
  ext n
  simp only [seriesMul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

lemma seriesMul_one (f : (ex →₀ ℕ) → RatFunc ℚ) : seriesMul B Λ f seriesOne = f := by
  classical
  ext n
  rcases eq_or_ne n 0 with rfl | hn
  · simp [seriesMul_zero_apply, seriesOne]
  · rw [seriesMul_apply B Λ _ _ hn, mulMiddle, Finset.sum_eq_zero]
    · simp [seriesOne, hn]
    · intro p hp; simp [seriesOne, (mem_filter.1 hp).2.2]

lemma seriesMul_assoc (f g h : (ex →₀ ℕ) → RatFunc ℚ) :
    seriesMul B Λ (seriesMul B Λ f g) h = seriesMul B Λ f (seriesMul B Λ g h) := by
  classical
  ext n
  simp only [seriesMul, Finset.mul_sum, Finset.sum_mul, Finset.sum_sigma']
  apply Finset.sum_nbij' (fun ⟨⟨_i, j⟩, ⟨k, l⟩⟩ ↦ ⟨(k, l + j), (l, j)⟩)
    (fun ⟨⟨i, _j⟩, ⟨k, l⟩⟩ ↦ ⟨(i + k, l), (i, k)⟩)
  all_goals
    rintro ⟨⟨i, j⟩, ⟨k, l⟩⟩ hx
    simp only [Finset.mem_sigma, mem_antidiagonal] at hx ⊢
    obtain ⟨rfl, h'⟩ := hx
  · exact ⟨by rw [← h', add_assoc], trivial⟩
  · exact ⟨by rw [← h', add_assoc], trivial⟩
  · subst h'; rfl
  · subst h'; rfl
  · subst h'
    simp only [seriesExponent_add, seriesPairing_add, seriesPairing_add_right, coe_qUnit_zpow_add]
    ring

lemma seriesMul_congr_le {f f' g g' : (ex →₀ ℕ) → RatFunc ℚ} {n : ex →₀ ℕ}
    (hf : ∀ k ≤ n, f k = f' k) (hg : ∀ k ≤ n, g k = g' k) :
    seriesMul B Λ f g n = seriesMul B Λ f' g' n := by
  classical
  exact Finset.sum_congr rfl fun p hp => by
    rw [hf _ (mem_antidiagonal.1 hp ▸ le_self_add), hg _ (mem_antidiagonal.1 hp ▸ le_add_self)]

/-- A product of series supported in an additive set of degrees is supported there. -/
lemma seriesMul_apply_eq_zero {s : (ex →₀ ℕ) → Prop} (hadd : ∀ a b, s a → s b → s (a + b))
    {f g : (ex →₀ ℕ) → RatFunc ℚ} {n : ex →₀ ℕ} (hf : ∀ a ≤ n, a ≠ 0 → f a ≠ 0 → s a)
    (hg : ∀ b ≤ n, b ≠ 0 → g b ≠ 0 → s b) (hn : n ≠ 0) (h : ¬ s n) :
    seriesMul B Λ f g n = 0 := by
  classical
  refine Finset.sum_eq_zero fun p hp => ?_
  by_contra hne
  have h1 : f p.1 ≠ 0 := fun h1 => hne (by simp [h1])
  have h2 : g p.2 ≠ 0 := fun h2 => hne (by simp [h2])
  have hp' := mem_antidiagonal.1 hp
  have s1 := hf _ (mem_antidiagonal.1 hp ▸ le_self_add)
  have s2 := hg _ (mem_antidiagonal.1 hp ▸ le_add_self)
  refine h ?_
  rcases eq_or_ne p.1 0 with e1 | e1
  · rw [e1, zero_add] at hp'; subst hp'; exact s2 hn h2
  rcases eq_or_ne p.2 0 with e2 | e2
  · rw [e2, add_zero] at hp'; subst hp'; exact s1 hn h1
  · exact hp' ▸ hadd _ _ (s1 e1 h1) (s2 e2 h2)

/-- A series with constant term one has a left inverse with constant term one. -/
private lemma exists_seriesMul_left_inverse {f : (ex →₀ ℕ) → RatFunc ℚ} (hf : f 0 = 1) :
    ∃ h, h 0 = 1 ∧ seriesMul B Λ h f = seriesOne := by
  classical
  let F : ((ex →₀ ℕ) → RatFunc ℚ) → (ex →₀ ℕ) → RatFunc ℚ := fun h n =>
    if n = 0 then 1 else h n - seriesMul B Λ h f n
  obtain ⟨h, hh, -⟩ := existsUnique_triangular F fun h h' n hlow => by
    simp only [F]
    split_ifs with hn
    · rfl
    · rw [seriesMul_apply B Λ _ _ hn, seriesMul_apply B Λ _ _ hn, hf,
        hlow 0 (by simpa [Nat.pos_iff_ne_zero, seriesDegree_eq_zero] using hn),
        mulMiddle_congr B Λ (fun k _ hk => hlow k hk) fun _ _ _ => rfl]
      ring
  have h0 : h 0 = 1 := (hh 0).trans (if_pos rfl)
  refine ⟨h, h0, funext fun n => ?_⟩
  rcases eq_or_ne n 0 with rfl | hn
  · simp [seriesMul_zero_apply, seriesOne, h0, hf]
  · have := hh n
    simp only [F, if_neg hn] at this
    simp only [seriesOne, if_neg hn]
    linear_combination this

/-- A series with constant term one is invertible. -/
theorem exists_seriesMul_eq_one {f : (ex →₀ ℕ) → RatFunc ℚ} (hf : f 0 = 1) :
    ∃ h, h 0 = 1 ∧ seriesMul B Λ f h = seriesOne ∧ seriesMul B Λ h f = seriesOne := by
  obtain ⟨h, h0, hh⟩ := exists_seriesMul_left_inverse B Λ hf
  obtain ⟨k, -, hk⟩ := exists_seriesMul_left_inverse B Λ h0
  have hkf : k = f := by
    rw [← seriesMul_one B Λ k, ← hh, ← seriesMul_assoc, hk, one_seriesMul]
  exact ⟨h, h0, hkf ▸ hk, hh⟩

variable (m : ι → ℤ)

lemma seriesTwist_mul (f g : (ex →₀ ℕ) → RatFunc ℚ) :
    seriesTwist B Λ m (seriesMul B Λ f g) =
      seriesMul B Λ (seriesTwist B Λ m f) (seriesTwist B Λ m g) := by
  classical
  ext n
  simp only [seriesTwist, seriesMul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [← mem_antidiagonal.1 hp, seriesPairing_add, mul_add, coe_qUnit_zpow_add]
  ring

lemma seriesTwist_one : seriesTwist B Λ m seriesOne = (seriesOne : (ex →₀ ℕ) → RatFunc ℚ) := by
  classical
  ext n
  rcases eq_or_ne n 0 with rfl | hn
  · exact seriesTwist_zero B Λ m _
  · simp [seriesTwist, seriesOne, hn]

/-- Transport by series that agree below a degree agrees there. -/
lemma transported_congr_le {a a' P P' : (ex →₀ ℕ) → RatFunc ℚ} (ha : a 0 = 1) (ha' : a' 0 = 1)
    {n : ex →₀ ℕ} (haa : ∀ k ≤ n, a k = a' k) (hP : ∀ k ≤ n, P k = P' k) :
    ∀ k ≤ n, transported B Λ m a P k = transported B Λ m a' P' k := by
  obtain ⟨b, -, hab, hba⟩ := exists_seriesMul_eq_one B Λ (f := seriesTwist B Λ m a)
    (by rw [seriesTwist_zero, ha])
  intro k hk
  rw [← one_seriesMul B Λ (transported B Λ m a P), ← hba, seriesMul_assoc,
    transported_spec B Λ m ha,
    seriesMul_congr_le B Λ (fun _ _ => rfl) fun j hj => seriesMul_congr_le B Λ
      (fun i hi => hP i (hi.trans (hj.trans hk))) fun i hi => haa i (hi.trans (hj.trans hk)),
    ← transported_spec B Λ m ha' P', ← seriesMul_assoc,
    seriesMul_congr_le B Λ
      (fun j hj => seriesMul_congr_le B Λ (fun _ _ => rfl) fun i hi => by
        show seriesTwist B Λ m a' i = seriesTwist B Λ m a i
        simp only [seriesTwist, haa i (hi.trans (hj.trans hk))])
      fun _ _ => rfl,
    hba, one_seriesMul]

end Canon.QuantumSeed
