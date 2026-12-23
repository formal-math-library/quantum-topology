/-
Tests for the admissible values of the dimension.
-/
import Canon.Published2.JonesIndex.DimensionValues
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.NumberTheory.Real.GoldenRatio

/-!
# Tests for `Published2.JonesIndex.dimensionValues`

* Values: `1`, `√2`, the golden ratio, `√3` and every number from `2` on are admissible, the first
  four for `n = 3, 4, 5, 6`.
* Non-examples: `3 / 2`, which lies between two of these values, and every number below `1`.
* Properties: the squares are the index values of Jones's theorem; a positive number is admissible
  exactly when the Chebyshev polynomials `S 0, S 1, …` stay positive there until one of them
  vanishes, the condition for a positive Markov trace on the Temperley–Lieb algebras.
-/

namespace Published2.JonesIndex.DimensionValuesSanity

open Real Polynomial.Chebyshev

/-- The first value is `2 cos (π / 3) = 1`. -/
theorem one_mem : 1 ∈ dimensionValues :=
  Or.inl ⟨3, le_rfl, by simp⟩

/-- The second value is `2 cos (π / 4) = √2`. -/
theorem sqrt_two_mem : √2 ∈ dimensionValues :=
  Or.inl ⟨4, by norm_num, by simp; ring⟩

/-- The third value is `2 cos (π / 5)`, the golden ratio. -/
theorem goldenRatio_mem : goldenRatio ∈ dimensionValues :=
  Or.inl ⟨5, by norm_num, by simp [goldenRatio]; ring⟩

/-- The fourth value is `2 cos (π / 6) = √3`. -/
theorem sqrt_three_mem : √3 ∈ dimensionValues :=
  Or.inl ⟨6, by norm_num, by simp; ring⟩

/-- Every number from `2` on is admissible. -/
theorem mem_of_two_le {δ : ℝ} (h : 2 ≤ δ) : δ ∈ dimensionValues :=
  Or.inr h

/-- The values `2 cos (π / n)` increase with `n`. -/
theorem cos_pi_div_le {m n : ℕ} (hm : 3 ≤ m) (h : m ≤ n) : cos (π / m) ≤ cos (π / n) := by
  have h1 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  refine cos_le_cos_of_nonneg_of_le_pi (by positivity)
    (div_le_self pi_pos.le (by exact_mod_cast (by omega : 1 ≤ m))) ?_
  gcongr

/-- An admissible value is at least `1`. -/
theorem one_le {δ : ℝ} (h : δ ∈ dimensionValues) : 1 ≤ δ := by
  rcases h with ⟨n, hn, rfl⟩ | h
  · have h1 := cos_pi_div_le le_rfl hn
    have h2 : cos (π / (3 : ℕ)) = 1 / 2 := by simp
    linarith
  · exact one_le_two.trans h

/-- The number `3 / 2` lies between the second and the third value, so it is not admissible. -/
theorem three_halves_notMem : (3 / 2 : ℝ) ∉ dimensionValues := by
  rintro (⟨n, hn, h⟩ | h)
  · rcases Nat.lt_or_ge n 5 with h5 | h5
    · have h1 := cos_pi_div_le hn (Nat.lt_succ_iff.1 h5)
      have h2 : cos (π / (4 : ℕ)) = √2 / 2 := by simp
      have h3 : √2 < 3 / 2 := (sqrt_lt' (by norm_num)).2 (by norm_num)
      linarith
    · have h1 := cos_pi_div_le (by norm_num) h5
      have h2 : cos (π / (5 : ℕ)) = (1 + √5) / 4 := by simp
      have h3 : 2 < √5 := lt_sqrt_of_sq_lt (by norm_num)
      linarith
  · have h1 : (2 : ℝ) ≤ 3 / 2 := h
    norm_num at h1

/-- The squares of the admissible values are the values of the index of a subfactor in Jones's
theorem. -/
theorem image_sq : (· ^ 2) '' dimensionValues =
    {r | ∃ n : ℕ, 3 ≤ n ∧ r = 4 * cos (π / n) ^ 2} ∪ Set.Ici 4 := by
  ext r
  constructor
  · rintro ⟨δ, ⟨n, hn, rfl⟩ | h, rfl⟩
    · exact Or.inl ⟨n, hn, by ring⟩
    · have h1 : (2 : ℝ) ≤ δ := h
      exact Or.inr (show (4 : ℝ) ≤ δ ^ 2 by nlinarith)
  · rintro (⟨n, hn, rfl⟩ | h)
    · exact ⟨_, Or.inl ⟨n, hn, rfl⟩, by ring⟩
    · have h1 : (4 : ℝ) ≤ r := h
      exact ⟨√r, Or.inr (le_sqrt_of_sq_le (by norm_num; exact h1)), sq_sqrt (by linarith)⟩

/-- At a number `δ ≥ 2` the Chebyshev polynomials `S n` are positive and increase with `n`. -/
theorem one_le_eval_S {δ : ℝ} (h : 2 ≤ δ) (n : ℕ) :
    1 ≤ (S ℝ n).eval δ ∧ (S ℝ n).eval δ ≤ (S ℝ (n + 1)).eval δ := by
  induction n with
  | zero => simp; linarith
  | succ n ih =>
    have h1 : (S ℝ ((n + 1 : ℕ) + 1)).eval δ =
        δ * (S ℝ (n + 1)).eval δ - (S ℝ n).eval δ := by
      rw [show ((n + 1 : ℕ) + 1 : ℤ) = n + 2 by push_cast; ring, S_add_two]
      simp
    push_cast at h1 ⊢
    rw [h1]
    constructor
    · linarith
    · nlinarith

/-- At an admissible value the Chebyshev polynomials `S 0, S 1, …` are positive until one vanishes,
and conversely: a positive number `δ` is admissible exactly when each `S n` is nonnegative at `δ` as
soon as those before it are positive there. -/
theorem mem_iff {δ : ℝ} (h : 0 < δ) : δ ∈ dimensionValues ↔
    ∀ n : ℕ, (∀ k < n, 0 < (S ℝ k).eval δ) → 0 ≤ (S ℝ n).eval δ := by
  have key (θ : ℝ) (hθ : 0 < θ) (hθ' : θ < π) (k : ℕ) :
      (0 < (S ℝ k).eval (2 * cos θ) ↔ 0 < sin ((k + 1) * θ)) ∧
        (0 ≤ (S ℝ k).eval (2 * cos θ) ↔ 0 ≤ sin ((k + 1) * θ)) := by
    have h1 := S_two_mul_real_cos θ k
    have h2 := sin_pos_of_pos_of_lt_pi hθ hθ'
    push_cast at h1
    rw [← h1]
    exact ⟨(mul_pos_iff_of_pos_right h2).symm, (mul_nonneg_iff_of_pos_right h2).symm⟩
  constructor
  · rintro (⟨n, hn, rfl⟩ | h2) m hm
    · have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      have h1 : π / n < π := div_lt_self pi_pos (by exact_mod_cast (by omega : 1 < n))
      rw [(key _ (by positivity) h1 m).2]
      by_cases hmn : m + 1 ≤ n
      · refine sin_nonneg_of_nonneg_of_le_pi (by positivity) ?_
        rw [mul_div_assoc', div_le_iff₀ hn0, mul_comm]
        gcongr
        exact_mod_cast hmn
      · have h3 := (key _ (by positivity) h1 (n - 1)).1.1 (hm (n - 1) (by omega))
        rw [Nat.cast_sub (by omega), Nat.cast_one, sub_add_cancel, mul_div_cancel₀ _ hn0.ne',
          sin_pi] at h3
        exact absurd h3 (lt_irrefl 0)
    · exact zero_le_one.trans (one_le_eval_S h2 m).1
  · intro hS
    by_cases h2 : 2 ≤ δ
    · exact Or.inr h2
    push Not at h2
    have hcos : 2 * cos (arccos (δ / 2)) = δ := by
      rw [cos_arccos (by linarith) (by linarith)]
      ring
    set θ := arccos (δ / 2) with hθ
    have hθ0 : 0 < θ := arccos_pos.2 (by linarith)
    have hθ1 : θ < π / 2 := arccos_lt_pi_div_two.2 (by linarith)
    have hex : ∃ n : ℕ, π ≤ (n + 1) * θ := by
      obtain ⟨n, hn⟩ := exists_nat_ge (π / θ)
      refine ⟨n, ?_⟩
      rw [div_le_iff₀ hθ0] at hn
      linarith
    classical
    let n := Nat.find hex
    have hn : π ≤ (n + 1) * θ := Nat.find_spec hex
    have hlt (k : ℕ) (hk : k < n) : (k + 1) * θ < π := not_le.1 (Nat.find_min hex hk)
    have h3 := hS n fun k hk => by
      rw [← hcos]
      exact (key θ hθ0 (by linarith) k).1.2 (sin_pos_of_pos_of_lt_pi (by positivity) (hlt k hk))
    rw [← hcos, (key θ hθ0 (by linarith) n).2] at h3
    have hn1 : 1 < n := by
      by_contra hn1
      have : (n : ℝ) ≤ 1 := by exact_mod_cast not_lt.1 hn1
      nlinarith
    have h4 : (n + 1) * θ < π + π := by
      have := hlt (n - 1) (by omega)
      rw [Nat.cast_sub (by omega), Nat.cast_one, sub_add_cancel] at this
      nlinarith
    have h5 : (n + 1) * θ = π := by
      refine le_antisymm (not_lt.1 fun h6 => ?_) hn
      have h7 := sin_neg_of_neg_of_neg_pi_lt (x := (n + 1) * θ - 2 * π) (by linarith) (by linarith)
      rw [sin_sub_two_pi] at h7
      linarith
    refine Or.inl ⟨n + 1, by omega, ?_⟩
    rw [← hcos]
    congr 2
    rw [eq_div_iff (by positivity), mul_comm]
    exact_mod_cast h5

end Published2.JonesIndex.DimensionValuesSanity
