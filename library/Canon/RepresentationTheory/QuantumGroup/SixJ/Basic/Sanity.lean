import Canon.RepresentationTheory.QuantumGroup.SixJ.Basic
import Canon.TuraevViro.Admissible
import Canon.TuraevViro.HalfIntegerAdmissible
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Tests for the colours of the `SO(3)` Turaev–Viro theory and their admissible triples

For an odd `r ≥ 3` the colour set is `I_r = {0, 2, …, r - 3}`, and a triple of colours is
admissible when its sum is at most `2 (r - 2)` and the three triangle inequalities hold. The
colour sets and the full lists of admissible triples are computed for `r = 3, 5, 7`, the two
conditions are separated by triples that fail exactly one of them, and the symmetry and parity
properties of admissible triples are proved.
-/

namespace QuantumGroup.Sanity

section TuraevViroColors

/-- The colours at `r = 3`: only `0`. -/
theorem turaevViroColors_three : turaevViroColors 3 = {0} := by decide

/-- The colours at `r = 5`: `0` and `2`. -/
theorem turaevViroColors_five : turaevViroColors 5 = {0, 2} := by decide

/-- The colours at `r = 7`: `0`, `2` and `4`. -/
theorem turaevViroColors_seven : turaevViroColors 7 = {0, 2, 4} := by decide

/-- A colour is an even natural number below `r - 2`. -/
theorem mem_turaevViroColors_iff (r a : ℕ) : a ∈ turaevViroColors r ↔ Even a ∧ a < r - 2 := by
  unfold turaevViroColors
  rw [Finset.mem_filter, Finset.mem_range]
  exact and_comm

/-- For an odd `r ≥ 3`, written `r = 2 k + 3`, the colours are `0, 2, …, 2 k = r - 3`: the
largest colour is `r - 3`, and `r - 2` is none. -/
theorem turaevViroColors_odd (k : ℕ) :
    turaevViroColors (2 * k + 3) = (Finset.range (k + 1)).image (2 * ·) := by
  ext a
  rw [mem_turaevViroColors_iff, Finset.mem_image]
  constructor
  · rintro ⟨⟨m, rfl⟩, h⟩
    exact ⟨m, Finset.mem_range.2 (by omega), by omega⟩
  · rintro ⟨m, hm, rfl⟩
    exact ⟨⟨m, by omega⟩, by have := Finset.mem_range.1 hm; omega⟩

/-- For an odd `r ≥ 3` there are `(r - 1) / 2` colours. -/
theorem card_turaevViroColors_odd (k : ℕ) : (turaevViroColors (2 * k + 3)).card = k + 1 := by
  rw [turaevViroColors_odd, Finset.card_image_of_injective _ (fun a b h => by
    have h' : 2 * a = 2 * b := h
    omega), Finset.card_range]

/-- Odd numbers are no colours, and neither is `r - 2` nor anything above it. -/
theorem notMem_turaevViroColors (r a : ℕ) (h : Odd a ∨ r - 2 ≤ a) : a ∉ turaevViroColors r := by
  rw [mem_turaevViroColors_iff]
  rintro ⟨he, hlt⟩
  rcases h with ho | hle
  · exact (Nat.not_even_iff_odd.2 ho) he
  · omega

end TuraevViroColors

section Admissible

/-- Admissibility is a decidable condition on four natural numbers. -/
local instance decidableAdmissible (r a b c : ℕ) :
    Decidable (IsAdmissibleTuraevViroTriple r a b c) := by
  unfold IsAdmissibleTuraevViroTriple
  infer_instance

/-- At `r = 3` the only admissible triple is `(0, 0, 0)`. -/
theorem admissibleTriples_three :
    (Finset.range 3 ×ˢ Finset.range 3 ×ˢ Finset.range 3).filter
      (fun t => IsAdmissibleTuraevViroTriple 3 t.1 t.2.1 t.2.2) = {(0, 0, 0)} := by
  decide

/-- At `r = 5` there are five admissible triples: `(0, 0, 0)`, the three arrangements of
`(0, 2, 2)`, and `(2, 2, 2)`, whose sum `6` meets the bound `2 (r - 2)`. -/
theorem admissibleTriples_five :
    (Finset.range 5 ×ˢ Finset.range 5 ×ˢ Finset.range 5).filter
      (fun t => IsAdmissibleTuraevViroTriple 5 t.1 t.2.1 t.2.2) =
        {(0, 0, 0), (0, 2, 2), (2, 0, 2), (2, 2, 0), (2, 2, 2)} := by
  decide

/-- At `r = 7` there are fourteen admissible triples. -/
theorem card_admissibleTriples_seven :
    ((Finset.range 7 ×ˢ Finset.range 7 ×ˢ Finset.range 7).filter
      (fun t => IsAdmissibleTuraevViroTriple 7 t.1 t.2.1 t.2.2)).card = 14 := by
  decide

/-- At `r = 7` the triple `(4, 4, 2)` of sum `10 = 2 (r - 2)` is admissible. -/
theorem isAdmissible_seven_four_four_two : IsAdmissibleTuraevViroTriple 7 4 4 2 := by decide

/-- At `r = 7` the triple `(4, 4, 4)` satisfies the triangle inequalities but its sum `12`
exceeds `2 (r - 2) = 10`: it is not admissible. -/
theorem not_isAdmissible_seven_four_four_four : ¬ IsAdmissibleTuraevViroTriple 7 4 4 4 := by
  decide

/-- At `r = 7` the triples `(4, 0, 0)`, `(0, 4, 0)` and `(0, 0, 4)` of colours, of sum `4`, each
fail one triangle inequality: none is admissible. -/
theorem not_isAdmissible_seven_of_triangle :
    ¬ IsAdmissibleTuraevViroTriple 7 4 0 0 ∧ ¬ IsAdmissibleTuraevViroTriple 7 0 4 0 ∧
      ¬ IsAdmissibleTuraevViroTriple 7 0 0 4 := by
  decide

/-- The triple `(1, 1, 2)` satisfies both numerical conditions at `r = 7` but `1` is no colour;
likewise `(6, 2, 4)`, `(2, 6, 4)` and `(2, 4, 6)` at `r = 7`, where `6 > r - 3`. -/
theorem not_isAdmissible_of_not_color :
    ¬ IsAdmissibleTuraevViroTriple 7 1 1 2 ∧ ¬ IsAdmissibleTuraevViroTriple 7 6 2 4 ∧
      ¬ IsAdmissibleTuraevViroTriple 7 2 6 4 ∧ ¬ IsAdmissibleTuraevViroTriple 7 2 4 6 := by
  decide

/-- Admissibility is invariant under exchanging the first two entries. -/
theorem isAdmissible_swap (r a b c : ℕ) :
    IsAdmissibleTuraevViroTriple r a b c ↔ IsAdmissibleTuraevViroTriple r b a c := by
  unfold IsAdmissibleTuraevViroTriple
  constructor <;> rintro ⟨h1, h2, h3, h4, h5, h6, h7⟩ <;>
    exact ⟨h2, h1, h3, by omega, h6, h5, by omega⟩

/-- Admissibility is invariant under cyclic rotation of the entries. -/
theorem isAdmissible_rotate (r a b c : ℕ) :
    IsAdmissibleTuraevViroTriple r a b c ↔ IsAdmissibleTuraevViroTriple r b c a := by
  unfold IsAdmissibleTuraevViroTriple
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7⟩
    exact ⟨h2, h3, h1, by omega, by omega, by omega, by omega⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7⟩
    exact ⟨h3, h1, h2, by omega, by omega, by omega, by omega⟩

/-- In an admissible triple `a + b - c`, `b + c - a`, `c + a - b` and `a + b + c` are even and
non-negative, and half the sum is at most `r - 2`: the numbers
`(a + b - c) / 2`, …, `(a + b + c) / 2 + 1 ≤ r - 1` entering the quantum factorials of the
triangle coefficient are natural numbers below `r`. -/
theorem isAdmissible_halves {r a b c : ℕ} (h : IsAdmissibleTuraevViroTriple r a b c) :
    ∃ x y z : ℕ, a + b = c + 2 * x ∧ b + c = a + 2 * y ∧ c + a = b + 2 * z ∧
      a + b + c = 2 * (x + y + z) ∧ x + y + z ≤ r - 2 := by
  obtain ⟨ha, hb, hc, hs, h1, h2, h3⟩ := h
  rw [mem_turaevViroColors_iff] at ha hb hc
  obtain ⟨⟨i, rfl⟩, -⟩ := ha
  obtain ⟨⟨j, rfl⟩, -⟩ := hb
  obtain ⟨⟨k, rfl⟩, -⟩ := hc
  exact ⟨i + j - k, j + k - i, k + i - j, by omega, by omega, by omega, by omega, by omega⟩

/-- The triple `(0, a, a)` is admissible for every colour `a`: the triangle inequalities are
not strict. -/
theorem isAdmissible_zero_left {r a : ℕ} (ha : a ∈ turaevViroColors r) :
    IsAdmissibleTuraevViroTriple r 0 a a := by
  have h := (mem_turaevViroColors_iff r a).1 ha
  refine ⟨(mem_turaevViroColors_iff r 0).2 ⟨⟨0, rfl⟩, by omega⟩, ha, ha, by omega, by omega,
    by omega, by omega⟩

/-- The triple `(a, 0, 0)` with `a ≠ 0` is never admissible. -/
theorem not_isAdmissible_zero_right {r a : ℕ} (ha : a ≠ 0) :
    ¬ IsAdmissibleTuraevViroTriple r a 0 0 := by
  rintro ⟨-, -, -, -, h, -, -⟩
  omega

end Admissible

section SpinTriple

/-- A triple of rationals is admissible exactly when the three numbers `b₀ + b₁ - b₂`,
`b₀ + b₂ - b₁` and `b₁ + b₂ - b₀` are natural numbers; the entries are then the half-sums
`(x + y) / 2`, `(x + z) / 2`, `(y + z) / 2`. -/
theorem isAdmissibleSpinTriple_iff_exists_nat (b₀ b₁ b₂ : ℚ) :
    IsAdmissibleSpinTriple b₀ b₁ b₂ ↔
      ∃ x y z : ℕ, b₀ + b₁ - b₂ = x ∧ b₀ + b₂ - b₁ = y ∧ b₁ + b₂ - b₀ = z := by
  constructor
  · rintro ⟨⟨n₀, n₁, n₂, h₀, h₁, h₂⟩, t₂, t₁, t₀, n, hn⟩
    have hx : (n₂ : ℚ) ≤ n := by rw [← hn, ← h₂]; linarith
    have hy : (n₁ : ℚ) ≤ n := by rw [← hn, ← h₁]; linarith
    have hz : (n₀ : ℚ) ≤ n := by rw [← hn, ← h₀]; linarith
    refine ⟨n - n₂, n - n₁, n - n₀, ?_, ?_, ?_⟩
    · rw [Nat.cast_sub (by exact_mod_cast hx), ← hn, ← h₂]; ring
    · rw [Nat.cast_sub (by exact_mod_cast hy), ← hn, ← h₁]; ring
    · rw [Nat.cast_sub (by exact_mod_cast hz), ← hn, ← h₀]; ring
  · rintro ⟨x, y, z, hx, hy, hz⟩
    have x0 : (0 : ℚ) ≤ x := Nat.cast_nonneg x
    have y0 : (0 : ℚ) ≤ y := Nat.cast_nonneg y
    have z0 : (0 : ℚ) ≤ z := Nat.cast_nonneg z
    refine ⟨⟨x + y, x + z, y + z, ?_, ?_, ?_⟩, by linarith, by linarith, by linarith,
      x + y + z, ?_⟩
    · push_cast; linarith
    · push_cast; linarith
    · push_cast; linarith
    · push_cast; linarith

/-- The triple `(1/2, 1/2, 1)`, where the first triangle inequality is an equality, is
admissible: its sum is `2`. -/
theorem isAdmissibleSpinTriple_half_half_one : IsAdmissibleSpinTriple (1 / 2) (1 / 2) 1 :=
  (isAdmissibleSpinTriple_iff_exists_nat _ _ _).2 ⟨0, 1, 1, by norm_num, by norm_num, by norm_num⟩

/-- The triple `(1, 1, 1)` of sum `3` is admissible: the sum need not be even. -/
theorem isAdmissibleSpinTriple_one_one_one : IsAdmissibleSpinTriple 1 1 1 :=
  (isAdmissibleSpinTriple_iff_exists_nat _ _ _).2 ⟨1, 1, 1, by norm_num, by norm_num, by norm_num⟩

/-- The triple `(3/2, 1, 1/2)` of sum `3` is admissible. -/
theorem isAdmissibleSpinTriple_three_halves_one_half : IsAdmissibleSpinTriple (3 / 2) 1 (1 / 2) :=
  (isAdmissibleSpinTriple_iff_exists_nat _ _ _).2 ⟨2, 1, 0, by norm_num, by norm_num, by norm_num⟩

/-- The triple `(1/2, 1/2, 1/2)` satisfies the triangle inequalities, but its sum `3/2` is not an
integer: it is not admissible. -/
theorem not_isAdmissibleSpinTriple_half_half_half :
    ¬ IsAdmissibleSpinTriple (1 / 2) (1 / 2) (1 / 2) := by
  rintro ⟨-, -, -, -, n, hn⟩
  have h : (2 * n : ℚ) = 3 := by rw [← hn]; norm_num
  have h' : 2 * n = 3 := by exact_mod_cast h
  omega

/-- The triples `(1/2, 1/2, 2)`, `(1/2, 2, 1/2)` and `(2, 1/2, 1/2)` of half-integers of sum `3`
each fail exactly one of the triangle inequalities: none is admissible. -/
theorem not_isAdmissibleSpinTriple_of_triangle :
    ¬ IsAdmissibleSpinTriple (1 / 2) (1 / 2) 2 ∧ ¬ IsAdmissibleSpinTriple (1 / 2) 2 (1 / 2) ∧
      ¬ IsAdmissibleSpinTriple 2 (1 / 2) (1 / 2) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨-, h, -, -, -⟩; norm_num at h
  · rintro ⟨-, -, h, -, -⟩; norm_num at h
  · rintro ⟨-, -, -, h, -⟩; norm_num at h

/-- The triple `(1/3, 1/3, 1/3)` satisfies the triangle inequalities and has sum `1`, but its
entries are no half-integers: it is not admissible. -/
theorem not_isAdmissibleSpinTriple_third :
    ¬ IsAdmissibleSpinTriple (1 / 3) (1 / 3) (1 / 3) := by
  rintro ⟨⟨n₀, -, -, h₀, -, -⟩, -⟩
  have h : (3 * n₀ : ℚ) = 2 := by rw [← h₀]; norm_num
  have h' : 3 * n₀ = 2 := by exact_mod_cast h
  omega

/-- Admissibility is invariant under exchanging the first two entries. -/
theorem isAdmissibleSpinTriple_swap (b₀ b₁ b₂ : ℚ) :
    IsAdmissibleSpinTriple b₀ b₁ b₂ ↔ IsAdmissibleSpinTriple b₁ b₀ b₂ := by
  simp only [isAdmissibleSpinTriple_iff_exists_nat]
  constructor <;> rintro ⟨x, y, z, hx, hy, hz⟩ <;>
    exact ⟨x, z, y, by linarith, by linarith, by linarith⟩

/-- Admissibility is invariant under cyclic rotation of the entries. -/
theorem isAdmissibleSpinTriple_rotate (b₀ b₁ b₂ : ℚ) :
    IsAdmissibleSpinTriple b₀ b₁ b₂ ↔ IsAdmissibleSpinTriple b₁ b₂ b₀ := by
  simp only [isAdmissibleSpinTriple_iff_exists_nat]
  constructor
  · rintro ⟨x, y, z, hx, hy, hz⟩
    exact ⟨z, x, y, by linarith, by linarith, by linarith⟩
  · rintro ⟨x, y, z, hx, hy, hz⟩
    exact ⟨y, z, x, by linarith, by linarith, by linarith⟩

/-- The entries of an admissible triple are non-negative half-integers, and the conditions may
be stated with absolute values: each entry is at most the absolute value of the sum of the other
two. -/
theorem isAdmissibleSpinTriple_iff_abs (b₀ b₁ b₂ : ℚ) :
    IsAdmissibleSpinTriple b₀ b₁ b₂ ↔
      ((∃ n : ℕ, b₀ = n / 2) ∧ (∃ n : ℕ, b₁ = n / 2) ∧ (∃ n : ℕ, b₂ = n / 2)) ∧
        (b₂ ≤ |b₀ + b₁| ∧ b₁ ≤ |b₀ + b₂| ∧ b₀ ≤ |b₁ + b₂|) ∧
          ∃ n : ℕ, b₀ + b₁ + b₂ = n := by
  constructor
  · rintro ⟨⟨n₀, n₁, n₂, h₀, h₁, h₂⟩, t₂, t₁, t₀, hn⟩
    exact ⟨⟨⟨n₀, by linarith⟩, ⟨n₁, by linarith⟩, ⟨n₂, by linarith⟩⟩,
      ⟨t₂.trans (le_abs_self _), t₁.trans (le_abs_self _), t₀.trans (le_abs_self _)⟩, hn⟩
  · rintro ⟨⟨⟨n₀, h₀⟩, ⟨n₁, h₁⟩, ⟨n₂, h₂⟩⟩, ⟨t₂, t₁, t₀⟩, hn⟩
    have p₀ : (0 : ℚ) ≤ b₀ := by rw [h₀]; positivity
    have p₁ : (0 : ℚ) ≤ b₁ := by rw [h₁]; positivity
    have p₂ : (0 : ℚ) ≤ b₂ := by rw [h₂]; positivity
    rw [abs_of_nonneg (add_nonneg p₀ p₁)] at t₂
    rw [abs_of_nonneg (add_nonneg p₀ p₂)] at t₁
    rw [abs_of_nonneg (add_nonneg p₁ p₂)] at t₀
    exact ⟨⟨n₀, n₁, n₂, by linarith, by linarith, by linarith⟩, t₂, t₁, t₀, hn⟩

/-- In terms of the doubled entries `i = 2 b₀`, `j = 2 b₁`, `k = 2 b₂`: the triple of halves of
three natural numbers is admissible exactly when these satisfy the triangle inequalities and
their sum is even. -/
theorem isAdmissibleSpinTriple_half_iff (i j k : ℕ) :
    IsAdmissibleSpinTriple (i / 2) (j / 2) (k / 2) ↔
      (k ≤ i + j ∧ i ≤ j + k ∧ j ≤ k + i) ∧ Even (i + j + k) := by
  constructor
  · rintro ⟨-, t₂, t₁, t₀, n, hn⟩
    have e : ((i + j + k : ℕ) : ℚ) = ((2 * n : ℕ) : ℚ) := by push_cast; linarith
    have e' : i + j + k = 2 * n := by exact_mod_cast e
    have a₂ : ((k : ℕ) : ℚ) ≤ ((i + j : ℕ) : ℚ) := by push_cast; linarith
    have a₁ : ((j : ℕ) : ℚ) ≤ ((k + i : ℕ) : ℚ) := by push_cast; linarith
    have a₀ : ((i : ℕ) : ℚ) ≤ ((j + k : ℕ) : ℚ) := by push_cast; linarith
    exact ⟨⟨by exact_mod_cast a₂, by exact_mod_cast a₀, by exact_mod_cast a₁⟩, n, by omega⟩
  · rintro ⟨⟨t₂, t₀, t₁⟩, n, hn⟩
    have a₂ : ((k : ℕ) : ℚ) ≤ ((i + j : ℕ) : ℚ) := by exact_mod_cast t₂
    have a₁ : ((j : ℕ) : ℚ) ≤ ((k + i : ℕ) : ℚ) := by exact_mod_cast t₁
    have a₀ : ((i : ℕ) : ℚ) ≤ ((j + k : ℕ) : ℚ) := by exact_mod_cast t₀
    have e : ((i + j + k : ℕ) : ℚ) = ((n + n : ℕ) : ℚ) := by exact_mod_cast hn
    push_cast at a₂ a₁ a₀ e
    exact ⟨⟨i, j, k, by ring, by ring, by ring⟩, by linarith, by linarith, by linarith,
      n, by linarith⟩

/-- The triple `(b, b, 0)` is admissible for every non-negative half-integer `b`, and
`(b, 0, 0)` only for `b = 0`. -/
theorem isAdmissibleSpinTriple_zero (n : ℕ) :
    IsAdmissibleSpinTriple (n / 2) (n / 2) 0 ∧
      (IsAdmissibleSpinTriple (n / 2) 0 0 ↔ n = 0) := by
  refine ⟨(isAdmissibleSpinTriple_iff_exists_nat _ _ _).2 ⟨n, 0, 0, by ring, by simp,
    by simp⟩, ?_, ?_⟩
  · rintro ⟨-, -, -, h, -⟩
    have h' : (n : ℚ) ≤ 0 := by linarith
    exact Nat.le_zero.1 (by exact_mod_cast h')
  · rintro rfl
    exact (isAdmissibleSpinTriple_iff_exists_nat _ _ _).2 ⟨0, 0, 0, by norm_num, by norm_num,
      by norm_num⟩

end SpinTriple

section SpinColors

/-- A number is a colour at the level `r` exactly when it is `n / 2` for a natural number
`n ≤ r - 2`. -/
theorem mem_spinColors_iff_exists (r : ℕ) (x : ℚ) :
    x ∈ spinColors r ↔ ∃ n : ℕ, n < r - 1 ∧ x = n / 2 := by
  unfold spinColors
  rw [Finset.mem_image]
  constructor
  · rintro ⟨n, hn, rfl⟩
    exact ⟨n, Finset.mem_range.1 hn, rfl⟩
  · rintro ⟨n, hn, rfl⟩
    exact ⟨n, Finset.mem_range.2 hn, rfl⟩

/-- For `r ≥ 2` the colours at the level `r` are the half-integers `c`, the numbers with `2 c` an
integer, with `0 ≤ c ≤ (r - 2) / 2`. -/
theorem mem_spinColors_iff {r : ℕ} (hr : 2 ≤ r) (x : ℚ) :
    x ∈ spinColors r ↔ (∃ m : ℤ, 2 * x = m) ∧ 0 ≤ x ∧ x ≤ ((r : ℚ) - 2) / 2 := by
  rw [mem_spinColors_iff_exists]
  constructor
  · rintro ⟨n, hn, rfl⟩
    refine ⟨⟨n, by push_cast; ring⟩, by positivity, ?_⟩
    have h : (n : ℚ) ≤ (r : ℚ) - 2 := by
      have : n + 2 ≤ r := by omega
      have h' : ((n + 2 : ℕ) : ℚ) ≤ (r : ℚ) := by exact_mod_cast this
      push_cast at h'
      linarith
    linarith
  · rintro ⟨⟨m, hm⟩, h0, h1⟩
    have hm0 : (0 : ℚ) ≤ m := by rw [← hm]; linarith
    have hm0' : 0 ≤ m := by exact_mod_cast hm0
    obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hm0'
    refine ⟨n, ?_, by push_cast at hm; linarith⟩
    have h2 : (n : ℚ) ≤ (r : ℚ) - 2 := by push_cast at hm; linarith
    have h3 : ((n + 2 : ℕ) : ℚ) ≤ (r : ℚ) := by push_cast; linarith
    have h4 : n + 2 ≤ r := by exact_mod_cast h3
    omega

/-- The colours at the level `3`: `0` and `1 / 2`. -/
theorem spinColors_three : spinColors 3 = {0, 1 / 2} := by
  ext x
  rw [mem_spinColors_iff_exists]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨n, hn, rfl⟩
    have : n = 0 ∨ n = 1 := by omega
    rcases this with rfl | rfl <;> norm_num
  · rintro (rfl | rfl)
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact ⟨1, by norm_num, by norm_num⟩

/-- The colours at the level `4`: `0`, `1 / 2` and `1`. -/
theorem spinColors_four : spinColors 4 = {0, 1 / 2, 1} := by
  ext x
  rw [mem_spinColors_iff_exists]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨n, hn, rfl⟩
    have : n = 0 ∨ n = 1 ∨ n = 2 := by omega
    rcases this with rfl | rfl | rfl <;> norm_num
  · rintro (rfl | rfl | rfl)
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact ⟨1, by norm_num, by norm_num⟩
    · exact ⟨2, by norm_num, by norm_num⟩

/-- There are `r - 1` colours at the level `r`. -/
theorem card_spinColors (r : ℕ) : (spinColors r).card = r - 1 := by
  unfold spinColors
  rw [Finset.card_image_of_injective _ (fun a b h => by
    have h' : (a : ℚ) / 2 = (b : ℚ) / 2 := h
    have h'' : (a : ℚ) = b := by linarith
    exact_mod_cast h''), Finset.card_range]

/-- The largest colour at a level `r ≥ 2` is `(r - 2) / 2`. -/
theorem spinColors_max {r : ℕ} (hr : 2 ≤ r) :
    ((r : ℚ) - 2) / 2 ∈ spinColors r ∧ ∀ x ∈ spinColors r, x ≤ ((r : ℚ) - 2) / 2 := by
  refine ⟨(mem_spinColors_iff hr _).2 ⟨⟨(r : ℤ) - 2, by push_cast; ring⟩, ?_, le_refl _⟩,
    fun x hx => ((mem_spinColors_iff hr x).1 hx).2.2⟩
  have : (2 : ℚ) ≤ r := by exact_mod_cast hr
  linarith

/-- The numbers `1 / 4` and `1 / 3` are never colours, a negative number is never a colour, and
`(r - 1) / 2` is not a colour at the level `r`. -/
theorem notMem_spinColors (r : ℕ) :
    (1 / 4 : ℚ) ∉ spinColors r ∧ (1 / 3 : ℚ) ∉ spinColors r ∧ (-1 / 2 : ℚ) ∉ spinColors r ∧
      ((r : ℚ) - 1) / 2 ∉ spinColors r := by
  simp only [mem_spinColors_iff_exists, not_exists, not_and]
  refine ⟨fun n _ h => ?_, fun n _ h => ?_, fun n _ h => ?_, fun n hn h => ?_⟩
  · have h2 : (2 * n : ℚ) = 1 := by linarith
    have h3 : 2 * n = 1 := by exact_mod_cast h2
    omega
  · have h2 : (3 * n : ℚ) = 2 := by linarith
    have h3 : 3 * n = 2 := by exact_mod_cast h2
    omega
  · have : (0 : ℚ) ≤ n := Nat.cast_nonneg n
    linarith
  · have h2 : ((n + 1 : ℕ) : ℚ) = r := by push_cast; linarith
    have h3 : n + 1 = r := by exact_mod_cast h2
    omega

/-- The colours at the level `r` are the halves of the integer colours `0, …, r - 2` of the
same level. -/
theorem spinColors_eq_image_levelColors (r : ℕ) :
    spinColors r = (levelColors r).image fun n : ℕ => (n : ℚ) / 2 := rfl

/-- For odd `r` the colours that are integers are the halves of the even colours
`0, 2, …, r - 3` of the `SO(3)` theory. -/
theorem mem_spinColors_odd_and_int_iff (k : ℕ) (x : ℚ) :
    (x ∈ spinColors (2 * k + 3) ∧ ∃ m : ℤ, x = m) ↔
      ∃ n ∈ turaevViroColors (2 * k + 3), x = (n : ℚ) / 2 := by
  rw [mem_spinColors_iff_exists]
  constructor
  · rintro ⟨⟨n, hn, rfl⟩, m, hm⟩
    have h2 : (n : ℚ) = 2 * m := by linarith
    have h3 : (n : ℤ) = 2 * m := by exact_mod_cast h2
    refine ⟨n, ?_, rfl⟩
    rw [mem_turaevViroColors_iff]
    exact ⟨⟨m.toNat, by omega⟩, by omega⟩
  · rintro ⟨n, hn, rfl⟩
    rw [mem_turaevViroColors_iff] at hn
    obtain ⟨⟨m, rfl⟩, h⟩ := hn
    exact ⟨⟨m + m, by omega, rfl⟩, m, by push_cast; ring⟩

/-- For even `r` the largest colour `(r - 2) / 2` is an integer, and its double `r - 2` is not
a colour of the `SO(3)` theory. -/
theorem spinColors_even_max (k : ℕ) :
    (k : ℚ) ∈ spinColors (2 * k + 2) ∧ 2 * k ∉ turaevViroColors (2 * k + 2) := by
  refine ⟨(mem_spinColors_iff_exists _ _).2 ⟨2 * k, by omega, by push_cast; ring⟩, ?_⟩
  rw [mem_turaevViroColors_iff]
  omega

end SpinColors

section SpinGlobalDimension

/-- The quantum integer `[n]` at `q` is `(q^n - q^(-n)) / (q - q⁻¹)`, written without
division. -/
theorem sub_inv_mul_balancedInt (q : ℂˣ) (n : ℕ) :
    ((q : ℂ) - (q : ℂ)⁻¹) * balancedInt q n = (q : ℂ) ^ n - (q : ℂ)⁻¹ ^ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [balancedInt]
  have hx : (q : ℂ) ≠ 0 := q.ne_zero
  have hs : (n : ℤ).sign = 1 := Int.sign_eq_one_of_pos (by exact_mod_cast hn)
  simp only [balancedInt, hs, Int.natAbs_natCast, Int.cast_one, one_mul, Finset.mul_sum,
    Units.val_zpow_eq_zpow_val]
  have key : ∀ k ∈ Finset.range n, ((q : ℂ) - (q : ℂ)⁻¹) * (q : ℂ) ^ ((n : ℤ) - 1 - 2 * k) =
      (q : ℂ) ^ ((n : ℤ) - 2 * (k : ℕ)) - (q : ℂ) ^ ((n : ℤ) - 2 * ((k + 1 : ℕ) : ℤ)) := by
    intro k _
    have h1 := zpow_add_one₀ hx ((n : ℤ) - 1 - 2 * k)
    have h2 := zpow_sub_one₀ hx ((n : ℤ) - 1 - 2 * k)
    have e1 : (n : ℤ) - 1 - 2 * k + 1 = n - 2 * k := by ring
    have e2 : (n : ℤ) - 1 - 2 * k - 1 = n - 2 * ((k + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [e1] at h1
    rw [e2] at h2
    rw [h1, h2]
    ring
  rw [Finset.sum_congr rfl key,
    Finset.sum_range_sub' (fun i : ℕ => (q : ℂ) ^ ((n : ℤ) - 2 * (i : ℤ)))]
  have e3 : (n : ℤ) - 2 * (n : ℤ) = -(n : ℤ) := by ring
  simp only [Nat.cast_zero, mul_zero, sub_zero, e3, zpow_neg, zpow_natCast, inv_pow]

/-- The quantum dimension of the colour `n / 2` is `(-1)^n [n + 1]`. -/
theorem spinWeight_half (q : ℂˣ) (n : ℕ) :
    spinWeight q ((n : ℚ) / 2) = (-1) ^ n * balancedInt q ((n : ℤ) + 1) := by
  have h : ⌊2 * ((n : ℚ) / 2)⌋ = (n : ℤ) := by
    rw [mul_div_cancel₀ _ (two_ne_zero' ℚ)]
    exact Int.floor_natCast n
  rw [spinWeight, h, zpow_natCast]

/-- The quantum dimension of the colour `0` is `[1] = 1`. -/
theorem spinWeight_zero (q : ℂˣ) : spinWeight q 0 = 1 := by
  have h := spinWeight_half q 0
  simp only [Nat.cast_zero, zero_div, pow_zero, one_mul, zero_add] at h
  rw [h]
  simp [balancedInt]

/-- The quantum dimension of the colour `1 / 2` is `-[2] = -(q + q⁻¹)`. -/
theorem spinWeight_one_half (q : ℂˣ) : spinWeight q (1 / 2) = -((q : ℂ) + (q : ℂ)⁻¹) := by
  have h := spinWeight_half q 1
  simp only [Nat.cast_one, pow_one] at h
  rw [h]
  have h2 : Int.sign 2 = 1 := rfl
  simp [balancedInt, Finset.sum_range_succ, h2]

/-- The quantum dimension of the colour `1` is `[3] = q² + 1 + q⁻²`. -/
theorem spinWeight_one (q : ℂˣ) : spinWeight q 1 = (q : ℂ) ^ 2 + 1 + ((q : ℂ) ^ 2)⁻¹ := by
  have h := spinWeight_half q 2
  have e : ((2 : ℕ) : ℚ) / 2 = 1 := by norm_num
  rw [e] at h
  rw [h]
  have e2 : ((2 : ℕ) : ℤ) + 1 = 3 := by norm_num
  rw [e2]
  have h3 : Int.sign 3 = 1 := rfl
  simp [balancedInt, Finset.sum_range_succ, zpow_neg, h3]

/-- At `q = 1` the quantum dimension of the colour `n / 2` is `(-1)^n (n + 1)`, the signed
dimension of the representation of spin `n / 2`. -/
theorem spinWeight_half_one (n : ℕ) : spinWeight 1 ((n : ℚ) / 2) = (-1) ^ n * ((n : ℂ) + 1) := by
  rw [spinWeight_half]
  have hs : ((n : ℤ) + 1).sign = 1 := Int.sign_eq_one_of_pos (by omega)
  have ha : ((n : ℤ) + 1).natAbs = n + 1 := by omega
  simp [balancedInt, hs, ha]

/-- The sum `η` of the squared quantum dimensions at the level `r` is `[1]² + ⋯ + [r - 1]²`. -/
theorem spinGlobalDimension_eq_sum (q : ℂˣ) (r : ℕ) :
    spinGlobalDimension q r = ∑ n ∈ Finset.range (r - 1), balancedInt q ((n : ℤ) + 1) ^ 2 := by
  unfold spinGlobalDimension spinColors
  rw [Finset.sum_image (fun a _ b _ h => by
    have h' : (a : ℚ) = b := by linarith
    exact_mod_cast h')]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [spinWeight_half, mul_pow, ← pow_mul, mul_comm n 2, pow_mul]
  norm_num

/-- At the level `3` the sum `η` is `1 + (q + q⁻¹)²`. -/
theorem spinGlobalDimension_three (q : ℂˣ) :
    spinGlobalDimension q 3 = 1 + ((q : ℂ) + (q : ℂ)⁻¹) ^ 2 := by
  rw [spinGlobalDimension_eq_sum]
  simp [balancedInt, Finset.sum_range_succ]

/-- At the level `3` the colours are `0` and `1 / 2`; their quantum dimensions are `w_0 = 1` and
`w_{1/2} = -[2] = -(q + q⁻¹)`, with the sign `(-1)^{2i}`, and `η` is the sum of their squares. -/
theorem spinGlobalDimension_three_eq_sq_add_sq (q : ℂˣ) :
    spinWeight q 0 = 1 ∧ spinWeight q (1 / 2) = -((q : ℂ) + (q : ℂ)⁻¹) ∧
      spinGlobalDimension q 3 = spinWeight q 0 ^ 2 + spinWeight q (1 / 2) ^ 2 := by
  refine ⟨spinWeight_zero q, spinWeight_one_half q, ?_⟩
  rw [spinGlobalDimension_three, spinWeight_zero, spinWeight_one_half]
  ring

/-- At `q = 1`, which is no root of unity of the source, the formula gives the sum of the squared
dimensions `1² + 2² + ⋯ + (r - 1)²`; at the level `3` this is `5`. -/
theorem spinGlobalDimension_one_three : spinGlobalDimension 1 3 = 5 := by
  rw [spinGlobalDimension_three]
  norm_num

/-- For a root of unity `q` whose square is a primitive `r`-th root of unity, `r ≥ 2`, the sum
of the squared quantum dimensions is `η = -2r / (q - q⁻¹)²`, written without division. -/
theorem sub_inv_sq_mul_spinGlobalDimension {r : ℕ} {q : ℂˣ} (h : IsTuraevViroRoot r q)
    (hr : 2 ≤ r) : ((q : ℂ) - (q : ℂ)⁻¹) ^ 2 * spinGlobalDimension q r = -2 * r := by
  have hp : IsPrimitiveRoot ((q : ℂ) ^ 2) r := by
    have h' : IsPrimitiveRoot (q ^ 2) r := h
    rw [← IsPrimitiveRoot.coe_units_iff, Units.val_pow_eq_pow_val] at h'
    exact h'
  have hx : (q : ℂ) ≠ 0 := q.ne_zero
  have hp' : IsPrimitiveRoot (((q : ℂ) ^ 2)⁻¹) r := hp.inv
  have g1 := hp.geom_sum_eq_zero (by omega : 1 < r)
  have g2 := hp'.geom_sum_eq_zero (by omega : 1 < r)
  obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
  rw [Finset.sum_range_succ'] at g1 g2
  simp only [pow_zero] at g1 g2
  rw [spinGlobalDimension_eq_sum, Finset.mul_sum]
  have key : ∀ n ∈ Finset.range (m + 1 - 1),
      ((q : ℂ) - (q : ℂ)⁻¹) ^ 2 * balancedInt q ((n : ℤ) + 1) ^ 2 =
        ((q : ℂ) ^ 2) ^ (n + 1) + (((q : ℂ) ^ 2)⁻¹) ^ (n + 1) - 2 := by
    intro n _
    have e := sub_inv_mul_balancedInt q (n + 1)
    push_cast at e
    rw [← mul_pow, e]
    have hqn : (q : ℂ) ^ (n + 1) ≠ 0 := pow_ne_zero _ hx
    rw [inv_pow, inv_pow, ← pow_mul, mul_comm 2 (n + 1), pow_mul]
    field_simp
    ring
  rw [Finset.sum_congr rfl key, Nat.add_sub_cancel, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, Finset.sum_const, Finset.card_range]
  have e1 : ∑ n ∈ Finset.range m, ((q : ℂ) ^ 2) ^ (n + 1) = -1 := by linear_combination g1
  have e2 : ∑ n ∈ Finset.range m, (((q : ℂ) ^ 2)⁻¹) ^ (n + 1) = -1 := by linear_combination g2
  rw [e1, e2]
  push_cast
  simp only [nsmul_eq_mul]
  ring

/-- For such a root of unity the sum `η` does not vanish, so its powers `η^(-|V|)` in the
Turaev–Viro state sum make sense. -/
theorem spinGlobalDimension_ne_zero {r : ℕ} {q : ℂˣ} (h : IsTuraevViroRoot r q) (hr : 2 ≤ r) :
    spinGlobalDimension q r ≠ 0 := by
  intro h0
  have e := sub_inv_sq_mul_spinGlobalDimension h hr
  rw [h0, mul_zero] at e
  have : (r : ℂ) = 0 := by linear_combination (1 / 2 : ℂ) * e
  have : r = 0 := by exact_mod_cast this
  omega

/-- At the level `3`, for every `q` whose square is a primitive cube root of unity, `η = 2`:
then `q + q⁻¹` is `1` or `-1`. -/
theorem spinGlobalDimension_three_of_isTuraevViroRoot {q : ℂˣ} (h : IsTuraevViroRoot 3 q) :
    spinGlobalDimension q 3 = 2 := by
  have hp : IsPrimitiveRoot ((q : ℂ) ^ 2) 3 := by
    have h' : IsPrimitiveRoot (q ^ 2) 3 := h
    rw [← IsPrimitiveRoot.coe_units_iff, Units.val_pow_eq_pow_val] at h'
    exact h'
  have hx : (q : ℂ) ≠ 0 := q.ne_zero
  have g := hp.geom_sum_eq_zero (by norm_num : 1 < 3)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one, zero_add] at g
  rw [spinGlobalDimension_three]
  have hq2 : (q : ℂ) ^ 2 ≠ 0 := pow_ne_zero _ hx
  have e : ((q : ℂ) + (q : ℂ)⁻¹) ^ 2 = 1 := by
    rw [show ((q : ℂ) + (q : ℂ)⁻¹) ^ 2 = ((q : ℂ) ^ 4 + 2 * (q : ℂ) ^ 2 + 1) / (q : ℂ) ^ 2 by
      field_simp; ring, div_eq_one_iff_eq hq2]
    linear_combination g
  rw [e]
  norm_num

end SpinGlobalDimension

section TuraevViroRoot

open Real

/-- A root of the Turaev–Viro theory at the level `r` is a `2r`-th root of unity. -/
theorem IsTuraevViroRoot.pow_two_mul_eq_one {r : ℕ} {q : ℂˣ} (h : IsTuraevViroRoot r q) :
    q ^ (2 * r) = 1 := by
  rw [pow_mul]
  exact IsPrimitiveRoot.pow_eq_one h

/-- The roots of the Turaev–Viro theory at the level `r` are the units of order `2r` together
with, when `r` is odd, the units of order `r`: for `r ≥ 1` these are the primitive `2r`-th roots
of unity and, for odd `r`, the primitive `r`-th roots of unity. -/
theorem isTuraevViroRoot_iff_orderOf (r : ℕ) (q : ℂˣ) :
    IsTuraevViroRoot r q ↔ orderOf q = 2 * r ∨ orderOf q = r ∧ Odd r := by
  unfold IsTuraevViroRoot
  rw [IsPrimitiveRoot.iff_orderOf, orderOf_pow' q two_ne_zero]
  constructor
  · intro h
    rcases Nat.even_or_odd (orderOf q) with he | ho
    · left
      obtain ⟨m, hm⟩ := he
      have hg : (orderOf q).gcd 2 = 2 := Nat.gcd_eq_right (by omega)
      rw [hg] at h
      omega
    · right
      have hg : (orderOf q).gcd 2 = 1 := Nat.Coprime.gcd_eq_one (Nat.coprime_two_right.2 ho)
      rw [hg, Nat.div_one] at h
      exact ⟨h, h ▸ ho⟩
  · rintro (h | ⟨h, ho⟩)
    · have hg : (orderOf q).gcd 2 = 2 := Nat.gcd_eq_right (by omega)
      rw [hg, h]
      omega
    · have hg : (orderOf q).gcd 2 = 1 :=
        Nat.Coprime.gcd_eq_one (Nat.coprime_two_right.2 (h ▸ ho))
      rw [hg, Nat.div_one, h]

/-- A primitive `2r`-th root of unity, such as `exp (π i / r)`, is a root of the Turaev–Viro
theory at the level `r`, for even and for odd `r`. -/
theorem isTuraevViroRoot_of_isPrimitiveRoot_two_mul {r : ℕ} {q : ℂˣ}
    (h : IsPrimitiveRoot q (2 * r)) : IsTuraevViroRoot r q :=
  (isTuraevViroRoot_iff_orderOf r q).2 (Or.inl h.eq_orderOf.symm)

/-- A primitive `r`-th root of unity with `r` odd is a root of the Turaev–Viro theory at the
level `r`. -/
theorem isTuraevViroRoot_of_isPrimitiveRoot_of_odd {r : ℕ} (hr : Odd r) {q : ℂˣ}
    (h : IsPrimitiveRoot q r) : IsTuraevViroRoot r q :=
  (isTuraevViroRoot_iff_orderOf r q).2 (Or.inr ⟨h.eq_orderOf.symm, hr⟩)

/-- A primitive `r`-th root of unity with `r ≥ 2` even is no root of the Turaev–Viro theory at
the level `r`: its square has order `r / 2`. -/
theorem not_isTuraevViroRoot_of_isPrimitiveRoot_of_even {r : ℕ} (hr : Even r) (h0 : 0 < r)
    {q : ℂˣ} (h : IsPrimitiveRoot q r) : ¬ IsTuraevViroRoot r q := by
  rw [isTuraevViroRoot_iff_orderOf, ← h.eq_orderOf]
  rintro (h' | ⟨-, ho⟩)
  · omega
  · exact (Nat.not_odd_iff_even.2 hr) ho

/-- The standard root at the level `r` is the complex number `exp (2 π i / r)`. -/
theorem coe_turaevViroRoot (r : ℕ) :
    (turaevViroRoot r : ℂ) = Complex.exp (2 * π * Complex.I / r) := rfl

/-- For `r ≥ 1` the standard root `exp (2 π i / r)` is a primitive `r`-th root of unity. -/
theorem isPrimitiveRoot_turaevViroRoot {r : ℕ} (hr : 0 < r) :
    IsPrimitiveRoot (turaevViroRoot r) r := by
  rw [← IsPrimitiveRoot.coe_units_iff, coe_turaevViroRoot]
  exact Complex.isPrimitiveRoot_exp r hr.ne'

/-- The standard root `exp (2 π i / r)`, `r ≥ 1`, is a root of the Turaev–Viro theory at the
level `r` exactly when `r` is odd: this is why the convention `q = exp (2 π i / r)` is made for
odd `r` only. -/
theorem isTuraevViroRoot_turaevViroRoot_iff {r : ℕ} (hr : 0 < r) :
    IsTuraevViroRoot r (turaevViroRoot r) ↔ Odd r := by
  constructor
  · intro h
    by_contra ho
    exact not_isTuraevViroRoot_of_isPrimitiveRoot_of_even (Nat.not_odd_iff_even.1 ho) hr
      (isPrimitiveRoot_turaevViroRoot hr) h
  · exact fun ho => isTuraevViroRoot_of_isPrimitiveRoot_of_odd ho (isPrimitiveRoot_turaevViroRoot hr)

/-- At the level `3` the standard root `exp (2 π i / 3)` is a root of the theory. -/
theorem isTuraevViroRoot_turaevViroRoot_three : IsTuraevViroRoot 3 (turaevViroRoot 3) :=
  (isTuraevViroRoot_turaevViroRoot_iff (by norm_num)).2 (by decide)

/-- At the level `4` the standard root `exp (2 π i / 4) = i` is no root of the theory: its
square `-1` is not a primitive fourth root of unity. -/
theorem not_isTuraevViroRoot_turaevViroRoot_four : ¬ IsTuraevViroRoot 4 (turaevViroRoot 4) :=
  fun h => absurd ((isTuraevViroRoot_turaevViroRoot_iff (by norm_num)).1 h) (by decide)

/-- The standard roots at the levels `1`, `2` and `4` are `1`, `-1` and `i`. -/
theorem coe_turaevViroRoot_one_two_four :
    (turaevViroRoot 1 : ℂ) = 1 ∧ (turaevViroRoot 2 : ℂ) = -1 ∧
      (turaevViroRoot 4 : ℂ) = Complex.I := by
  refine ⟨?_, ?_, ?_⟩
  · rw [coe_turaevViroRoot]
    simp [Complex.exp_two_pi_mul_I]
  · rw [coe_turaevViroRoot]
    have : (2 * (π : ℂ) * Complex.I / ((2 : ℕ) : ℂ)) = π * Complex.I := by push_cast; ring
    rw [this, Complex.exp_pi_mul_I]
  · rw [coe_turaevViroRoot]
    have : (2 * (π : ℂ) * Complex.I / ((4 : ℕ) : ℂ)) = π / 2 * Complex.I := by push_cast; ring
    rw [this, Complex.exp_mul_I]
    simp

/-- The unit `-1` is a root of the Turaev–Viro theory at the level `1`, and at no other level;
the unit `1` likewise. -/
theorem isTuraevViroRoot_neg_one_iff (r : ℕ) :
    (IsTuraevViroRoot r (-1) ↔ r = 1) ∧ (IsTuraevViroRoot r 1 ↔ r = 1) := by
  unfold IsTuraevViroRoot
  have h1 : ((-1 : ℂˣ)) ^ 2 = 1 := by norm_num
  rw [h1, one_pow]
  exact ⟨IsPrimitiveRoot.one_left_iff, IsPrimitiveRoot.one_left_iff⟩

/-- For a root `q` of the theory at the level `r` the quantum integers `[1], …, [r - 1]` do not
vanish, so the quantum factorials up to `[r - 1]!` can be inverted. -/
theorem IsTuraevViroRoot.balancedInt_ne_zero {r : ℕ} {q : ℂˣ} (h : IsTuraevViroRoot r q)
    {n : ℕ} (hn : 0 < n) (hnr : n < r) : balancedInt q (n : ℤ) ≠ 0 := by
  intro h0
  have hp : IsPrimitiveRoot ((q : ℂ) ^ 2) r := by
    have h' : IsPrimitiveRoot (q ^ 2) r := h
    rw [← IsPrimitiveRoot.coe_units_iff, Units.val_pow_eq_pow_val] at h'
    exact h'
  have hx : (q : ℂ) ≠ 0 := q.ne_zero
  have key := sub_inv_mul_balancedInt q n
  rw [h0, mul_zero, inv_pow] at key
  have hqn : (q : ℂ) ^ n ≠ 0 := pow_ne_zero _ hx
  have h2n : ((q : ℂ) ^ 2) ^ n = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, sq]
    have h1 : (q : ℂ) ^ n = ((q : ℂ) ^ n)⁻¹ := by linear_combination -key
    calc (q : ℂ) ^ n * (q : ℂ) ^ n = (q : ℂ) ^ n * ((q : ℂ) ^ n)⁻¹ := by rw [← h1]
      _ = 1 := mul_inv_cancel₀ hqn
  exact absurd (Nat.le_of_dvd hn (hp.dvd_of_pow_eq_one n h2n)) (by omega)

/-- For a root `q` of the theory at the level `r ≥ 2` the quantum integer `[r]` vanishes. -/
theorem IsTuraevViroRoot.balancedInt_self {r : ℕ} {q : ℂˣ} (h : IsTuraevViroRoot r q)
    (hr : 2 ≤ r) : balancedInt q (r : ℤ) = 0 := by
  have hp : IsPrimitiveRoot ((q : ℂ) ^ 2) r := by
    have h' : IsPrimitiveRoot (q ^ 2) r := h
    rw [← IsPrimitiveRoot.coe_units_iff, Units.val_pow_eq_pow_val] at h'
    exact h'
  have hx : (q : ℂ) ≠ 0 := q.ne_zero
  have key := sub_inv_mul_balancedInt q r
  have hq2 : (q : ℂ) ^ 2 ≠ 1 := hp.ne_one (by omega)
  have hne : (q : ℂ) - (q : ℂ)⁻¹ ≠ 0 := by
    intro h0
    apply hq2
    have : (q : ℂ) = (q : ℂ)⁻¹ := by linear_combination h0
    rw [sq]
    nth_rewrite 2 [this]
    exact mul_inv_cancel₀ hx
  have hr1 : (q : ℂ) ^ r * (q : ℂ) ^ r = 1 := by
    rw [← sq, ← pow_mul, mul_comm, pow_mul]
    exact hp.pow_eq_one
  have hzero : (q : ℂ) ^ r - (q : ℂ)⁻¹ ^ r = 0 := by
    have hqr : (q : ℂ) ^ r ≠ 0 := pow_ne_zero _ hx
    rw [inv_pow, sub_eq_zero]
    exact eq_inv_of_mul_eq_one_left hr1
  rw [hzero] at key
  exact (mul_eq_zero.1 key).resolve_left hne

end TuraevViroRoot

section ColorTriple

/-- The colours at the level `r` are the integers `0, …, r - 2`. -/
theorem mem_levelColors_iff (r i : ℕ) : i ∈ levelColors r ↔ i + 2 ≤ r := by
  unfold levelColors
  rw [Finset.mem_range]
  omega

/-- The colours at the levels `3` and `4`. -/
theorem levelColors_three_four : levelColors 3 = {0, 1} ∧ levelColors 4 = {0, 1, 2} := by
  constructor <;> decide

/-- Admissibility of a triple of colours at a level is a decidable condition. -/
local instance decidableColorTriple (r i j k : ℕ) : Decidable (IsAdmissibleColorTriple r i j k) := by
  unfold IsAdmissibleColorTriple
  infer_instance

/-- At the level `3` the admissible triples are `(0, 0, 0)` and the three arrangements of
`(0, 1, 1)`. -/
theorem admissibleColorTriples_three :
    (Finset.range 3 ×ˢ Finset.range 3 ×ˢ Finset.range 3).filter
      (fun t => IsAdmissibleColorTriple 3 t.1 t.2.1 t.2.2) =
        {(0, 0, 0), (0, 1, 1), (1, 0, 1), (1, 1, 0)} := by
  decide

/-- At the level `4` there are ten admissible triples: `(0, 0, 0)` and the arrangements of
`(0, 1, 1)`, `(0, 2, 2)` and `(1, 1, 2)`. -/
theorem card_admissibleColorTriples_four :
    ((Finset.range 4 ×ˢ Finset.range 4 ×ˢ Finset.range 4).filter
      (fun t => IsAdmissibleColorTriple 4 t.1 t.2.1 t.2.2)).card = 10 := by
  decide

/-- At the level `4` the triple `(1, 1, 2)`, of sum `4 = 2 (r - 2)` and with `2 = 1 + 1`, is
admissible: neither the bound on the sum nor the triangle inequalities are strict. -/
theorem isAdmissibleColorTriple_four_one_one_two : IsAdmissibleColorTriple 4 1 1 2 := by decide

/-- At the level `4` the triple `(2, 2, 2)` satisfies the triangle inequalities and has an even
sum, but the sum `6` exceeds `2 (r - 2) = 4`: it is not admissible. At the level `5` it is. -/
theorem isAdmissibleColorTriple_two_two_two :
    ¬ IsAdmissibleColorTriple 4 2 2 2 ∧ IsAdmissibleColorTriple 5 2 2 2 := by decide

/-- The triples `(2, 0, 0)`, `(0, 2, 0)` and `(0, 0, 2)` each fail one triangle inequality, and
`(1, 1, 1)` has an odd sum: none is admissible at the level `5`. -/
theorem not_isAdmissibleColorTriple_five :
    ¬ IsAdmissibleColorTriple 5 2 0 0 ∧ ¬ IsAdmissibleColorTriple 5 0 2 0 ∧
      ¬ IsAdmissibleColorTriple 5 0 0 2 ∧ ¬ IsAdmissibleColorTriple 5 1 1 1 := by decide

/-- The triple `(3, 3, 0)` meets the triangle inequalities and the parity condition, but at the
level `4` the number `3` is not a colour and the sum `6` exceeds `2 (r - 2) = 4`: the triple is not
admissible there. At the level `5` it is. -/
theorem not_isAdmissibleColorTriple_four_three_three_zero :
    ¬ IsAdmissibleColorTriple 4 3 3 0 ∧ IsAdmissibleColorTriple 5 3 3 0 := by decide

/-- For `r ≥ 2` three natural numbers that satisfy the triangle inequalities, have an even sum and
meet the bound `2 (r - 2)` on it are colours at the level `r`, since the largest of them is at most
half the sum. -/
theorem isAdmissibleColorTriple_of_sum_le {r i j k : ℕ} (hr : 2 ≤ r) (hk : k ≤ i + j)
    (hi : i ≤ j + k) (hj : j ≤ k + i) (he : Even (i + j + k)) (hs : i + j + k ≤ 2 * (r - 2)) :
    IsAdmissibleColorTriple r i j k := by
  unfold IsAdmissibleColorTriple
  simp only [mem_levelColors_iff]
  exact ⟨by omega, by omega, by omega, hk, hi, hj, he, hs⟩

/-- The largest colour `r - 2` at the level `r` joins the colours `j` and `r - 2 - j` and no other
pair: fusion with it is the involution `j ↦ r - 2 - j` of the colours. -/
theorem isAdmissibleColorTriple_max_iff {r : ℕ} (hr : 2 ≤ r) (j k : ℕ) :
    IsAdmissibleColorTriple r (r - 2) j k ↔ j + k = r - 2 := by
  unfold IsAdmissibleColorTriple
  simp only [mem_levelColors_iff]
  constructor
  · rintro ⟨-, -, -, -, h1, -, -, h2⟩
    omega
  · intro h
    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, ⟨r - 2, by omega⟩, by omega⟩

/-- Admissibility is invariant under exchanging the first two colours and under rotating the
three colours. -/
theorem isAdmissibleColorTriple_symm (r i j k : ℕ) :
    (IsAdmissibleColorTriple r i j k ↔ IsAdmissibleColorTriple r j i k) ∧
      (IsAdmissibleColorTriple r i j k ↔ IsAdmissibleColorTriple r j k i) := by
  unfold IsAdmissibleColorTriple
  have e1 : i + j + k = j + i + k := by omega
  have e2 : i + j + k = j + k + i := by omega
  constructor
  · rw [e1]
    constructor <;> rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ <;>
      exact ⟨h2, h1, h3, by omega, by omega, by omega, h7, h8⟩
  · rw [e2]
    constructor <;> rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
    · exact ⟨h2, h3, h1, by omega, by omega, by omega, h7, h8⟩
    · exact ⟨h3, h1, h2, by omega, by omega, by omega, h7, h8⟩

/-- **Integer colours are twice the half-integer ones**: the triple `(i, j, k)` is admissible at a
level exactly when `(i / 2, j / 2, k / 2)` is an admissible triple of half-integer colours there. -/
theorem isAdmissibleColorTriple_iff_halfInteger (r i j k : ℕ) :
    IsAdmissibleColorTriple r i j k ↔
      TuraevViro.HalfInteger.IsAdmissibleTriple r (i / 2) (j / 2) (k / 2) := by
  unfold IsAdmissibleColorTriple TuraevViro.HalfInteger.IsAdmissibleTriple
  simp only [mem_levelColors_iff]
  constructor
  · rintro ⟨hi, hj, hk, h1, h2, h3, ⟨s, hs⟩, h4⟩
    have h1 : (k : ℚ) ≤ i + j := mod_cast h1
    have h2 : (i : ℚ) ≤ j + k := mod_cast h2
    have h3 : (j : ℚ) ≤ k + i := mod_cast h3
    have hs : (i : ℚ) + j + k = s + s := mod_cast hs
    have h4 : (i : ℚ) + j + k + 4 ≤ 2 * r := mod_cast (by omega : i + j + k + 4 ≤ 2 * r)
    exact ⟨⟨i, j, k, ⟨hi, hj, hk⟩, rfl, rfl, rfl⟩, ⟨by linarith, by linarith, by linarith⟩,
      ⟨s, by push_cast; linarith⟩, by linarith⟩
  · rintro ⟨⟨a, b, c, ⟨hi, hj, hk⟩, ha, hb, hc⟩, ⟨h1, h2, h3⟩, ⟨s, hs⟩, h4⟩
    obtain rfl : i = a := mod_cast (by linarith : (i : ℚ) = a)
    obtain rfl : j = b := mod_cast (by linarith : (j : ℚ) = b)
    obtain rfl : k = c := mod_cast (by linarith : (k : ℚ) = c)
    have h1 : k ≤ i + j := mod_cast (by linarith : (k : ℚ) ≤ i + j)
    have h2 : i ≤ j + k := mod_cast (by linarith : (i : ℚ) ≤ j + k)
    have h3 : j ≤ k + i := mod_cast (by linarith : (j : ℚ) ≤ k + i)
    have hs : ((i + j + k : ℕ) : ℤ) = s + s := mod_cast (by linarith : (i : ℚ) + j + k = s + s)
    have h4 : i + j + k + 4 ≤ 2 * r := mod_cast (by linarith : (i : ℚ) + j + k + 4 ≤ 2 * r)
    exact ⟨hi, hj, hk, h1, h2, h3, Int.even_coe_nat _ |>.1 ⟨s, hs⟩, by omega⟩

/-- The triple `(0, k, k)` is admissible for every colour `k`, and `(0, j, k)` with `j ≠ k` is
never admissible: the colour `0` joins a colour only to itself. -/
theorem isAdmissibleColorTriple_zero_iff (r j k : ℕ) :
    IsAdmissibleColorTriple r 0 j k ↔ j = k ∧ k ∈ levelColors r := by
  unfold IsAdmissibleColorTriple
  simp only [mem_levelColors_iff]
  constructor
  · rintro ⟨-, h2, h3, h4, h5, h6, -, -⟩
    exact ⟨by omega, h3⟩
  · rintro ⟨rfl, h⟩
    exact ⟨by omega, h, h, by omega, by omega, by omega, ⟨j, by omega⟩, by omega⟩

/-- Admissibility at the level `r` is the condition of the same name on the triples of colours
of the Turaev–Viro state sums of glued tetrahedra. -/
theorem isAdmissibleColorTriple_iff_admissible (r i j k : ℕ) :
    IsAdmissibleColorTriple r i j k ↔ TuraevViro.Admissible r i j k := by
  unfold IsAdmissibleColorTriple TuraevViro.Admissible
  simp only [mem_levelColors_iff]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
    exact ⟨h1, h2, h3, h4, h5, h6, h7, by omega⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
    exact ⟨h1, h2, h3, h4, h5, h6, h7, by omega⟩

/-- For odd `r` the admissible triples of the `SO(3)` theory are the admissible triples of even
colours. -/
theorem isAdmissibleTuraevViroTriple_odd_iff (m a b c : ℕ) :
    IsAdmissibleTuraevViroTriple (2 * m + 3) a b c ↔
      IsAdmissibleColorTriple (2 * m + 3) a b c ∧ Even a ∧ Even b ∧ Even c := by
  unfold IsAdmissibleTuraevViroTriple IsAdmissibleColorTriple
  simp only [mem_levelColors_iff, mem_turaevViroColors_iff]
  constructor
  · rintro ⟨⟨ha, ha'⟩, ⟨hb, hb'⟩, ⟨hc, hc'⟩, h4, h5, h6, h7⟩
    refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega, ?_, by omega⟩, ha, hb, hc⟩
    exact (ha.add hb).add hc
  · rintro ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8⟩, ⟨x, rfl⟩, ⟨y, rfl⟩, ⟨z, rfl⟩⟩
    exact ⟨⟨⟨x, rfl⟩, by omega⟩, ⟨⟨y, rfl⟩, by omega⟩, ⟨⟨z, rfl⟩, by omega⟩, by omega, by omega,
      by omega, by omega⟩

end ColorTriple

section ThetaSymbol

/-- The theta symbol of the triple `(0, 0, 0)` is `1`, for every `q`. -/
theorem thetaSymbol_zero_zero_zero (q : ℂˣ) : thetaSymbol q 0 0 0 = 1 := by
  simp [thetaSymbol, balancedFactorial, balancedInt]

/-- The theta symbol of the triple `(1, 1, 0)` is `-1 / [2]`, where `[2] = q + q⁻¹`. -/
theorem thetaSymbol_one_one_zero (q : ℂˣ) :
    thetaSymbol q 1 1 0 = -((q : ℂ) + (q : ℂ)⁻¹)⁻¹ := by
  simp [thetaSymbol, balancedFactorial, balancedInt, Finset.prod_range_succ,
    Finset.sum_range_succ]
  ring_nf

/-- At `q = 2`, which is not a root of unity, the theta symbol of `(1, 1, 0)` is `-2 / 5`:
here `[2] = 5 / 2`. -/
theorem thetaSymbol_two_one_one_zero :
    thetaSymbol (Units.mk0 (2 : ℂ) two_ne_zero) 1 1 0 = -2 / 5 := by
  norm_num [thetaSymbol, balancedFactorial, balancedInt, Finset.prod_range_succ,
    Finset.sum_range_succ, Units.val_zpow_eq_zpow_val]

/-- At `q = 2` the theta symbol of `(1, 1, 2)` is `1 / ([2] [3]) = 8 / 105`: here `[2] = 5 / 2`
and `[3] = 21 / 4`, and the sign is `+1` because half the sum of the triple is even. -/
theorem thetaSymbol_two_one_one_two :
    thetaSymbol (Units.mk0 (2 : ℂ) two_ne_zero) 1 1 2 = 8 / 105 := by
  norm_num [thetaSymbol, balancedFactorial, balancedInt, Finset.prod_range_succ,
    Finset.sum_range_succ, Units.val_zpow_eq_zpow_val]

/-- At `q = 2` the theta symbol of `(2, 2, 2)` is `-1 / ([2] [3] [4]) = -64 / 8925`. -/
theorem thetaSymbol_two_two_two_two :
    thetaSymbol (Units.mk0 (2 : ℂ) two_ne_zero) 2 2 2 = -64 / 8925 := by
  norm_num [thetaSymbol, balancedFactorial, balancedInt, Finset.prod_range_succ,
    Finset.sum_range_succ, Units.val_zpow_eq_zpow_val]

/-- At `q = 1` the quantum integers are the integers, and the theta symbols are the classical
ones: `-1 / 2!` for `(1, 1, 0)` and `-1 / 4!` for `(2, 2, 2)`. -/
theorem thetaSymbol_one :
    thetaSymbol 1 1 1 0 = -1 / 2 ∧ thetaSymbol 1 2 2 2 = -1 / 24 := by
  constructor <;>
  norm_num [thetaSymbol, balancedFactorial, balancedInt, Finset.prod_range_succ,
    Finset.sum_range_succ]

/-- The theta symbol does not depend on the order of the three colours: it is invariant under
exchanging the first two and under rotating the three. -/
theorem thetaSymbol_symm (q : ℂˣ) (i j k : ℕ) :
    thetaSymbol q i j k = thetaSymbol q j i k ∧ thetaSymbol q i j k = thetaSymbol q j k i := by
  have e1 : j + i + k = i + j + k := by omega
  have e2 : j + k + i = i + j + k := by omega
  have e3 : j + i - k = i + j - k := by omega
  have e4 : i + k - j = k + i - j := by omega
  have e5 : k + j - i = j + k - i := by omega
  constructor
  · simp only [thetaSymbol, e1, e3, e4, e5]
    ring
  · simp only [thetaSymbol, e2]
    ring

/-- The formula of the source for an admissible triple `(i, j, k)` at the level `r`: the sum
`i + j + k = 2 s` is even, the numbers `a = s - k`, `b = s - i`, `c = s - j` are natural
numbers, and the theta symbol is `(-1) ^ (-s) [a]! [b]! [c]! / [s + 1]!`. -/
theorem thetaSymbol_eq_of_isAdmissibleColorTriple {r i j k : ℕ} (q : ℂˣ)
    (h : IsAdmissibleColorTriple r i j k) :
    ∃ a b c s : ℕ, a + k = s ∧ b + i = s ∧ c + j = s ∧ 2 * s = i + j + k ∧
      thetaSymbol q i j k = (-1 : ℂ) ^ (-(s : ℤ)) *
        (balancedFactorial q a * balancedFactorial q b * balancedFactorial q c) /
          balancedFactorial q (s + 1) := by
  obtain ⟨-, -, -, h1, h2, h3, ⟨m, hm⟩, -⟩ := h
  have hsign : (-1 : ℂ) ^ (-(((i + j + k) / 2 : ℕ) : ℤ)) = (-1 : ℂ) ^ ((i + j + k) / 2) := by
    rw [zpow_neg, ← inv_zpow, inv_neg, inv_one, zpow_natCast]
  refine ⟨(i + j - k) / 2, (j + k - i) / 2, (k + i - j) / 2, (i + j + k) / 2, by omega, by omega,
    by omega, by omega, ?_⟩
  rw [hsign, thetaSymbol]

/-- For a root `q` of the theory at the level `r` the quantum factorials `[n]!` with `n < r` do
not vanish. -/
theorem IsTuraevViroRoot.balancedFactorial_ne_zero {r : ℕ} {q : ℂˣ} (h : IsTuraevViroRoot r q)
    {n : ℕ} (hn : n < r) : balancedFactorial q n ≠ 0 := by
  rw [balancedFactorial, Finset.prod_ne_zero_iff]
  intro m hm
  rw [Finset.mem_range] at hm
  have h1 := IsTuraevViroRoot.balancedInt_ne_zero h (n := m + 1) (by omega) (by omega)
  push_cast at h1
  exact h1

/-- When `q ^ 2` is a primitive `r`-th root of unity, the theta symbol of an admissible triple
at the level `r` is not zero: all the quantum factorials that enter are those of numbers below
`r`. -/
theorem thetaSymbol_ne_zero {r i j k : ℕ} {q : ℂˣ} (hq : IsTuraevViroRoot r q)
    (h : IsAdmissibleColorTriple r i j k) : thetaSymbol q i j k ≠ 0 := by
  obtain ⟨hi, hj, hk, h1, h2, h3, -, hle⟩ := h
  rw [mem_levelColors_iff] at hi hj hk
  unfold thetaSymbol
  refine div_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) (mul_ne_zero (mul_ne_zero ?_ ?_)
    ?_)) ?_
  · exact IsTuraevViroRoot.balancedFactorial_ne_zero hq (by omega)
  · exact IsTuraevViroRoot.balancedFactorial_ne_zero hq (by omega)
  · exact IsTuraevViroRoot.balancedFactorial_ne_zero hq (by omega)
  · exact IsTuraevViroRoot.balancedFactorial_ne_zero hq (by omega)

/-- The theta symbol of `(0, k, k)` is the inverse of the quantum dimension `(-1) ^ k [k + 1]`
of the colour `k`, for every colour `k` of the level `r`. -/
theorem thetaSymbol_zero_mul_colorWeight {r k : ℕ} {q : ℂˣ} (hq : IsTuraevViroRoot r q)
    (hk : k ∈ levelColors r) : thetaSymbol q 0 k k * colorWeight q k = 1 := by
  rw [mem_levelColors_iff] at hk
  have e1 : (0 + k + k) / 2 = k := by omega
  have e2 : (0 + k - k) / 2 = 0 := by omega
  have e3 : (k + k - 0) / 2 = k := by omega
  have e4 : (k + 0 - k) / 2 = 0 := by omega
  have h0 : balancedFactorial q 0 = 1 := by simp [balancedFactorial]
  have hsucc : balancedFactorial q (k + 1) =
      balancedFactorial q k * balancedInt q ((k : ℤ) + 1) := Finset.prod_range_succ _ _
  have hne : balancedFactorial q (k + 1) ≠ 0 :=
    IsTuraevViroRoot.balancedFactorial_ne_zero hq (by omega)
  have hsq : ((-1 : ℂ) ^ k) * ((-1 : ℂ) ^ k) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]
    norm_num
  rw [thetaSymbol, colorWeight, e1, e2, e3, e4, h0, one_mul, mul_one, div_mul_eq_mul_div,
    div_eq_one_iff_eq hne, hsucc]
  linear_combination (balancedFactorial q k * balancedInt q ((k : ℤ) + 1)) * hsq

/-- Beyond the admissible range the value is that of a division by zero: for a root `q` of the
theory at the level `r ≥ 2` and a triple with `(i + j + k) / 2 + 1 ≥ r` the quantum factorial in
the denominator contains the factor `[r] = 0`, and the theta symbol is `0`. -/
theorem thetaSymbol_eq_zero_of_le {r i j k : ℕ} {q : ℂˣ} (hq : IsTuraevViroRoot r q)
    (hr : 2 ≤ r) (h : r ≤ (i + j + k) / 2 + 1) : thetaSymbol q i j k = 0 := by
  have h0 : balancedFactorial q ((i + j + k) / 2 + 1) = 0 := by
    rw [balancedFactorial]
    refine Finset.prod_eq_zero (Finset.mem_range.2 (show r - 1 < (i + j + k) / 2 + 1 by omega)) ?_
    have h1 := IsTuraevViroRoot.balancedInt_self hq hr
    have e : ((r - 1 : ℕ) : ℤ) + 1 = (r : ℤ) := by omega
    rw [e]
    exact h1
  rw [thetaSymbol, h0, div_zero]

/-- The triple `(2, 2, 2)` is not admissible at the level `3`, and its theta symbol at a
primitive sixth root of unity, a root of the theory at the level `3`, is `0`; at the level `5`
the triple is admissible and its theta symbol is not zero. -/
theorem thetaSymbol_two_two_two {q q' : ℂˣ} (hq : IsPrimitiveRoot q 6)
    (hq' : IsTuraevViroRoot 5 q') :
    ¬ IsAdmissibleColorTriple 3 2 2 2 ∧ thetaSymbol q 2 2 2 = 0 ∧
      IsAdmissibleColorTriple 5 2 2 2 ∧ thetaSymbol q' 2 2 2 ≠ 0 := by
  have h3 : IsTuraevViroRoot 3 q := isTuraevViroRoot_of_isPrimitiveRoot_two_mul hq
  have h5 : IsAdmissibleColorTriple 5 2 2 2 := isAdmissibleColorTriple_two_two_two.2
  refine ⟨fun h => ?_, thetaSymbol_eq_zero_of_le h3 (by norm_num) (by norm_num), h5,
    thetaSymbol_ne_zero hq' h5⟩
  have h2 := h.1
  rw [mem_levelColors_iff] at h2
  omega

end ThetaSymbol

end QuantumGroup.Sanity
