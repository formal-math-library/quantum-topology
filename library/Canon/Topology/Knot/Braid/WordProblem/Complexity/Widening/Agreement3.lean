import Canon.Topology.Knot.Braid.WordProblem.Complexity

namespace Computability.BraidWordProblemAgreement

open Computability

/-- For a family of real bounds `τ` at least a positive constant `c` on the indices where `P`
holds, an affine bound `r ≤ C τ + C` with a natural `C` on those indices holds exactly when a
multiplicative bound `r ≤ k τ` with a positive real `k` does.
Catalogue: qt-def-ram-algorithm-for-the-braid-word-problem-within-a-time-bound. -/
theorem exists_nat_affine_le_iff_exists_pos_mul_le {β : ℕ → Type*} (P : (n : ℕ) → β n → Prop)
    (r τ : (n : ℕ) → β n → ℝ) {c : ℝ} (hc : 0 < c) (hτ : ∀ n x, P n x → c ≤ τ n x) :
    (∃ C : ℕ, ∀ n x, P n x → r n x ≤ C * τ n x + C) ↔
      ∃ k : ℝ, 0 < k ∧ ∀ n x, P n x → r n x ≤ k * τ n x := by
  constructor
  · rintro ⟨C, hC⟩
    refine ⟨C + C / c + 1, by positivity, fun n x hx => ?_⟩
    have h1 := hτ n x hx
    have h2 : (C : ℝ) ≤ C / c * τ n x := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hc]
      exact mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg C)
    have h3 : r n x ≤ C * τ n x + C / c * τ n x + τ n x := by linarith [hC n x hx]
    calc r n x ≤ C * τ n x + C / c * τ n x + τ n x := h3
      _ = (C + C / c + 1) * τ n x := by ring
  · rintro ⟨k, -, hk⟩
    refine ⟨⌈k⌉₊, fun n x hx => ?_⟩
    have h1 : 0 ≤ τ n x := hc.le.trans (hτ n x hx)
    have h2 : k * τ n x ≤ ⌈k⌉₊ * τ n x := mul_le_mul_of_nonneg_right (Nat.le_ceil k) h1
    have h3 : (0 : ℝ) ≤ ⌈k⌉₊ := Nat.cast_nonneg _
    linarith [hk n x hx]

/-- A nonempty Artin word on `n` strands forces `n ≥ 2`: its letters lie in `Fin (n - 1)`.
Catalogue: qt-def-ram-algorithm-for-the-braid-word-problem-within-a-time-bound. -/
theorem two_le_of_ne_nil {n : ℕ} {w : List (Fin (n - 1) × Bool)} (hw : w ≠ []) : 2 ≤ n := by
  obtain ⟨a, _, rfl⟩ := List.exists_cons_of_ne_nil hw
  have := a.1.pos
  omega

end Computability.BraidWordProblemAgreement
