import Canon.Published3.Combinatorics.ChristoffelPath
import Canon.Skein.TemperleyLieb.LinkState.LatticePath
import Mathlib.Data.List.Range
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Tests of Christoffel paths
-/

namespace Published3.christoffelPath

variable {a b : ℕ}

private theorem step (n : ℕ) :
    (b * ((christoffelPath a b n).1 + 1) ≤ a * (christoffelPath a b n).2 ∧
      christoffelPath a b (n + 1) =
        ((christoffelPath a b n).1 + 1, (christoffelPath a b n).2)) ∨
    (a * (christoffelPath a b n).2 < b * ((christoffelPath a b n).1 + 1) ∧
      christoffelPath a b (n + 1) =
        ((christoffelPath a b n).1, (christoffelPath a b n).2 + 1)) := by
  by_cases h : b * ((christoffelPath a b n).1 + 1) ≤ a * (christoffelPath a b n).2
  · exact .inl ⟨h, if_pos h⟩
  · exact .inr ⟨not_le.1 h, if_neg h⟩

/-- The path does not go below the line. -/
theorem above (a b n : ℕ) :
    b * (christoffelPath a b n).1 ≤ a * (christoffelPath a b n).2 := by
  induction n with
  | zero => simp [christoffelPath]
  | succ n ih =>
    rcases step (a := a) (b := b) n with ⟨h, e⟩ | ⟨h, e⟩ <;> rw [e]
    · exact h
    · exact ih.trans (Nat.mul_le_mul_left _ (Nat.le_succ _))

/-- No lattice point on or above the line is below the path: such a point under a point of the path
is on the path itself. -/
theorem exists_eq (n y : ℕ) (h : b * (christoffelPath a b n).1 ≤ a * y)
    (hy : y ≤ (christoffelPath a b n).2) :
    ∃ m, christoffelPath a b m = ((christoffelPath a b n).1, y) := by
  induction n with
  | zero => exact ⟨0, Prod.ext rfl (Nat.le_zero.1 hy).symm⟩
  | succ n ih =>
    rcases step (a := a) (b := b) n with ⟨-, e⟩ | ⟨-, e⟩
    · rw [e] at h hy ⊢
      rcases hy.eq_or_lt with rfl | hy
      · exact ⟨n + 1, e⟩
      · obtain ⟨m, hm⟩ := ih ((Nat.mul_le_mul_left _ (Nat.le_succ _)).trans h) hy.le
        rcases step (a := a) (b := b) m with ⟨-, e'⟩ | ⟨h', -⟩
        · exact ⟨m + 1, by rw [e', hm]⟩
        · rw [hm] at h'
          exact absurd h h'.not_ge
    · rw [e] at h hy ⊢
      rcases hy.eq_or_lt with rfl | hy
      · exact ⟨n + 1, e⟩
      · exact ih h (Nat.lt_succ_iff.1 hy)

/-- After `a + b` steps the path is at `(a, b)`. -/
theorem apply_add (h : 0 < a + b) : christoffelPath a b (a + b) = (a, b) := by
  have key : ∀ n, (christoffelPath a b n).1 + (christoffelPath a b n).2 = n ∧
      a * (christoffelPath a b n).2 < b * (christoffelPath a b n).1 + (a + b) := by
    intro n
    induction n with
    | zero => simpa [christoffelPath] using h
    | succ n ih =>
      rcases step (a := a) (b := b) n with ⟨-, e⟩ | ⟨h', e⟩ <;> rw [e]
      · exact ⟨by simp only; omega, ih.2.trans_le
          (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.le_succ _)) _)⟩
      · exact ⟨by simp only; omega, by simp only [mul_add, mul_one] at h' ⊢; omega⟩
  obtain ⟨h1, h2⟩ := key (a + b)
  have h3 := above a b (a + b)
  generalize christoffelPath a b (a + b) = p at h1 h2 h3
  obtain ⟨x, y⟩ := p
  simp only at h1 h2 h3
  have hy : y = b := by
    rcases lt_trichotomy y b with hy | hy | hy
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hy
      obtain rfl : x = a + k + 1 := by omega
      nlinarith
    · exact hy
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hy
      obtain rfl : a = x + k + 1 := by omega
      nlinarith
  subst hy
  exact Prod.ext (by simp only; omega) rfl

/-- The first `a + b` steps are an increasing walk from the origin to `(a, b)`. -/
theorem exists_walk (h : 0 < a + b) : ∃ γ : MonotoneLatticePath (0, 0) ((a : ℤ), (b : ℤ)),
    γ.points = (List.range (a + b + 1)).map fun n =>
      (((christoffelPath a b n).1 : ℤ), ((christoffelPath a b n).2 : ℤ)) := by
  refine ⟨⟨_, ?_, ?_, ?_⟩, rfl⟩
  · simp [List.range_succ_eq_map, christoffelPath]
  · simp [List.range_succ, apply_add h]
  · rw [List.isChain_map, List.isChain_range_succ]
    intro m _
    rcases step (a := a) (b := b) m with ⟨-, e⟩ | ⟨-, e⟩
    · exact .inl (by simp [Nat.succ_eq_add_one, e])
    · exact .inr (by simp [Nat.succ_eq_add_one, e])

/-- The Christoffel path of slope `4 / 7`. -/
theorem slope_four_seven : (List.range 12).map (christoffelPath 7 4) =
    [(0, 0), (0, 1), (1, 1), (1, 2), (2, 2), (3, 2), (3, 3), (4, 3), (5, 3), (5, 4), (6, 4),
      (7, 4)] := by
  decide

end Published3.christoffelPath
