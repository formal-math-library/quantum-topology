import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# The number of simple diagrams of a triangle with increasing states

A simple diagram of an ideal triangle is fixed by the numbers of its arcs at the three corners,
and an increasing state on a side by its number of signs `+`. With the numbers of ends on two
sides fixed at `i` and `j` there are `(i + 1) ^ 2 * (j + 1) ^ 2` of these, by the formula of
Clebsch and Gordan.
-/

noncomputable section

namespace Canon.QuantumTrace

open Finset

/-- The numbers of ends on the three sides of a triangle and of those among them with sign `+`:
the first come from numbers of arcs at the corners, the second are at most the first. -/
def SideCounts : Type :=
  {x : (Fin 3 → ℕ) × (Fin 3 → ℕ) //
    x.2 ≤ x.1 ∧ ∃ a b c : ℕ, x.1 = ![a + b, a + c, c + b]}

/-- The numbers of ends on the sides `1` and `2`. -/
def SideCounts.bidegree (x : SideCounts) : ℕ × ℕ := (x.1.1 1, x.1.1 2)

/-- The dimensions of the summands of a product of two spin representations add up to the product
of their dimensions. -/
theorem sum_clebschGordan (i j : ℕ) :
    ∑ t ∈ range (min i j + 1), (i + j - 2 * t + 1) = (i + 1) * (j + 1) := by
  suffices h : ∀ m, ∀ i j : ℕ, m ≤ i → m ≤ j →
      ∑ t ∈ range (m + 1), (i + j - 2 * t + 1) = (m + 1) * (i + j - m + 1) by
    rw [h _ i j (min_le_left _ _) (min_le_right _ _)]
    rcases le_total i j with hij | hij
    · rw [min_eq_left hij, Nat.add_sub_cancel_left]
    · rw [min_eq_right hij, Nat.add_sub_cancel, mul_comm]
  intro m i j hi hj
  induction m with
  | zero => simp
  | succ m ih =>
    obtain ⟨k, hk⟩ : ∃ k, i + j = 2 * (m + 1) + k := Nat.exists_eq_add_of_le (by omega)
    rw [sum_range_succ, ih (by omega) (by omega), hk,
      show 2 * (m + 1) + k - m = m + 2 + k by omega, Nat.add_sub_cancel_left,
      show 2 * (m + 1) + k - (m + 1) = m + 1 + k by omega]
    ring

/-- There are `(i + 1) ^ 2 * (j + 1) ^ 2` counts with `i` and `j` ends on the sides `1` and `2`. -/
theorem natCard_sideCounts (P : ℕ × ℕ) :
    Nat.card {x : SideCounts // x.bidegree = P} = (P.1 + 1) ^ 2 * (P.2 + 1) ^ 2 := by
  obtain ⟨i, j⟩ := P
  -- what the conditions say about the six numbers
  have key : ∀ x : {x : SideCounts // x.bidegree = (i, j)}, x.1.1.1 1 = i ∧ x.1.1.1 2 = j ∧
      (∀ k, x.1.1.2 k ≤ x.1.1.1 k) ∧
      ∃ t, t ≤ i ∧ t ≤ j ∧ x.1.1.1 0 = i + j - 2 * t := by
    rintro ⟨⟨⟨n, k⟩, hk, a, b, c, hn⟩, hx⟩
    simp only [SideCounts.bidegree, Prod.mk.injEq] at hx hn
    refine ⟨hx.1, hx.2, hk, c, ?_⟩
    simp [hn] at hx ⊢
    omega
  have e : {x : SideCounts // x.bidegree = (i, j)} ≃
      Σ t : Fin (min i j + 1), Fin (i + j - 2 * t + 1) × Fin (i + 1) × Fin (j + 1) :=
    { toFun := fun x => ⟨⟨(i + j - x.1.1.1 0) / 2, by
          obtain ⟨-, -, -, t, h₁, h₂, h₀⟩ := key x
          omega⟩,
        ⟨x.1.1.2 0, by
          obtain ⟨-, -, hk, t, h₁, h₂, h₀⟩ := key x
          have := hk 0
          simp only
          omega⟩,
        ⟨x.1.1.2 1, by
          obtain ⟨hi, -, hk, -⟩ := key x
          have := hk 1
          omega⟩,
        ⟨x.1.1.2 2, by
          obtain ⟨-, hj, hk, -⟩ := key x
          have := hk 2
          omega⟩⟩
      invFun := fun y => ⟨⟨(![i + j - 2 * y.1, i, j], ![y.2.1, y.2.2.1, y.2.2.2]),
        (by
          have h₀ := y.2.1.isLt
          have h₁ := y.2.2.1.isLt
          have h₂ := y.2.2.2.isLt
          intro k
          fin_cases k <;> simp <;> omega), i - y.1, j - y.1, y.1, (by
          have ht := y.1.isLt
          funext k
          fin_cases k <;> simp <;> omega)⟩, by simp [SideCounts.bidegree]⟩
      left_inv := fun x => by
        obtain ⟨hi, hj, -, t, h₁, h₂, h₀⟩ := key x
        refine Subtype.ext (Subtype.ext (Prod.ext (funext fun l => ?_) (funext fun l => ?_))) <;>
          fin_cases l <;> simp [hi, hj]
        all_goals omega
      right_inv := fun y => by
        obtain ⟨⟨t, ht⟩, a, b, c⟩ := y
        have ht' : (i + j - (i + j - 2 * t)) / 2 = t := by omega
        refine Sigma.ext (Fin.ext (by simpa using ht')) ?_
        have hh : ∀ {m₁ m₂ : ℕ} (_ : m₁ = m₂) (u : Fin m₁ × Fin (i + 1) × Fin (j + 1))
            (v : Fin m₂ × Fin (i + 1) × Fin (j + 1)), (u.1 : ℕ) = v.1 → u.2 = v.2 → HEq u v := by
          rintro m₁ m₂ rfl u v h h'
          exact heq_of_eq (Prod.ext (Fin.ext h) h')
        exact hh (by simp [ht']) _ _ (by simp) (by simp) }
  rw [Nat.card_congr e, Nat.card_sigma]
  simp only [Nat.card_prod, Nat.card_fin, ← Finset.sum_mul]
  rw [Fin.sum_univ_eq_sum_range (fun t => i + j - 2 * t + 1), sum_clebschGordan]
  ring

end Canon.QuantumTrace
