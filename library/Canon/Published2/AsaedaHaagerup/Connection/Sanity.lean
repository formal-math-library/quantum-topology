import Canon.Lemmas.Links2.AsaedaHaagerup.Connection
import Canon.Published2.AsaedaHaagerup.Connection

/-!
# Tests of the connection of the Asaeda–Haagerup subfactor

The connection is biunitary, and its values on mirrored cells are those of the second table of the
source.
-/

namespace Published2.AsaedaHaagerup.ConnectionSanity

open Paragroup

/-- The connection is biunitary. -/
theorem isBiunitary_connection : connection.IsBiunitary :=
  AsaedaHaagerup.isBiunitary_connection

/-- The value on a mirrored cell. -/
private theorem connection_mirrored {a b : Fin 15} {c d : Fin 12}
    (ha : fourGraphs.upper.side a = true) (k : Fin (fourGraphs.upper.adj a b))
    (m : fourGraphs.Edge a c) (n : fourGraphs.Edge b d)
    (l : Fin (fourGraphs.lower.adj c d)) {x : ℝ} (hx : cellValue b a d c = x) :
    connection k m n l =
      (√(weight (.inl b) * weight (.inr c) / (weight (.inl a) * weight (.inr d))) * x : ℝ) := by
  refine (if_neg (by simp [ha])).trans ?_
  rw [Complex.conj_ofReal, ← Complex.ofReal_mul, hx]
  rfl

/-- The value on the mirrored cell at the base vertices is the inverse of the square root of the
index. -/
theorem connection_one_zero (k : Fin (fourGraphs.upper.adj 1 0)) (m : fourGraphs.Edge 1 0)
    (n : fourGraphs.Edge 0 1) (l : Fin (fourGraphs.lower.adj 0 1)) :
    connection k m n l = (1 / beta : ℝ) := by
  rw [connection_mirrored (by simp [side_eq]) k m n l cells.1.1]
  have h : weight (.inl 0) * weight (.inr 0) / (weight (.inl 1) * weight (.inr 1)) =
      (1 / beta) ^ 2 := by
    simp [weight]
    ring
  rw [h, Real.sqrt_sq (by positivity [beta_facts.2.2]), mul_one]

/-- The value on the mirrored cell with the corners `e, f, 4, e`. -/
theorem connection_five_eleven (k : Fin (fourGraphs.upper.adj 5 11)) (m : fourGraphs.Edge 5 10)
    (n : fourGraphs.Edge 11 5) (l : Fin (fourGraphs.lower.adj 10 5)) :
    connection k m n l = (-√2 / √(beta ^ 2 + 1) : ℝ) := by
  obtain ⟨h0, -, -, -, -, h6, -⟩ := ne_facts
  rw [connection_mirrored (by simp [side_eq]) k m n l cells.2.2.1.1]
  have h : weight (.inl 11) * weight (.inr 10) / (weight (.inl 5) * weight (.inr 5)) =
      2 / (beta ^ 2 + 1) := by
    simp only [weight, Sum.elim_inl, Sum.elim_inr]
    change 2 * beta ^ 2 * (beta ^ 2 + 1) / ((beta ^ 3 + beta) * (beta ^ 3 + beta)) = _
    have : beta ^ 3 + beta = beta * (beta ^ 2 + 1) := by ring
    rw [this]
    field_simp
  rw [h, Real.sqrt_div zero_le_two, neg_div, mul_neg, mul_one]

end Published2.AsaedaHaagerup.ConnectionSanity
