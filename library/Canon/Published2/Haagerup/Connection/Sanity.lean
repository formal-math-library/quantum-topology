/-
Tests for the connection of the Haagerup subfactor.
-/
import Canon.Lemmas.Links2.Haagerup.Connection
import Canon.Published2.Haagerup.Connection

/-!
# Tests for the connection of the Haagerup subfactor

The connection is biunitary. Its values on the mirrored cells are those of the second table of the
source, and its two phases satisfy the relation that the source notes. It is not its own complex
conjugate.
-/

namespace Published2.Haagerup.ConnectionSanity

open Paragroup
open scoped ComplexConjugate

/-- Property. The connection is biunitary. -/
theorem isBiunitary_connection : connection.IsBiunitary :=
  Haagerup.isBiunitary_connection

/-- Value. On the mirrored cell at the base vertices the value is the inverse of the square root of
the index. -/
theorem connection_one_zero (k : Fin (pair.perronFourGraphs.upper.adj 1 0))
    (m : pair.perronFourGraphs.Edge 1 0) (n : pair.perronFourGraphs.Edge 0 1)
    (l : Fin (pair.perronFourGraphs.lower.adj 0 1)) : connection k m n l = (1 / √index : ℝ) := by
  have h : (√(pair.perronFourGraphs.upperWeight 0 * pair.perronFourGraphs.lowerWeight 0 /
      (pair.perronFourGraphs.upperWeight 1 * pair.perronFourGraphs.lowerWeight 1)) : ℝ) =
      1 / √index := by
    rw [upperWeight_eq, lowerWeight_eq]
    simp [Real.mul_self_sqrt (zero_le_four.trans index_facts.2.1.le)]
  refine (if_neg (by simp [side_eq])).trans ?_
  rw [h]
  change _ * conj (1 : ℂ) = _
  rw [map_one, mul_one]

/-- Value. A mirrored cell at the centre of the principal graph. -/
theorem connection_three_four (k : Fin (pair.perronFourGraphs.upper.adj 3 4))
    (m : pair.perronFourGraphs.Edge 3 2) (n : pair.perronFourGraphs.Edge 4 3)
    (l : Fin (pair.perronFourGraphs.lower.adj 2 3)) : connection k m n l =
      ((index - 1) / (√index * (index - 2)) : ℝ) *
        ((-√(index - 4) + √(8 - index) * Complex.I) / 2) := by
  have h : (√(pair.perronFourGraphs.upperWeight 4 * pair.perronFourGraphs.lowerWeight 2 /
      (pair.perronFourGraphs.upperWeight 3 * pair.perronFourGraphs.lowerWeight 3)) : ℝ) =
      (index - 1) / (√index * (index - 2)) := by
    have h4 := index_facts.2.1
    rw [upperWeight_eq, lowerWeight_eq]
    change √((index - 1) * (index - 1) / (√index * (index - 2) * (√index * (index - 2)))) = _
    rw [Real.sqrt_div (mul_self_nonneg _), Real.sqrt_mul_self (by linarith),
      Real.sqrt_mul_self (mul_nonneg (Real.sqrt_nonneg _) (by linarith))]
  refine (if_neg (by simp [side_eq])).trans ?_
  rw [h]
  exact congrArg _ (Complex.conj_conj _)

/-- Value. The first phase has absolute value one. -/
theorem norm_cellValue_two : ‖cellValue 7 3 3 2‖ = 1 :=
  (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 <| by
    exact_mod_cast (Complex.mul_conj' _).symm.trans cell_sums.1

/-- Value. The second phase has absolute value one. -/
theorem norm_cellValue_five : ‖cellValue 7 3 3 5‖ = 1 :=
  (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 <| by
    exact_mod_cast (Complex.mul_conj' _).symm.trans cell_sums.2.1

/-- Property. The third power of the conjugate of one phase is the other phase. -/
theorem conj_cellValue_pow_three : conj (cellValue 7 3 3 5) ^ 3 = cellValue 7 3 3 2 := by
  obtain ⟨-, -, -, -, -, -, ⟨x1, x2⟩, -, -⟩ := cells
  obtain ⟨he, hf, ht, hg, het, hfg⟩ := sqrt_facts
  have hx : (index : ℂ) ^ 2 = 5 * index - 3 := by
    exact_mod_cast congrArg (fun x : ℝ => (x : ℂ)) index_facts.1
  have h1 : (√(index - 4) : ℂ) = √(index - 1) * (index - 4) := by
    linear_combination √(index - 1) * he - √(index - 4) * het
  have h2 : (√(8 - index) : ℂ) = √(5 - index) * (index - 2) := by
    linear_combination (√(8 - index) * hx - index * √(8 - index) * hg +
      index * √(5 - index) * hfg + 2 * √(5 - index) * hx) / 3
  have hI := Complex.I_sq
  rw [x1, x2]
  simp only [map_div₀, map_sub, map_neg, map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
  linear_combination
    (-3 * √(index - 1) * √(5 - index) ^ 2 + √(5 - index) ^ 3 * Complex.I) / 8 * hI +
    (-√(index - 1) + 3 * √(5 - index) * Complex.I) / 8 * ht +
    (3 * √(index - 1) - √(5 - index) * Complex.I) / 8 * hg + h1 / 2 - Complex.I / 2 * h2

/-- Property. The connection is not its own complex conjugate. -/
theorem conj_connection_ne : (fun _ _ _ _ k m n l => conj (connection k m n l) :
    pair.perronFourGraphs.Connection) ≠ connection := by
  intro h
  obtain ⟨m⟩ : Nonempty (pair.perronFourGraphs.Edge 7 3) :=
    Fintype.card_pos_iff.1 (by rw [card_edge]; decide)
  obtain ⟨n⟩ : Nonempty (pair.perronFourGraphs.Edge 3 2) :=
    Fintype.card_pos_iff.1 (by rw [card_edge]; decide)
  have h1 := congrFun (congrFun (congrFun (congrFun (congrFun (congrFun (congrFun (congrFun h 7) 3)
    3) 2) ⟨0, by decide⟩) m) n) ⟨0, by decide⟩
  have h2 (k l) : connection k m n l = cellValue 7 3 3 2 := if_pos (by simp [side_eq])
  rw [h2, cells.2.2.2.2.2.2.1.1] at h1
  simp only [map_div₀, map_add, map_neg, map_mul, Complex.conj_ofReal, Complex.conj_I,
    map_ofNat] at h1
  have h3 : (√(8 - index) : ℂ) * Complex.I = 0 := by linear_combination -h1
  exact mul_ne_zero (Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2
    (by linarith [index_facts.2.2])).ne') Complex.I_ne_zero h3

end Published2.Haagerup.ConnectionSanity
