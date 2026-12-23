import Canon.Published.SixJ.EdgeSums
import Canon.Published.SixJ.RacahSum
import Canon.RepresentationTheory.QuantumGroup.SixJ.Unitary

/-!
# Racah's sum: values and the `6j`-symbol

Racah's sum times the four triangle coefficients is the classical `6j`-symbol.
-/

namespace Published.SixJ.Sanity

open Finset Nat

/-- The sum for six labels `0`. -/
theorem racahSum_zero : racahSum (fun _ => 0) (fun _ => 0) = 1 := by
  decide +kernel

/-- The sum for six labels `1` has the two terms `-24` and `120`. -/
theorem racahSum_one : racahSum (faceSum fun _ => 1) (quadSum fun _ => 1) = 96 := by
  decide +kernel

/-- The sum for the six labels `1 / 2, 1 / 2, 1, 1 / 2, 1 / 2, 1`, whose face sums are `2`. -/
theorem racahSum_half : racahSum (fun _ => 2) ![2, 3, 3] = 6 := by
  decide +kernel

/-- The sum is empty if a triangle inequality is violated. -/
theorem racahSum_eq_zero {T : Fin 4 → ℕ} {Q : Fin 3 → ℕ} {a : Fin 4} {b : Fin 3} (h : Q b < T a) :
    racahSum T Q = 0 := by
  refine sum_eq_zero fun z hz => ?_
  rw [mem_Icc] at hz
  exact absurd h
    ((le_sup (mem_univ a)).trans (hz.1.trans (hz.2.trans (inf'_le _ (mem_univ b))))).not_gt

/-- The triangle coefficient `Δ(a, b, c)` of Racah's formula. -/
noncomputable def triangle (a b c : ℚ) : ℝ :=
  √(⌊a + b - c⌋₊ ! * ⌊a - b + c⌋₊ ! * ⌊-a + b + c⌋₊ ! / (⌊a + b + c⌋₊ + 1)!)

/-- **Racah's formula** for the classical `6j`-symbol. -/
theorem wignerSixJ_eq_racahSum (j : Fin 6 → ℚ) :
    QuantumGroup.wignerSixJ j =
      triangle (j 0) (j 1) (j 2) * triangle (j 0) (j 4) (j 5) * triangle (j 3) (j 1) (j 5) *
        triangle (j 3) (j 4) (j 2) *
        (racahSum (fun a => ⌊faceSum j a⌋₊) fun b => ⌊quadSum j b⌋₊ : ℚ) := by
  have hT (T : Fin 4 → ℕ) : univ.sup T = max (max (T 0) (T 1)) (max (T 2) (T 3)) := by
    simp [Fin.univ_succ, max_assoc]
  have hQ (Q : Fin 3 → ℕ) : univ.inf' univ_nonempty Q = min (Q 0) (min (Q 1) (Q 2)) :=
    le_antisymm (le_min (inf'_le _ (mem_univ 0))
      (le_min (inf'_le _ (mem_univ 1)) (inf'_le _ (mem_univ 2))))
      (le_inf' _ _ fun b _ => by fin_cases b <;> simp)
  have h1 : j 0 + j 3 + j 1 + j 4 = j 0 + j 1 + j 3 + j 4 := by ring
  have h2 : j 0 + j 3 + j 2 + j 5 = j 0 + j 2 + j 3 + j 5 := by ring
  have h3 : j 1 + j 4 + j 2 + j 5 = j 1 + j 2 + j 4 + j 5 := by ring
  rw [QuantumGroup.wignerSixJ, QuantumGroup.racahFormula, racahSum, hT, hQ]
  simp [triangle, faceSum, quadSum, h1, h2, h3, Fin.prod_univ_four, Fin.prod_univ_three]

end Published.SixJ.Sanity
