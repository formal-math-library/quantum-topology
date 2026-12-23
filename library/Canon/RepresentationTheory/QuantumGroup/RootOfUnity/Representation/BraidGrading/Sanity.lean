import Canon.RepresentationTheory.QuantumGroup.RootOfUnity.Representation.BraidGrading
import Canon.Models.DrinfeldJimboSl2
import Canon.Models.LusztigSl2
import Canon.Models.FrobeniusCaseTwoSl2

noncomputable section

namespace BraidGradingSanity

open QuantumGroup QuantumGroup.DrinfeldJimbo
open scoped Matrix

section Sl3

/-- The Gram matrix of `SL₃`, `((2, -1), (-1, 2))`. -/
abbrev gramSl3 : Matrix (Fin 2) (Fin 2) ℤ := !![2, -1; -1, 2]

/-- The Gram matrix of `SL₃` is symmetric. -/
theorem gramSl3_isSymm : gramSl3.IsSymm :=
  Matrix.IsSymm.ext fun i j => by fin_cases i <;> fin_cases j <;> rfl

/-- At `SL₃`, `(α_i, α_i) = 2` divides `2 (α_j, α_i)` for all `i`, `j`. -/
theorem gramSl3_dvd (i j : Fin 2) : gramSl3 i i ∣ 2 * gramSl3 j i := by
  fin_cases i <;> fin_cases j <;> decide

/-- At `SL₃`, `s_0 α_1 = α_0 + α_1`: the simple reflection adds `α_0` to `α_1`, as
`⟨α_1, α_0^∨⟩ = -1` (a reading with the opposite sign would give `α_1 - α_0`). -/
theorem sl3_simpleReflection_single :
    simpleReflection gramSl3 gramSl3 1 0 (Pi.single 1 1) = Pi.single 0 1 + Pi.single 1 1 := by
  rw [simpleReflection_gram_single gramSl3_isSymm]
  have h : 2 * gramSl3 0 1 / gramSl3 0 0 = -1 := by decide
  rw [h, neg_one_smul, sub_neg_eq_add, add_comm]

/-- At `SL₃`, `s_0 (α_0 + α_1) = α_1`: `s_0` is an involution, applied to the reflected root. -/
theorem sl3_simpleReflection_involutive :
    simpleReflection gramSl3 gramSl3 1 0 (Pi.single 0 1 + Pi.single 1 1) = Pi.single 1 1 := by
  rw [← sl3_simpleReflection_single]
  exact simpleReflection_gram_involutive (by decide) (fun j => gramSl3_dvd 0 j) _

/-- At `SL₃`, `s_0` is additive: `s_0 α_0 + s_0 α_1 = s_0 (α_0 + α_1) = α_1`. -/
theorem sl3_simpleReflection_add :
    simpleReflection gramSl3 gramSl3 1 0 (Pi.single 0 1) +
        simpleReflection gramSl3 gramSl3 1 0 (Pi.single 1 1) = Pi.single 1 1 := by
  rw [← simpleReflection_gram_add (fun j => gramSl3_dvd 0 j), sl3_simpleReflection_involutive]

/-- At `SL₃`, the exponent of Lusztig's formula for `T_0(E_1)` is `r = 1`, so `T_0(E_1)` is a
combination of `E_0 E_1` and `E_1 E_0`, of degree `α_0 + α_1 = s_0 α_1`. -/
theorem sl3_braidExponent : braidExponent gramSl3 0 1 = 1 := by
  have h := braidExponent_eq (A := gramSl3) (i := 0) (j := 1) (by decide) (by decide)
    (by decide)
  have h2 : -(2 * gramSl3 0 1 / gramSl3 0 0) = 1 := by decide
  omega

/-- Non-example: without the divisibility `(α_i, α_i) ∣ 2 (α_j, α_i)` the reflection is not
additive: for the Gram matrix `((3, 1), (1, 3))`, `s_0 (2 α_1) ≠ s_0 α_1 + s_0 α_1` (integer
division: `2/3 = 0` but `4/3 = 1`). -/
theorem simpleReflection_not_add :
    simpleReflection !![3, 1; 1, 3] !![3, 1; 1, 3] 1 (0 : Fin 2) (Pi.single 1 1 + Pi.single 1 1) ≠
      simpleReflection !![3, 1; 1, 3] !![3, 1; 1, 3] 1 0 (Pi.single 1 1) +
        simpleReflection !![3, 1; 1, 3] !![3, 1; 1, 3] 1 0 (Pi.single 1 1) := by
  intro h
  have h0 := congrFun h 0
  simp [simpleReflection, Matrix.vecMul, dotProduct, Fin.sum_univ_two] at h0

/-- Non-example: with `(α_i, α_i) = 0` the reflection fixes `α_i` (the standing `simpleReflection`
is the identity there), so `s_i α_i = -α_i` needs `(α_i, α_i) ≠ 0`. -/
theorem simpleReflection_zero_gram :
    simpleReflection (0 : Matrix Unit Unit ℤ) 0 1 () (Pi.single () 1) = Pi.single () 1 := by
  simp [simpleReflection]

end Sl3

section Sl2

open RootDatumSl2 DrinfeldJimboSl2 LusztigSl2

/-- The simple root `α = e_()` of `SL₂` in simple-root coordinates. -/
abbrev alphaSl2 : Unit → ℤ := Pi.single () 1

/-- At `SL₂`, `(α, α) = 2 > 0`. -/
theorem gramSl2_pos (i : Unit) : 0 < gramSl2 i i := by
  show (0 : ℤ) < 2
  decide

/-- At `SL₂`, `(α, α) = 2` divides `2 (α, α) = 4`. -/
theorem gramSl2_dvd (i j : Unit) : gramSl2 i i ∣ 2 * gramSl2 j i := by
  show (2 : ℤ) ∣ 2 * 2
  decide

/-- The Gram matrix of `SL₂` is symmetric. -/
theorem gramSl2_isSymm : gramSl2.IsSymm := Matrix.IsSymm.ext fun _ _ => rfl

/-- At `SL₂` there is no `j ≠ i`: the condition `(α_i, α_j) ≤ 0` is empty in rank one. -/
theorem gramSl2_neg (i j : Unit) (h : j ≠ i) : gramSl2 i j ≤ 0 :=
  (h (Subsingleton.elim _ _)).elim

end Sl2

end BraidGradingSanity
