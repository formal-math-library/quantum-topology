import Canon.Skein.Teichmuller.FockGoncharov.CyclicSet

noncomputable section

open OnePoint
open scoped MatrixGroups

namespace CyclicSetWidening

/-- In `P¹(ℤ)`, ordered by `OnePoint.circularOrder`, going in the positive direction from `0`
one meets `1` before `∞`. -/
theorem sbtw_int_zero_one_infty : sbtw ((0 : ℤ) : OnePoint ℤ) ((1 : ℤ) : OnePoint ℤ) ∞ := by
  show (_ : WithTop ℤ) < _ ∧ (_ : WithTop ℤ) < _ ∨
    (_ : WithTop ℤ) < _ ∧ (_ : WithTop ℤ) < _ ∨ (_ : WithTop ℤ) < _ ∧ (_ : WithTop ℤ) < _
  simp only [OnePoint.elim_some, OnePoint.elim_infty, WithTop.coe_lt_coe, WithTop.coe_lt_top,
    not_top_lt]
  norm_num

/-- In `P¹(ℤ)` the arc from `0` to `1` is a gap: no point lies strictly between `0` and `1`. -/
theorem not_sbtw_int_zero_one (x : OnePoint ℤ) :
    ¬sbtw ((0 : ℤ) : OnePoint ℤ) x ((1 : ℤ) : OnePoint ℤ) := by
  induction x using OnePoint.rec
  · show ¬((_ : WithTop ℤ) < _ ∧ (_ : WithTop ℤ) < _ ∨
      (_ : WithTop ℤ) < _ ∧ (_ : WithTop ℤ) < _ ∨ (_ : WithTop ℤ) < _ ∧ (_ : WithTop ℤ) < _)
    simp only [OnePoint.elim_some, OnePoint.elim_infty, WithTop.coe_lt_coe, WithTop.coe_lt_top,
      not_top_lt]
    norm_num
  · show ¬((_ : WithTop ℤ) < _ ∧ (_ : WithTop ℤ) < _ ∨
      (_ : WithTop ℤ) < _ ∧ (_ : WithTop ℤ) < _ ∨ (_ : WithTop ℤ) < _ ∧ (_ : WithTop ℤ) < _)
    simp only [OnePoint.elim_some, WithTop.coe_lt_coe]
    omega

/-- The source's assumption dropped at `K = ℤ`: `ℚ` and `ℝ` are densely ordered, `ℤ` is not. -/
theorem not_denselyOrdered_int : ¬DenselyOrdered ℤ := by
  intro h
  obtain ⟨x, h0, h1⟩ := exists_between (zero_lt_one' ℤ)
  omega

/-- Printed case back: the cyclic order of `P¹(ℚ)` is the one induced from `P¹(ℝ)`. -/
theorem btw_ratCast_iff (x y z : OnePoint ℚ) :
    btw (x.map ((↑) : ℚ → ℝ)) (y.map ((↑) : ℚ → ℝ)) (z.map ((↑) : ℚ → ℝ)) ↔ btw x y z := by
  show (_ : WithTop ℝ) ≤ _ ∧ (_ : WithTop ℝ) ≤ _ ∨ (_ : WithTop ℝ) ≤ _ ∧ (_ : WithTop ℝ) ≤ _ ∨
      (_ : WithTop ℝ) ≤ _ ∧ (_ : WithTop ℝ) ≤ _ ↔
      (_ : WithTop ℚ) ≤ _ ∧ (_ : WithTop ℚ) ≤ _ ∨ (_ : WithTop ℚ) ≤ _ ∧ (_ : WithTop ℚ) ≤ _ ∨
      (_ : WithTop ℚ) ≤ _ ∧ (_ : WithTop ℚ) ≤ _
  induction x using OnePoint.rec <;> induction y using OnePoint.rec <;>
    induction z using OnePoint.rec <;> simp

/-- Printed case back, against the gap in `P¹(ℤ)`: in `P¹(ℚ)` the point `1/2` lies strictly
between `0` and `1`. -/
theorem sbtw_rat_zero_half_one :
    sbtw ((0 : ℚ) : OnePoint ℚ) ((1 / 2 : ℚ) : OnePoint ℚ) ((1 : ℚ) : OnePoint ℚ) := by
  show (_ : WithTop ℚ) < _ ∧ (_ : WithTop ℚ) < _ ∨
    (_ : WithTop ℚ) < _ ∧ (_ : WithTop ℚ) < _ ∨ (_ : WithTop ℚ) < _ ∧ (_ : WithTop ℚ) < _
  simp only [OnePoint.elim_some, WithTop.coe_lt_coe]
  norm_num

/-- For every arithmetic `𝒢`, `OnePoint.equivCusps 𝒢` preserves and reflects `sbtw`. -/
theorem sbtw_equivCusps_iff (𝒢 : Subgroup (GL (Fin 2) ℝ)) [𝒢.IsArithmetic]
    (x y z : OnePoint ℚ) :
    sbtw (OnePoint.equivCusps 𝒢 x) (OnePoint.equivCusps 𝒢 y) (OnePoint.equivCusps 𝒢 z) ↔
      sbtw x y z := by
  have h (a b c : OnePoint ℚ) :
      btw (OnePoint.equivCusps 𝒢 a) (OnePoint.equivCusps 𝒢 b) (OnePoint.equivCusps 𝒢 c) ↔
        btw a b c :=
    btw_ratCast_iff a b c
  simp only [sbtw_iff_btw_not_btw, h]

/-- `OnePoint.equivCusps` evaluated at `SL(2, ℤ)`: the point `1/2` of `P¹(ℚ)` goes to the cusp
`1/2` of `∂ℍ`. -/
theorem equivCusps_SL2Z_half :
    (OnePoint.equivCusps 𝒮ℒ ((1 / 2 : ℚ) : OnePoint ℚ) : OnePoint ℝ) =
      ((1 / 2 : ℝ) : OnePoint ℝ) := by
  show OnePoint.map ((↑) : ℚ → ℝ) ((1 / 2 : ℚ) : OnePoint ℚ) = _
  rw [OnePoint.map_some]
  norm_num

/-- At `SL(2, ℤ)` the cusps `0 → 1 → ∞`, reached through `OnePoint.equivCusps`, are positively
ordered. -/
theorem sbtw_equivCusps_SL2Z :
    sbtw (OnePoint.equivCusps 𝒮ℒ ((0 : ℚ) : OnePoint ℚ))
      (OnePoint.equivCusps 𝒮ℒ ((1 : ℚ) : OnePoint ℚ)) (OnePoint.equivCusps 𝒮ℒ ∞) := by
  rw [sbtw_equivCusps_iff]
  show (_ : WithTop ℚ) < _ ∧ (_ : WithTop ℚ) < _ ∨
    (_ : WithTop ℚ) < _ ∧ (_ : WithTop ℚ) < _ ∨ (_ : WithTop ℚ) < _ ∧ (_ : WithTop ℚ) < _
  simp only [OnePoint.elim_some, OnePoint.elim_infty, WithTop.coe_lt_coe, WithTop.coe_lt_top,
    not_top_lt]
  norm_num

/-- The source's assumption dropped at `𝒢 = SL(2, ℤ)`: it is not torsion-free, not even modulo
`±1`. The image of `S = [[0, -1], [1, 0]]` lies in it, its square is not `1` (it is `-1`), and
its fourth power is `1`; so its image in `PSL(2, ℤ)` has order two. -/
theorem exists_torsion_SL2Z :
    ∃ g ∈ 𝒮ℒ, g ^ 2 ≠ 1 ∧ g ^ 4 = 1 := by
  have h2 : (Matrix.SpecialLinearGroup.mapGL ℝ ModularGroup.S : GL (Fin 2) ℝ) ^ 2 =
      -1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [sq, Matrix.SpecialLinearGroup.mapGL_coe_matrix, ModularGroup.coe_S, Matrix.mul_apply,
        Fin.sum_univ_two]
  refine ⟨Matrix.SpecialLinearGroup.mapGL ℝ ModularGroup.S, ⟨ModularGroup.S, rfl⟩, ?_, ?_⟩
  · rw [h2]
    intro h
    have h00 := congrArg (fun g : GL (Fin 2) ℝ => (g : Matrix (Fin 2) (Fin 2) ℝ) 0 0) h
    norm_num at h00
  · rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, h2, neg_one_sq]

/-- Printed case back: at `Γ(2)`, the torsion-free (modulo `±1`) group of the thrice-punctured
sphere, the cusps `0 → 1 → ∞` are positively ordered. Its torsion-freeness is not proved here. -/
theorem sbtw_equivCusps_Gamma2 :
    sbtw (OnePoint.equivCusps ((CongruenceSubgroup.Gamma 2 : Subgroup SL(2, ℤ)) :
        Subgroup (GL (Fin 2) ℝ)) ((0 : ℚ) : OnePoint ℚ))
      (OnePoint.equivCusps ((CongruenceSubgroup.Gamma 2 : Subgroup SL(2, ℤ)) :
        Subgroup (GL (Fin 2) ℝ)) ((1 : ℚ) : OnePoint ℚ))
      (OnePoint.equivCusps ((CongruenceSubgroup.Gamma 2 : Subgroup SL(2, ℤ)) :
        Subgroup (GL (Fin 2) ℝ)) ∞) := by
  rw [sbtw_equivCusps_iff]
  show (_ : WithTop ℚ) < _ ∧ (_ : WithTop ℚ) < _ ∨
    (_ : WithTop ℚ) < _ ∧ (_ : WithTop ℚ) < _ ∨ (_ : WithTop ℚ) < _ ∧ (_ : WithTop ℚ) < _
  simp only [OnePoint.elim_some, OnePoint.elim_infty, WithTop.coe_lt_coe, WithTop.coe_lt_top,
    not_top_lt]
  norm_num

end CyclicSetWidening
