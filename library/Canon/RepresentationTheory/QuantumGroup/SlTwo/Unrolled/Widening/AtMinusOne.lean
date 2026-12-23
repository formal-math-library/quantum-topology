import Canon.RepresentationTheory.QuantumGroup.SlTwo.Unrolled
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

open Complex

namespace QuantumSl2.Unrolled.AtMinusOne

/-- `e^{πi/r}` squared is not `1` for an integer `r ≥ 2`.

See more: bcgp-non-semisimple-tqft, §2.1, pdf p. 6.
Catalogue: qt-def-unrolled-quantum-group-u-q-h-sl-2. -/
theorem exp_pi_div_sq_ne_one (r : ℕ) (hr : 2 ≤ r) :
    Complex.exp (Real.pi * I / r) ^ 2 ≠ 1 := by
  rw [← Complex.exp_nat_mul, Ne, Complex.exp_eq_one_iff]
  rintro ⟨n, hn⟩
  push_cast at hn
  have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast (by omega : r ≠ 0)
  have hX : (2 * Real.pi * I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hd : (2 : ℂ) * (Real.pi * I / r) * r = 2 * Real.pi * I := by
    field_simp
  have hc : ((n * r : ℤ) : ℂ) = 1 := by
    apply mul_right_cancel₀ hX
    push_cast
    linear_combination (-(r : ℂ)) * hn + hd
  have hz : (n * r : ℤ) = 1 := by exact_mod_cast hc
  have hdvd : r ∣ 1 := by exact_mod_cast (Dvd.intro_left n hz : (r : ℤ) ∣ 1)
  have := Nat.le_of_dvd one_pos hdvd
  omega

/-- The source's standing assumption, as we formalise it, fails at `q = -1`: `q² = 1`, the denominator `q - q⁻¹` of the
last relation is `0`, and `-1 = e^{πi/r}` for no integer `r ≥ 2`.
See more: bcgp-non-semisimple-tqft, §2.1, pdf p. 6.
Catalogue: qt-def-unrolled-quantum-group-u-q-h-sl-2. -/
theorem source_assumption_fails :
    ((-1 : ℂˣ) : ℂ) ^ 2 = 1 ∧ ((-1 : ℂˣ) : ℂ) - (((-1 : ℂˣ)⁻¹ : ℂˣ) : ℂ) = 0 ∧
      ∀ r : ℕ, 2 ≤ r → ((-1 : ℂˣ) : ℂ) ≠ Complex.exp (Real.pi * I / r) := by
  refine ⟨by norm_num, by simp, fun r hr h => exp_pi_div_sq_ne_one r hr ?_⟩
  rw [← h]
  norm_num

/-- At `q = -1` the last defining relation of `U_q^H sl(2)` reads `[E,F] = 0`.
See more: bcgp-non-semisimple-tqft, §2.1, pdf p. 6.
Catalogue: qt-def-unrolled-quantum-group-u-q-h-sl-2. -/
theorem gen_E_comm_F :
    (gen .E : Unrolled ℂ (-1)) * gen .F - gen .F * gen .E = 0 := by
  have h := RingQuot.mkAlgHom_rel ℂ (UnrolledRel.eF (k := ℂ) (q := -1))
  simp only [map_mul, map_sub, map_smul] at h
  rw [gen, gen, h]
  simp

/-- The generators on `ℂ²` at `q = -1`: `E ↦ E₁₂`, `F ↦ 0`, `K ↦ 2`, `K⁻¹ ↦ 1/2`,
`H ↦ diag(1, -1)`.

See more: bcgp-non-semisimple-tqft, §2.1, pdf p. 6.
Catalogue: qt-def-unrolled-quantum-group-u-q-h-sl-2. -/
noncomputable def twoAction : GeneratorH → Matrix (Fin 2) (Fin 2) ℂ
  | .E => !![0, 1; 0, 0]
  | .F => 0
  | .K => !![2, 0; 0, 2]
  | .Kinv => !![1 / 2, 0; 0, 1 / 2]
  | .H => !![1, 0; 0, -1]

/-- The matrices `twoAction` satisfy the nine relations of `U_q^H sl(2)` at `q = -1`.

See more: bcgp-non-semisimple-tqft, §2.1, pdf p. 6.
Catalogue: qt-def-unrolled-quantum-group-u-q-h-sl-2. -/
theorem twoAction_respects ⦃a b : FreeAlgebra ℂ GeneratorH⦄ (h : UnrolledRel ℂ (-1) a b) :
    FreeAlgebra.lift ℂ twoAction a = FreeAlgebra.lift ℂ twoAction b := by
  cases h <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [twoAction, one_add_one_eq_two]

/-- A two-dimensional module of `U_q^H sl(2)` at `q = -1`.
See more: bcgp-non-semisimple-tqft, §2.1, pdf p. 6.
Catalogue: qt-def-unrolled-quantum-group-u-q-h-sl-2. -/
noncomputable def twoRep : Unrolled ℂ (-1) →ₐ[ℂ] Matrix (Fin 2) (Fin 2) ℂ :=
  RingQuot.liftAlgHom ℂ ⟨FreeAlgebra.lift ℂ twoAction, twoAction_respects⟩

/-- `twoRep` on a generator is `twoAction`.

See more: bcgp-non-semisimple-tqft, §2.1, pdf p. 6.
Catalogue: qt-def-unrolled-quantum-group-u-q-h-sl-2. -/
theorem twoRep_gen (g : GeneratorH) : twoRep (gen g) = twoAction g := by
  rw [twoRep, gen, RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply]

/-- At `q = -1` the algebra is not degenerate, and it admits what the source's setting excludes:
`E ≠ 0` and `[E,F] = 0`, yet `K` acts on a module by `2`, so `K² ≠ 1` there (at `q² ≠ 1`,
`[E,F] = 0` on a module forces `K = K⁻¹`, so `K² = 1`, on it).
See more: bcgp-non-semisimple-tqft, §2.1, pdf p. 6.
Catalogue: qt-def-unrolled-quantum-group-u-q-h-sl-2. -/
theorem wide_instance :
    (gen .E : Unrolled ℂ (-1)) ≠ 0 ∧
      (gen .E : Unrolled ℂ (-1)) * gen .F - gen .F * gen .E = 0 ∧
      twoRep (gen .K) ^ 2 ≠ 1 := by
  refine ⟨fun h => ?_, gen_E_comm_F, fun h => ?_⟩
  · have h' := congrFun (congrFun (congrArg twoRep h) 0) 1
    rw [twoRep_gen, map_zero] at h'
    simp [twoAction] at h'
  · have h' := congrFun (congrFun h 0) 0
    rw [twoRep_gen] at h'
    simp [twoAction, sq] at h'
    norm_num at h'

/-- At `q = e^{πi/r}`, `r ≥ 2`, the scalar of the last relation is a
true inverse of `q - q⁻¹`. The relation in `Unrolled ℂ q` is not stated here.
See more: bcgp-non-semisimple-tqft, §2.1, pdf p. 6.
Catalogue: qt-def-unrolled-quantum-group-u-q-h-sl-2. -/
theorem printed_case (r : ℕ) (hr : 2 ≤ r) :
    let q : ℂˣ := Units.mk0 (Complex.exp (Real.pi * I / r)) (Complex.exp_ne_zero _)
    ((q : ℂ) - ((q⁻¹ : ℂˣ) : ℂ)) * ((q : ℂ) - ((q⁻¹ : ℂˣ) : ℂ))⁻¹ = 1 := by
  intro q
  apply mul_inv_cancel₀
  intro h
  apply exp_pi_div_sq_ne_one r hr
  have h' : (q : ℂ) = ((q⁻¹ : ℂˣ) : ℂ) := sub_eq_zero.mp h
  calc Complex.exp (Real.pi * I / r) ^ 2 = (q : ℂ) * ((q⁻¹ : ℂˣ) : ℂ) := by
        rw [sq, ← h']; rfl
    _ = 1 := Units.mul_inv q

end QuantumSl2.Unrolled.AtMinusOne
