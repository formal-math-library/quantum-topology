import Canon.RepresentationTheory.QuantumGroup.SlTwo.HopfPairing
import Canon.QuantumGroup.UqSqSlTwo
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum.Prime


noncomputable section

open QuantumSl2.DrinfeldJimbo

namespace DividedPowerVanishes

local instance fact_prime_seventeen : Fact (Nat.Prime 17) := ⟨by norm_num⟩

def q17 : (ZMod 17)ˣ := ⟨2, 9, by decide, by decide⟩

theorem q17_pow_four : (q17 : ZMod 17) ^ 4 = -1 := by decide

theorem balancedFactorial_two_eq_zero {k : Type*} [Field k] (q : kˣ) (hq : (q : k) ^ 4 = -1) :
    balancedFactorial (q ^ 2) 2 = (0 : k) := by
  have h0 : (q : k) ≠ 0 := q.ne_zero
  have hv : balancedFactorial (q ^ 2) 2 = (q : k) ^ 2 + (q : k)⁻¹ ^ 2 := by
    simp [balancedFactorial, balancedInt, Finset.prod_range_succ, Finset.sum_range_succ]
    try ring
  have e : (q : k) ^ 2 * ((q : k) ^ 2 + (q : k)⁻¹ ^ 2) = (q : k) ^ 4 + 1 := by
    field_simp
    try ring
  rw [hq, neg_add_cancel] at e
  rw [hv]
  exact (mul_eq_zero.mp e).resolve_left (pow_ne_zero 2 h0)

/-- The images of `K`, `K⁻¹`, `E`, `F`, in this order, in a three-dimensional representation of
`U_{q²}(𝔰𝔩₂)` at `q = 2` over `ℤ/17`, where `q⁴ = -1`: `E` is the shift and `F` is zero. -/
def shiftGen : Fin 4 → Matrix (Fin 3) (Fin 3) (ZMod 17) :=
  ![!![1, 0, 0; 0, -1, 0; 0, 0, 1], !![1, 0, 0; 0, -1, 0; 0, 0, 1],
    !![0, 1, 0; 0, 0, 1; 0, 0, 0], 0]

/-- The representation of `U_{q²}(𝔰𝔩₂)` at `q = 2` over `ℤ/17` with the matrices `shiftGen`. -/
def shiftRep :
    QuantumGroup.UqSqSlTwo.Carrier (ZMod 17) q17 →ₐ[ZMod 17] Matrix (Fin 3) (Fin 3) (ZMod 17) :=
  QuantumGroup.UqSqSlTwo.lift shiftGen <| (QuantumGroup.UqSqSlTwo.respects_iff shiftGen).2 <| by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [shiftGen, q17, QuantumGroup.UqSqSlTwo.weightScalar, QuantumGroup.UqSqSlTwo.bracketScalar,
        Matrix.mul_apply, Fin.sum_univ_three] <;> decide

theorem dividedPower_E_two_eq_zero_at_seventeen :
    balancedFactorial (q17 ^ 2) 2 = (0 : ZMod 17) ∧
    dividedPower q17
      (QuantumGroup.UqSqSlTwo.E : QuantumGroup.UqSqSlTwo.Carrier (ZMod 17) q17) 2 = 0 ∧
    (QuantumGroup.UqSqSlTwo.E : QuantumGroup.UqSqSlTwo.Carrier (ZMod 17) q17) ^ 2 ≠ 0 := by
  have hbf : balancedFactorial (q17 ^ 2) 2 = (0 : ZMod 17) :=
    balancedFactorial_two_eq_zero q17 q17_pow_four
  refine ⟨hbf, ?_, fun h => ?_⟩
  · rw [dividedPower, hbf, inv_zero, zero_smul]
  · have h1 := congrArg (fun x => shiftRep x 0 2) h
    simp [shiftRep, shiftGen, pow_two, Matrix.mul_apply, Fin.sum_univ_three] at h1

theorem balancedFactorial_smul_dividedPower {k : Type*} [Field k] (q : kˣ) (n : ℕ)
    (h : balancedFactorial (q ^ 2) n ≠ (0 : k)) {B : Type*} [Ring B] [Algebra k B]
    (x : B) : balancedFactorial (q ^ 2) n • dividedPower q x n = x ^ n := by
  rw [dividedPower, smul_smul, mul_inv_cancel₀ h, one_smul]

end DividedPowerVanishes
