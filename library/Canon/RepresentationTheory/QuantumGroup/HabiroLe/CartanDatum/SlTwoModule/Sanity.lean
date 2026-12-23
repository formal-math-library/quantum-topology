import Canon.RepresentationTheory.QuantumGroup.HabiroLe.CartanDatum.SlTwoModule
import Mathlib.LinearAlgebra.Matrix.Trace

noncomputable section

namespace SlTwoModuleSanity

open QuantumGroup QuantumGroup.DrinfeldJimbo Finsupp

/-- The form `(a, b) ↦ c · a · b` on `ℤ[Unit]`.

See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
def unitForm (c : ℤ) : LinearMap.BilinForm ℤ (Unit →₀ ℤ) :=
  linearCombination ℤ fun _ => linearCombination ℤ fun _ => c

/-- The form on basis vectors.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem unitForm_single (c a b : ℤ) :
    unitForm c (single () a) (single () b) = a * b * c := by
  simp only [unitForm, linearCombination_single, LinearMap.smul_apply, smul_eq_mul]
  ring

/-- The Cartan datum on one vertex with `i · i = 2 d`, `d > 0`: the datum of `sl₂`, its form
scaled by `d`.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
def rankOne (d : ℕ) (hd : 0 < d) : CartanDatum Unit where
  finite := inferInstance
  form := unitForm (2 * d)
  isSymm := by
    refine LinearMap.BilinForm.isSymm_def.2 fun x y => ?_
    have h : LinearMap.flip (unitForm (2 * d)) = unitForm (2 * d) := by
      refine lhom_ext fun i a => lhom_ext fun j b => ?_
      rw [LinearMap.flip_apply, Subsingleton.elim i (), Subsingleton.elim j (), unitForm_single,
        unitForm_single]
      ring
    simpa only [LinearMap.flip_apply] using LinearMap.congr_fun₂ h y x
  exists_form_single_self i := ⟨d, hd, by rw [Subsingleton.elim i (), unitForm_single]; ring⟩
  exists_d i j h := (h (Subsingleton.elim i j)).elim

/-- The datum of `sl₂`: `i · i = 2`.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
abbrev sl2 : CartanDatum Unit := rankOne 1 one_pos

/-- The scaled datum: `i · i = 4`.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
abbrev sl2Scaled : CartanDatum Unit := rankOne 2 two_pos

/-- The Gram entry of `rankOne d` is `2 d`.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem rankOne_gram (d : ℕ) (hd : 0 < d) : (Matrix.of (rankOne d hd).pairing) () () = 2 * d := by
  simp [CartanDatum.pairing, rankOne, unitForm_single]

/-- The parameter of `sl₂` is `v`: the parameter `SlTwoModule.param sl2` equals `ratParam ℚ`.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem param_sl2 : (SlTwoModule.param sl2 : (RatFunc ℚ)ˣ) = ratParam ℚ := by
  rw [SlTwoModule.param, rankOne_gram]
  norm_num

/-- `[1] = 1` for the balanced integer.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem balancedInt_one (w : (RatFunc ℚ)ˣ) : balancedInt w 1 = 1 := by
  simp [balancedInt]

/-- `[2] = v + v⁻¹` for the balanced integer at `v`.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem balancedInt_two :
    balancedInt (ratParam ℚ) 2 = RatFunc.X + RatFunc.X⁻¹ := by
  have hs : Int.sign 2 = 1 := rfl
  simp [balancedInt, Finset.sum_range_succ, ratParam, hs]

/-- The weights of `V_N` are symmetric about `0`: `weight N (rev j) = - weight N j` (the reading
`N - 2j`, or `0, …, N-1`, fails).
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem weight_rev (N : ℕ) (j : Fin N) :
    SlTwoModule.weight N j.rev = - SlTwoModule.weight N j := by
  simp only [SlTwoModule.weight, Fin.val_rev]
  have := j.isLt
  rw [Nat.cast_sub (by omega : (j : ℕ) + 1 ≤ N)]
  push_cast
  ring

/-- Remark 2.10 in the variable `v` (`q^{1/2} = v`): on `V_3` the trace of `K` is
`v² + 1 + v⁻²`, the balanced integer `[3]` (a reading with weights `0, 2, 4` fails).
See more: Murakami, An introduction to the volume conjecture, Remark 2.10, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem trace_kMat_three :
    Matrix.trace (SlTwoModule.kMat (ratParam ℚ) 3 1) =
      RatFunc.X ^ 2 + 1 + (RatFunc.X ^ 2)⁻¹ ∧
      Matrix.trace (SlTwoModule.kMat (ratParam ℚ) 3 1) = balancedInt (ratParam ℚ) 3 := by
  have h : Matrix.trace (SlTwoModule.kMat (ratParam ℚ) 3 1) =
      RatFunc.X ^ 2 + 1 + (RatFunc.X ^ 2)⁻¹ := by
    simp [Matrix.trace, SlTwoModule.kMat, Fin.sum_univ_three, SlTwoModule.weight, ratParam]
  refine ⟨h, ?_⟩
  rw [h]
  have hs : Int.sign 3 = 1 := rfl
  simp [balancedInt, Finset.sum_range_succ, ratParam, hs]

/-- On `V_3`: `E e_1 = [1][2] e_0 = (v + v⁻¹) e_0` and `E e_2 = [2][1] e_1`, while the entry
`(0, 2)` is `0`: `E` raises by one step only.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem eMat_three :
    SlTwoModule.eMat (ratParam ℚ) 3 0 1 = RatFunc.X + RatFunc.X⁻¹ ∧
      SlTwoModule.eMat (ratParam ℚ) 3 1 2 = RatFunc.X + RatFunc.X⁻¹ ∧
      SlTwoModule.eMat (ratParam ℚ) 3 0 2 = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [SlTwoModule.eMat]
  · norm_num [balancedInt_one, balancedInt_two]
  · norm_num [balancedInt_one, balancedInt_two]

/-- On `V_3`, `F` is nilpotent of order exactly `3`: `F² ≠ 0` (it sends `e_0` to `e_2`), `F³ = 0`.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem fMat_three_nilpotent :
    (SlTwoModule.fMat 3 : Matrix (Fin 3) (Fin 3) (RatFunc ℚ)) ^ 2 ≠ 0 ∧
      (SlTwoModule.fMat 3 : Matrix (Fin 3) (Fin 3) (RatFunc ℚ)) ^ 3 = 0 := by
  constructor
  · intro h
    have := congrFun (congrFun h 2) 0
    simp [pow_two, Matrix.mul_apply, Fin.sum_univ_three, SlTwoModule.fMat] at this
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [pow_succ, Matrix.mul_apply, Fin.sum_univ_three, SlTwoModule.fMat]

/-- The parameter of the scaled datum (`i · i = 4`) is `v_i = v²` (not `v`, nor `v⁴`).
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem param_sl2Scaled :
    (SlTwoModule.param sl2Scaled : (RatFunc ℚ)ˣ) = ratParam ℚ ^ (2 : ℤ) := by
  rw [SlTwoModule.param, rankOne_gram]
  norm_num

/-- `[E, F]` acts on `V_2` of `sl₂` by `diag(1, -1)`: `(K - K⁻¹)/(v - v⁻¹)` at weights `±1`.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem matRep_commutator_two :
    SlTwoModule.matRep ℚ sl2 2 (E () * F () - F () * E ()) =
      Matrix.diagonal ![(1 : RatFunc ℚ), -1] := by
  rw [map_sub, map_mul, map_mul, SlTwoModule.matRep_E, SlTwoModule.matRep_F,
    SlTwoModule.eMat_mul_fMat, SlTwoModule.fMat_mul_eMat]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [balancedInt_one, SlTwoModule.balancedInt_zero_eq]

/-- Through `ρ_2`: `F e_0 = e_1` and `E e_1 = e_0` (the reading with `E` lowering fails).
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem rep_two_F_E :
    SlTwoModule.rep ℚ sl2 2 (F ()) (Pi.single 0 1) = Pi.single 1 1 ∧
      SlTwoModule.rep ℚ sl2 2 (E ()) (Pi.single 1 1) = Pi.single 0 1 := by
  simp only [SlTwoModule.rep, AlgHom.coe_comp, Function.comp_apply, AlgEquiv.coe_toAlgHom,
    SlTwoModule.matRep_E, SlTwoModule.matRep_F, Matrix.toLinAlgEquiv'_apply]
  constructor
  · ext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, SlTwoModule.fMat]
  · ext i
    fin_cases i <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, SlTwoModule.eMat, balancedInt_one]

end SlTwoModuleSanity
