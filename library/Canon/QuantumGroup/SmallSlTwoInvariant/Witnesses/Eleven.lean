/-
The quantum traces of the small quantum group at a fifth root of unity in the field of order 11.
-/
import Canon.Hopf.Clasp
import Canon.QuantumGroup.SmallSlTwo.Witnesses.Rep
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.RingTheory.MatrixAlgebra
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# The clasp at `ℓ = 5` and `ζ = 3` in `𝔽₁₁`

The number `(tr_q^ω ⊗ tr_q^ω)(c)` at the clasp element `c` is computed from matrices of size at
most `3`, with the values of `tr_q^ω` at `1`, `r`, `r⁻¹` and `r^(±4)`: the numbers that occur when
the formula of the SO(3) invariant is applied to presentations with and without crossings.

## Main results

* `QuantumGroup.SmallSlTwo.Eleven.omegaTrace_clasp`
* `QuantumGroup.SmallSlTwo.Eleven.omegaTrace_values`
-/

open TensorProduct
open scoped Kronecker

namespace QuantumGroup.SmallSlTwo.Eleven

/-- The number `11` is prime. -/
theorem fact_prime : Fact (Nat.Prime 11) := ⟨by decide⟩

attribute [local instance] fact_prime

/-- The unit `3` of `𝔽₁₁`, a primitive fifth root of unity. -/
abbrev three : (ZMod 11)ˣ := ⟨3, 4, by decide, by decide⟩

/-- The number `5` is odd. -/
theorem fact_odd : Fact (Odd 5) := ⟨by decide⟩

/-- The order of `3` in `𝔽₁₁` is `5`. -/
theorem fact_isPrimitiveRoot : Fact (IsPrimitiveRoot (three : ZMod 11) 5) :=
  ⟨⟨by decide, fun l hl => by
    have h : ∀ r < 5, (3 : ZMod 11) ^ r = 1 → r = 0 := by decide
    refine Nat.dvd_of_mod_eq_zero (h (l % 5) (Nat.mod_lt _ (by norm_num)) ?_)
    rw [← hl]
    conv_rhs => rw [← Nat.mod_add_div l 5, pow_add, pow_mul,
      show (three : ZMod 11) ^ 5 = 1 by decide, one_pow, mul_one]⟩⟩

attribute [local instance] fact_odd fact_isPrimitiveRoot

/-- The matrices of the module of highest weight `n`. -/
noncomputable def matrixRep (n : ℕ) (hn : n < 5) :
    SmallSlTwo three 5 →ₐ[ZMod 11] Matrix (Fin (n + 1)) (Fin (n + 1)) (ZMod 11) :=
  LinearMap.toMatrixAlgEquiv'.toAlgHom.comp (simpleRep three 5 n hn)

/-- The transposed matrices of the antipodes. -/
noncomputable def dualRep (n : ℕ) (hn : n < 5) :
    SmallSlTwo three 5 →ₐ[ZMod 11] Matrix (Fin (n + 1)) (Fin (n + 1)) (ZMod 11) :=
  (Matrix.transposeAlgEquiv (Fin (n + 1)) (ZMod 11) (ZMod 11)).symm.toAlgHom.comp
    ((AlgHom.op (matrixRep n hn)).comp (antipodeAlgHom three 5))

/-- The dual matrices are those of the antipode, transposed. -/
theorem dualRep_apply (n : ℕ) (hn : n < 5) (x : SmallSlTwo three 5) :
    dualRep n hn x = (matrixRep n hn (HopfAlgebra.antipode (ZMod 11) x)).transpose :=
  rfl

/-- The quantum trace in a simple module as a trace of matrices. -/
theorem quantumCharacter_eq (n : ℕ) (hn : n < 5) (x : SmallSlTwo three 5) :
    Hopf.quantumCharacter (simpleRep three 5 n hn) (K three 5) x =
      (kMatrix three n * matrixRep n hn x).trace := by
  simp [Hopf.quantumCharacter_apply', matrixRep]
  rw [LinearMap.trace_eq_matrix_trace _ (Pi.basisFun _ _)]
  simp [simpleRep, LinearMap.toMatrix_eq_toMatrix', LinearMap.toMatrix'_mul,
    show ∀ N : Matrix (Fin (n + 1)) (Fin (n + 1)) (ZMod 11),
      LinearMap.toMatrix' (Matrix.toLinAlgEquiv' N) = N from fun N => LinearMap.toMatrix'_toLin' N]

/-- The matrices of the two factors of a tensor, the first one dualised. -/
noncomputable def pairRep (a b : ℕ) (ha : a < 5) (hb : b < 5) :
    SmallSlTwo three 5 ⊗[ZMod 11] SmallSlTwo three 5 →ₐ[ZMod 11]
      Matrix (Fin (a + 1) × Fin (b + 1)) (Fin (a + 1) × Fin (b + 1)) (ZMod 11) :=
  (Matrix.kroneckerAlgEquiv (Fin (a + 1)) (Fin (b + 1)) (ZMod 11)).toAlgHom.comp
    (Algebra.TensorProduct.map (dualRep a ha) (matrixRep b hb))

/-- The value of `pairRep` on a pure tensor. -/
theorem pairRep_tmul (a b : ℕ) (ha : a < 5) (hb : b < 5) (x y : SmallSlTwo three 5) :
    pairRep a b ha hb (x ⊗ₜ y) = dualRep a ha x ⊗ₖ matrixRep b hb y := by
  simp [pairRep, Matrix.kroneckerAlgEquiv_apply]

/-- Quantum traces of the two factors, the first after the antipode, as one trace. -/
theorem trace_pairRep (a b : ℕ) (ha : a < 5) (hb : b < 5)
    (X : SmallSlTwo three 5 ⊗[ZMod 11] SmallSlTwo three 5) :
    LinearMap.mul' (ZMod 11) (ZMod 11) (TensorProduct.map
      (Hopf.quantumCharacter (simpleRep three 5 a ha) (K three 5) ∘ₗ
        HopfAlgebra.antipode (ZMod 11))
      (Hopf.quantumCharacter (simpleRep three 5 b hb) (K three 5)) X) =
      ((kMatrix three a ⊗ₖ kMatrix three b) * pairRep a b ha hb X).trace := by
  induction X using TensorProduct.induction_on with
  | zero => simp
  | tmul x y =>
    have hx : Hopf.quantumCharacter (simpleRep three 5 a ha) (K three 5)
        (HopfAlgebra.antipode (ZMod 11) x) = (kMatrix three a * dualRep a ha x).trace := by
      rw [quantumCharacter_eq, dualRep_apply, ← Matrix.trace_transpose, Matrix.transpose_mul,
        Matrix.trace_mul_comm, kMatrix, Matrix.diagonal_transpose]
    rw [pairRep_tmul, ← Matrix.mul_kronecker_mul, Matrix.trace_kronecker, TensorProduct.map_tmul,
      LinearMap.mul'_apply, LinearMap.comp_apply, hx, quantumCharacter_eq]
  | add x y hx hy => simp [mul_add, hx, hy]

/-- The coefficient of `F^m ⊗ E^m` in the R-matrix. -/
def thetaCoeff (m : ℕ) : ZMod 11 :=
  ((three : ZMod 11)⁻¹ - three) ^ m /
    ((three : ZMod 11) ^ (m * (m - 1) / 2) * QuantumGroup.qFactorial three m)

/-- The product of the quantum traces of the two factors of the clasp element `(S ⊗ 1)(R₂₁ R)` in
the simple modules of highest weights `a` and `b`, as one trace of matrices with the sums of the
R-matrix written out.  The antipode acts on the first factor of `R₂₁ R` alone, so its matrices are
those of the dual module, while the `K` of the quantum trace is outside it (`trace_pairRep`). -/
def claspTrace (a b : ℕ) : ZMod 11 :=
  ((kMatrix three a ⊗ₖ kMatrix three b) *
    (((∑ m ∈ Finset.range 5, thetaCoeff m •
          (((-(eMatrix three a * kMatrix three a ^ 4)).transpose ^ m) ⊗ₖ (fMatrix b ^ m))) *
        ((5 : ZMod 11)⁻¹ • ∑ i ∈ Finset.range 5, ∑ j ∈ Finset.range 5,
          (three : ZMod 11) ^ (2 * i * j) •
            (((kMatrix three a ^ 4).transpose ^ j) ⊗ₖ (kMatrix three b ^ i)))) *
      ((∑ m ∈ Finset.range 5, thetaCoeff m •
          (((-(kMatrix three a * fMatrix a)).transpose ^ m) ⊗ₖ (eMatrix three b ^ m))) *
        ((5 : ZMod 11)⁻¹ • ∑ i ∈ Finset.range 5, ∑ j ∈ Finset.range 5,
          (three : ZMod 11) ^ (2 * i * j) •
            (((kMatrix three a ^ 4).transpose ^ i) ⊗ₖ (kMatrix three b ^ j)))))).trace

/-- Quantum traces of the clasp element in two simple modules. -/
theorem quantumCharacter_clasp (a b : ℕ) (ha : a < 5) (hb : b < 5) :
    LinearMap.mul' (ZMod 11) (ZMod 11) (TensorProduct.map
      (Hopf.quantumCharacter (simpleRep three 5 a ha) (K three 5) ∘ₗ
        HopfAlgebra.antipode (ZMod 11))
      (Hopf.quantumCharacter (simpleRep three 5 b hb) (K three 5))
        (TensorProduct.comm (ZMod 11) _ _ (rMatrix three 5) * rMatrix three 5)) =
      claspTrace a b := by
  have hmE : ∀ n hn, matrixRep n hn (E three 5) = eMatrix three n := fun n hn => by
    simp [matrixRep, simpleRep]
  have hmF : ∀ n hn, matrixRep n hn (F three 5) = fMatrix n := fun n hn => by
    simp [matrixRep, simpleRep]
  have hmK : ∀ n hn, matrixRep n hn (K three 5) = kMatrix three n := fun n hn => by
    simp [matrixRep, simpleRep]
  have hE : dualRep a ha (E three 5) = (-(eMatrix three a * kMatrix three a ^ 4)).transpose := by
    simp [dualRep_apply, antipode_E, hmE, hmK]
  have hF : dualRep a ha (F three 5) = (-(kMatrix three a * fMatrix a)).transpose := by
    simp [dualRep_apply, antipode_F, hmF, hmK]
  have hK : dualRep a ha (K three 5) = (kMatrix three a ^ 4).transpose := by
    simp [dualRep_apply, antipode_K, hmK]
  rw [trace_pairRep, claspTrace]
  congr 2
  simp only [rMatrix, thetaCoeff, Finset.sum_mul, Finset.mul_sum, Finset.smul_sum, map_mul,
    map_sum, map_smul, smul_smul, smul_mul_smul_comm, Algebra.TensorProduct.tmul_mul_tmul,
    TensorProduct.comm_tmul, pairRep_tmul, map_pow, hE, hF, hK, hmE, hmF, hmK,
    Nat.cast_ofNat, ← Matrix.mul_kronecker_mul]

/-- `(tr_q^ω ⊗ tr_q^ω)(c) = 6` for the clasp element `c`. -/
theorem omegaTrace_clasp :
    omegaTrace three 5 (TensorProduct.lid (ZMod 11) _ ((omegaTrace three 5).rTensor _
      (Hopf.claspElement (ZMod 11) (rMatrix three 5)))) = 6 := by
  have h : ∀ X : SmallSlTwo three 5 ⊗[ZMod 11] SmallSlTwo three 5,
      omegaTrace three 5 (TensorProduct.lid (ZMod 11) _ ((omegaTrace three 5).rTensor _
        ((HopfAlgebra.antipode (ZMod 11)).rTensor _ X))) =
      ∑ a : Fin 2, ∑ b : Fin 2, balancedInt three (2 * (a : ℤ) + 1) *
        balancedInt three (2 * (b : ℤ) + 1) *
        LinearMap.mul' (ZMod 11) (ZMod 11) (TensorProduct.map
          (Hopf.quantumCharacter (simpleRep three 5 (2 * (a : ℕ)) (by omega)) (K three 5) ∘ₗ
            HopfAlgebra.antipode (ZMod 11))
          (Hopf.quantumCharacter (simpleRep three 5 (2 * (b : ℕ)) (by omega)) (K three 5)) X) := by
    intro X
    induction X using TensorProduct.induction_on with
    | zero => simp
    | tmul x y =>
      simp only [LinearMap.rTensor_tmul, TensorProduct.lid_tmul, map_smul, smul_eq_mul,
        TensorProduct.map_tmul, LinearMap.mul'_apply, LinearMap.comp_apply, omegaTrace,
        LinearMap.sum_apply, LinearMap.smul_apply]
      change (∑ a : Fin 2, _) * (∑ b : Fin 2, _) = _
      rw [Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    | add x y hx hy => simp only [map_add, hx, hy, mul_add, Finset.sum_add_distrib]
  rw [Hopf.claspElement, h]
  simp only [quantumCharacter_clasp, Fin.sum_univ_two]
  decide +kernel

/-- `tr_q^ω` at `1`, `r`, `r⁻¹`, `r ^ 4` and `r⁻¹ ^ 4`. -/
theorem omegaTrace_values :
    omegaTrace three 5 1 = 6 ∧ omegaTrace three 5 (ribbonElement three 5) = 10 ∧
      omegaTrace three 5 (Ring.inverse (ribbonElement three 5)) = 5 ∧
      omegaTrace three 5 (ribbonElement three 5 ^ 4) = 5 ∧
      omegaTrace three 5 (Ring.inverse (ribbonElement three 5) ^ 4) = 10 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [omegaTrace_one]
    decide +kernel
  · rw [omegaTrace_ribbonElement]
    decide +kernel
  · rw [omegaTrace_inverse_ribbonElement]
    decide +kernel
  · rw [omegaTrace_of_scalar three 5
      (c := fun i => ((three : ZMod 11) ^ (2 * i * (i + 1))) ^ 4) fun i hi => by
        rw [map_pow, simpleRep_ribbonElement three 5 i hi, smul_pow, one_pow]]
    decide +kernel
  · rw [omegaTrace_of_scalar three 5
      (c := fun i => (((three : ZMod 11) ^ (2 * i * (i + 1)))⁻¹) ^ 4) fun i hi => by
        rw [map_pow, simpleRep_inverse_ribbonElement three 5 i hi, smul_pow, one_pow]]
    decide +kernel

end QuantumGroup.SmallSlTwo.Eleven
