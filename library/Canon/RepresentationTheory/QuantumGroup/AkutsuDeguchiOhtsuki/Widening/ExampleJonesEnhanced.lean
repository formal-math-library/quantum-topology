import Canon.RepresentationTheory.QuantumGroup.AkutsuDeguchiOhtsuki.Widening.ExampleFlipOperators

namespace AkutsuDeguchiOhtsukiJonesEnhancedExample

open TensorProduct Matrix
open scoped Kronecker
open AkutsuDeguchiOhtsukiJonesExample (W bW bWW elemMat heckeMat heckeInvMat jonesR
  toMatrix_jonesR toMatrix_jonesR_symm isYangBaxterOperator_jonesR)
open AkutsuDeguchiOhtsukiFlipExample (toMatrix_tensorSquareEquiv_conj')

/-- The matrix `diag(1/4, 4)` of the enhancement of the Jones R-matrix at `t = 2`: it is
`diag(t⁻², t²)`. -/
def jonesMuMat : Matrix (Fin 2) (Fin 2) ℚ := (1 / 4 : ℚ) • elemMat 0 0 + (4 : ℚ) • elemMat 1 1

/-- The matrix `diag(4, 1/4)`, the inverse of `jonesMuMat`. -/
def jonesMuInvMat : Matrix (Fin 2) (Fin 2) ℚ := (4 : ℚ) • elemMat 0 0 + (1 / 4 : ℚ) • elemMat 1 1

/-- `diag(4, 1/4)` is a right inverse of `diag(1/4, 4)`. -/
lemma jonesMuMat_mul_inv : jonesMuMat * jonesMuInvMat = 1 := by decide +kernel

/-- `diag(4, 1/4)` is a left inverse of `diag(1/4, 4)`. -/
lemma jonesMuInvMat_mul : jonesMuInvMat * jonesMuMat = 1 := by decide +kernel

/-- The enhancement `μ = diag(1/4, 4)` as an automorphism of `ℚ²`. -/
noncomputable def jonesMu : W ≃ₗ[ℚ] W :=
  Matrix.toLinOfInv bW bW jonesMuMat_mul_inv jonesMuInvMat_mul

/-- The matrix of `μ` is `diag(1/4, 4)`. -/
lemma toMatrix_jonesMu : LinearMap.toMatrix bW bW jonesMu.toLinearMap = jonesMuMat := by
  rw [show jonesMu.toLinearMap = toLin bW bW jonesMuMat from LinearMap.ext fun _ => rfl,
    LinearMap.toMatrix_toLin]

/-- The matrix of `id ⊗ μ` on `ℚ² ⊗ ℚ²` is `1 ⊗ diag(1/4, 4)`. -/
lemma toMatrix_lTensor_jonesMu :
    LinearMap.toMatrix bWW bWW (jonesMu.toLinearMap.lTensor W) = 1 ⊗ₖ jonesMuMat := by
  rw [LinearMap.lTensor, TensorProduct.toMatrix_map, LinearMap.toMatrix_id, toMatrix_jonesMu]

/-- The scalar `a = 8 = t³` of the enhanced Jones operator at `t = 2`. -/
def jonesA : ℚˣ := Units.mk0 8 (by norm_num)

/-- The Jones R-matrix at `t = q^{1/4} = 2` with the enhancement `μ = diag(t⁻², t²) = diag(1/4, 4)`
and the scalars `a = t³ = 8`, `b = 1` is an enhanced Yang–Baxter operator on `ℚ²`: `R` satisfies
the Yang–Baxter equation, commutes with `μ ⊗ μ`, and `Sp₂(R (id ⊗ μ)) = 8 • id`,
`Sp₂(R⁻¹ (id ⊗ μ)) = (1/8) • id`. Here `R` is not a multiple of a flip: it satisfies the skein
relation of the Jones polynomial. -/
noncomputable def jonesYB : EnhancedYangBaxterOperator ℚ W where
  R := jonesR
  μ := jonesMu
  a := jonesA
  b := 1
  yangBaxter := isYangBaxterOperator_jonesR
  commute_map_μ := by
    show jonesR.toLinearMap * TensorProduct.map jonesMu.toLinearMap jonesMu.toLinearMap =
      TensorProduct.map jonesMu.toLinearMap jonesMu.toLinearMap * jonesR.toLinearMap
    apply (LinearMap.toMatrix bWW bWW).injective
    rw [LinearMap.toMatrix_mul, LinearMap.toMatrix_mul, TensorProduct.toMatrix_map,
      toMatrix_jonesR, toMatrix_jonesMu]
    decide +kernel
  partialTrace_R := by
    apply (LinearMap.toMatrix bW bW).injective
    ext i i'
    rw [AkutsuDeguchiOhtsukiAgreement.toMatrix_partialTrace bW bW, LinearMap.toMatrix_mul,
      toMatrix_jonesR, toMatrix_lTensor_jonesMu, map_smul, LinearMap.toMatrix_one,
      show ((jonesA * 1 : ℚˣ) : ℚ) = 8 from by simp [jonesA]]
    fin_cases i <;> fin_cases i' <;> decide +kernel
  partialTrace_R_symm := by
    apply (LinearMap.toMatrix bW bW).injective
    ext i i'
    rw [AkutsuDeguchiOhtsukiAgreement.toMatrix_partialTrace bW bW, LinearMap.toMatrix_mul,
      toMatrix_jonesR_symm, toMatrix_lTensor_jonesMu, map_smul, LinearMap.toMatrix_one,
      show ((jonesA⁻¹ * 1 : ℚˣ) : ℚ) = 1 / 8 from by simp [jonesA]]
    fin_cases i <;> fin_cases i' <;> decide +kernel

/-- The enhancement `μ = diag(1/4, 4)` has trace `17/4 = t² + t⁻²`. -/
theorem trace_jonesMu : LinearMap.trace ℚ W jonesYB.μ.toLinearMap = 17 / 4 := by
  rw [LinearMap.trace_eq_matrix_trace ℚ bW, show jonesYB.μ = jonesMu from rfl, toMatrix_jonesMu]
  decide +kernel

/-- On two strands, the map `id ⊗ g` of `W^{⊗2}` (identity on the first factor) is `id ⊗ g` on
`W ⊗ W`, read through `W ⊗ W ≃ W^{⊗2}`. -/
lemma map_id_snd (g : Module.End ℚ W) :
    (PiTensorProduct.map fun j : Fin 2 => if j = 0 then LinearMap.id else g) =
      TensorPower.tensorSquareEquiv.conj (TensorProduct.map LinearMap.id g) := by
  refine PiTensorProduct.ext (MultilinearMap.ext fun v => ?_)
  have hv : PiTensorProduct.tprod ℚ v = TensorPower.tensorSquareEquiv (v 0 ⊗ₜ[ℚ] v 1) := by
    rw [QuantumSlTwoNatBraiding.tensorSquareEquiv_tmul]; congr 1; funext i; fin_cases i <;> rfl
  rw [LinearMap.compMultilinearMap_apply, LinearMap.compMultilinearMap_apply, hv,
    LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply, TensorProduct.map_tmul,
    QuantumSlTwoNatBraiding.tensorSquareEquiv_tmul, QuantumSlTwoNatBraiding.tensorSquareEquiv_tmul,
    PiTensorProduct.map_tprod]
  congr 1; funext i; fin_cases i <;> rfl

/-- The braid `σ_1³` on two strings, whose closure is a trefoil knot: `T_{S,1}` is the scalar
`4111/65536`, the value `q + q³ - q⁴` of the Jones polynomial of the trefoil at `q = t⁻⁴ = 1/16`. -/
theorem alexanderTypeOperator_trefoil :
    jonesYB.alexanderTypeOperator 1 [(0, true), (0, true), (0, true)] =
      (4111 / 65536 : ℚ) • 1 := by
  have hw : (FreeGroup.mk [((0 : Fin (2 - 1)), true), (0, true), (0, true)]) =
      FreeGroup.of 0 ^ 3 := by
    rw [pow_succ, pow_two]; rfl
  have hbraid : (QuantumGroup.braidWordHom jonesYB.R (1 + 1)
      (FreeGroup.mk ([(0, true), (0, true), (0, true)] : List (Fin 1 × Bool)))).toLinearMap =
      TensorPower.tensorSquareEquiv.conj (jonesR.toLinearMap ^ 3) := by
    show (QuantumGroup.braidWordHom jonesR 2
      (FreeGroup.mk [((0 : Fin (2 - 1)), true), (0, true), (0, true)])).toLinearMap = _
    rw [hw, map_pow, QuantumSlTwoNatBraiding.braidWordHom_two,
      QuantumSlTwoNatBraiding.conj_pow]
  have hmap : (PiTensorProduct.map fun j : Fin (1 + 1) =>
      if j = 0 then LinearMap.id else jonesYB.μ.toLinearMap) =
      TensorPower.tensorSquareEquiv.conj (TensorProduct.map LinearMap.id jonesMu.toLinearMap) :=
    map_id_snd _
  have hs : ((jonesYB.a ^ (-GeometricBraid.wordWrithe
      ([(0, true), (0, true), (0, true)] : List (Fin 1 × Bool))) *
      jonesYB.b ^ (-(((1 : ℕ) : ℤ) + 1)) : ℚˣ) : ℚ) = 1 / 512 := by
    show ((jonesA ^ (-GeometricBraid.wordWrithe
      ([(0, true), (0, true), (0, true)] : List (Fin 1 × Bool))) *
      1 ^ (-(((1 : ℕ) : ℤ) + 1)) : ℚˣ) : ℚ) = 1 / 512
    simp [GeometricBraid.wordWrithe, jonesA]
    norm_num
  apply (LinearMap.toMatrix bW bW).injective
  rw [EnhancedYangBaxterOperator.alexanderTypeOperator, hbraid, hmap, ← LinearEquiv.conj_comp,
    hs, map_smul, map_smul, AkutsuDeguchiOhtsukiAgreement.toMatrix_partialTraceToOne,
    LinearMap.toMatrix_one]
  erw [toMatrix_tensorSquareEquiv_conj']
  rw [LinearMap.toMatrix_comp bWW bWW bWW, pow_succ, pow_two, LinearMap.toMatrix_mul,
    LinearMap.toMatrix_mul, toMatrix_jonesR, TensorProduct.toMatrix_map, LinearMap.toMatrix_id,
    toMatrix_jonesMu]
  ext i i'
  fin_cases i <;> fin_cases i' <;> decide +kernel

/-- The braid `σ_1²` on two strings, whose closure is a Hopf link: `T_{S,1}` is the scalar
`257/1024 = t⁻² (1 + t⁻⁸)` at `t = 2`. -/
theorem alexanderTypeOperator_hopf :
    jonesYB.alexanderTypeOperator 1 [(0, true), (0, true)] = (257 / 1024 : ℚ) • 1 := by
  have hw : (FreeGroup.mk [((0 : Fin (2 - 1)), true), (0, true)]) = FreeGroup.of 0 ^ 2 := by
    rw [pow_two]; rfl
  have hbraid : (QuantumGroup.braidWordHom jonesYB.R (1 + 1)
      (FreeGroup.mk ([(0, true), (0, true)] : List (Fin 1 × Bool)))).toLinearMap =
      TensorPower.tensorSquareEquiv.conj (jonesR.toLinearMap ^ 2) := by
    show (QuantumGroup.braidWordHom jonesR 2
      (FreeGroup.mk [((0 : Fin (2 - 1)), true), (0, true)])).toLinearMap = _
    rw [hw, map_pow, QuantumSlTwoNatBraiding.braidWordHom_two,
      QuantumSlTwoNatBraiding.conj_pow]
  have hmap : (PiTensorProduct.map fun j : Fin (1 + 1) =>
      if j = 0 then LinearMap.id else jonesYB.μ.toLinearMap) =
      TensorPower.tensorSquareEquiv.conj (TensorProduct.map LinearMap.id jonesMu.toLinearMap) :=
    map_id_snd _
  have hs : ((jonesYB.a ^ (-GeometricBraid.wordWrithe
      ([(0, true), (0, true)] : List (Fin 1 × Bool))) *
      jonesYB.b ^ (-(((1 : ℕ) : ℤ) + 1)) : ℚˣ) : ℚ) = 1 / 64 := by
    show ((jonesA ^ (-GeometricBraid.wordWrithe
      ([(0, true), (0, true)] : List (Fin 1 × Bool))) *
      1 ^ (-(((1 : ℕ) : ℤ) + 1)) : ℚˣ) : ℚ) = 1 / 64
    simp [GeometricBraid.wordWrithe, jonesA]
    norm_num
  apply (LinearMap.toMatrix bW bW).injective
  rw [EnhancedYangBaxterOperator.alexanderTypeOperator, hbraid, hmap, ← LinearEquiv.conj_comp,
    hs, map_smul, map_smul, AkutsuDeguchiOhtsukiAgreement.toMatrix_partialTraceToOne,
    LinearMap.toMatrix_one]
  erw [toMatrix_tensorSquareEquiv_conj']
  rw [LinearMap.toMatrix_comp bWW bWW bWW, pow_two, LinearMap.toMatrix_mul, toMatrix_jonesR,
    TensorProduct.toMatrix_map, LinearMap.toMatrix_id, toMatrix_jonesMu]
  ext i i'
  fin_cases i <;> fin_cases i' <;> decide +kernel

/-- The inverse of `R` read on `W^{⊗2}` is `R⁻¹` read on `W^{⊗2}`. -/
lemma inv_tensorSquare_trans (c : W ⊗[ℚ] W ≃ₗ[ℚ] W ⊗[ℚ] W) :
    (TensorPower.tensorSquareEquiv.symm ≪≫ₗ c ≪≫ₗ TensorPower.tensorSquareEquiv :
        ⨂[ℚ]^2 W ≃ₗ[ℚ] ⨂[ℚ]^2 W)⁻¹ =
      TensorPower.tensorSquareEquiv.symm ≪≫ₗ c.symm ≪≫ₗ TensorPower.tensorSquareEquiv :=
  rfl

/-- The braid `σ_1⁻³` on two strings, whose closure is the mirror image of the trefoil of `σ_1³`:
`T_{S,1}` is the scalar `-61424`, the value of `q + q³ - q⁴` at `q = t⁴ = 16`. It differs from the
scalar `4111/65536` of `σ_1³`: the two trefoil knots are told apart. -/
theorem alexanderTypeOperator_mirrorTrefoil :
    jonesYB.alexanderTypeOperator 1 [(0, false), (0, false), (0, false)] =
      (-61424 : ℚ) • 1 := by
  have hw : (FreeGroup.mk [((0 : Fin (2 - 1)), false), (0, false), (0, false)]) =
      (FreeGroup.of 0)⁻¹ ^ 3 := by
    rw [pow_succ, pow_two]; rfl
  have hbraid : (QuantumGroup.braidWordHom jonesYB.R (1 + 1)
      (FreeGroup.mk ([(0, false), (0, false), (0, false)] : List (Fin 1 × Bool)))).toLinearMap =
      TensorPower.tensorSquareEquiv.conj (jonesR.symm.toLinearMap ^ 3) := by
    show (QuantumGroup.braidWordHom jonesR 2
      (FreeGroup.mk [((0 : Fin (2 - 1)), false), (0, false), (0, false)])).toLinearMap = _
    rw [hw, map_pow, map_inv, QuantumSlTwoNatBraiding.braidWordHom_two, inv_tensorSquare_trans,
      QuantumSlTwoNatBraiding.conj_pow]
  have hmap : (PiTensorProduct.map fun j : Fin (1 + 1) =>
      if j = 0 then LinearMap.id else jonesYB.μ.toLinearMap) =
      TensorPower.tensorSquareEquiv.conj (TensorProduct.map LinearMap.id jonesMu.toLinearMap) :=
    map_id_snd _
  have hs : ((jonesYB.a ^ (-GeometricBraid.wordWrithe
      ([(0, false), (0, false), (0, false)] : List (Fin 1 × Bool))) *
      jonesYB.b ^ (-(((1 : ℕ) : ℤ) + 1)) : ℚˣ) : ℚ) = 512 := by
    show ((jonesA ^ (-GeometricBraid.wordWrithe
      ([(0, false), (0, false), (0, false)] : List (Fin 1 × Bool))) *
      1 ^ (-(((1 : ℕ) : ℤ) + 1)) : ℚˣ) : ℚ) = 512
    simp [GeometricBraid.wordWrithe, jonesA]
    norm_num
  apply (LinearMap.toMatrix bW bW).injective
  rw [EnhancedYangBaxterOperator.alexanderTypeOperator, hbraid, hmap, ← LinearEquiv.conj_comp,
    hs, map_smul, map_smul, AkutsuDeguchiOhtsukiAgreement.toMatrix_partialTraceToOne,
    LinearMap.toMatrix_one]
  erw [toMatrix_tensorSquareEquiv_conj']
  rw [LinearMap.toMatrix_comp bWW bWW bWW, pow_succ, pow_two, LinearMap.toMatrix_mul,
    LinearMap.toMatrix_mul, toMatrix_jonesR_symm, TensorProduct.toMatrix_map,
    LinearMap.toMatrix_id, toMatrix_jonesMu]
  ext i i'
  fin_cases i <;> fin_cases i' <;> decide +kernel

end AkutsuDeguchiOhtsukiJonesEnhancedExample
