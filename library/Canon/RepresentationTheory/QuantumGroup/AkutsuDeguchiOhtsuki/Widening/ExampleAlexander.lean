import Canon.RepresentationTheory.QuantumGroup.AkutsuDeguchiOhtsuki.Widening.Conjugation

/-!
# The Alexander R-matrix on the plane

An enhanced Yang–Baxter operator of Alexander type whose enhancement has trace zero, over `ℚ`:
the R-matrix of the Alexander polynomial on the plane `ℚ²`, at `t = 4`,

`R (e₀ ⊗ e₀) = e₀ ⊗ e₀`, `R (e₀ ⊗ e₁) = e₁ ⊗ e₀`, `R (e₁ ⊗ e₀) = 4 e₀ ⊗ e₁ - 3 e₁ ⊗ e₀`,
`R (e₁ ⊗ e₁) = -4 e₁ ⊗ e₁`,

with `μ = diag(1, -1)`, `a = 2` and `b = 1/2`.

* `AkutsuDeguchiOhtsukiAlexanderExample.alexanderYB`: the enhanced Yang–Baxter operator.
* `AkutsuDeguchiOhtsukiAlexanderExample.exists_alexanderTypeOperator_eq_smul_one`: for every braid
  word on any number of strings, `T_{S,1}(ξ)` is a scalar. The proof is by symmetry: `R` commutes
  with `x ⊗ id + μ ⊗ x` and `y ⊗ id + 4 μ ⊗ y` for the raising and the lowering operator `x`, `y`
  of the plane, so `T_{S,1}(ξ)` commutes with `x` and `y`.
* The values on `σ_1^{±2}` (Hopf links) and `σ_1^{±3}` (trefoil knots) on two strings.
* `AkutsuDeguchiOhtsukiAlexanderExample.alexanderTypeOperator_conj`: conjugate braid words have
  the same `T_{S,1}`. For a conjugation by `σ_1^{±1}` this uses that `R` is a polynomial in its
  symmetries, `R = -3/2 + (1/2) (μ ⊗ μ) (Δx Δy - Δy Δx)`, so that it commutes with the operator
  that the braid leaves on the first two strings.

Everything here is a helper for tests; no notion of the library is defined in this file.
-/

namespace AkutsuDeguchiOhtsukiAlexanderExample

open TensorProduct Matrix
open scoped Kronecker
open AkutsuDeguchiOhtsukiJonesExample (W bW bWW elemMat isYangBaxterOperator_iff_toMatrix)
open AkutsuDeguchiOhtsukiFlipExample (muMat twistedMu toMatrix_twistedMu
  toMatrix_lTensor_twistedMu)

/-- The `4 × 4` matrix that sends `e₀ ⊗ e₀` to `a e₀ ⊗ e₀`, `e₀ ⊗ e₁` to
`b e₁ ⊗ e₀ + e e₀ ⊗ e₁`, `e₁ ⊗ e₀` to `c e₀ ⊗ e₁ + d e₁ ⊗ e₀` and `e₁ ⊗ e₁` to `f e₁ ⊗ e₁`. -/
def alexMat (a b c d e f : ℚ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℚ :=
  a • (elemMat 0 0 ⊗ₖ elemMat 0 0) + b • (elemMat 1 0 ⊗ₖ elemMat 0 1) +
    c • (elemMat 0 1 ⊗ₖ elemMat 1 0) + d • (elemMat 1 1 ⊗ₖ elemMat 0 0) +
    e • (elemMat 0 0 ⊗ₖ elemMat 1 1) + f • (elemMat 1 1 ⊗ₖ elemMat 1 1)

/-- The matrix of the Alexander R-matrix at `t = 4`. -/
def rMat : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℚ := alexMat 1 1 4 (-3) 0 (-4)

/-- The matrix of the inverse of the Alexander R-matrix at `t = 4`. -/
def rInvMat : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℚ := alexMat 1 (1 / 4) 1 0 (3 / 4) (-1 / 4)

/-- `rInvMat` is a right inverse of `rMat`. -/
lemma rMat_mul_inv : rMat * rInvMat = 1 := by decide +kernel

/-- `rInvMat` is a left inverse of `rMat`. -/
lemma rInvMat_mul : rInvMat * rMat = 1 := by decide +kernel

/-- The Alexander R-matrix at `t = 4` as an automorphism of `ℚ² ⊗ ℚ²`. -/
noncomputable def alexR : W ⊗[ℚ] W ≃ₗ[ℚ] W ⊗[ℚ] W :=
  Matrix.toLinOfInv bWW bWW rMat_mul_inv rInvMat_mul

/-- The matrix of `R` is `rMat`. -/
lemma toMatrix_alexR : LinearMap.toMatrix bWW bWW alexR.toLinearMap = rMat := by
  rw [show alexR.toLinearMap = toLin bWW bWW rMat from LinearMap.ext fun _ => rfl,
    LinearMap.toMatrix_toLin]

/-- The matrix of `R⁻¹` is `rInvMat`. -/
lemma toMatrix_alexR_symm : LinearMap.toMatrix bWW bWW alexR.symm.toLinearMap = rInvMat := by
  rw [show alexR.symm.toLinearMap = toLin bWW bWW rInvMat from LinearMap.ext fun _ => rfl,
    LinearMap.toMatrix_toLin]

/-- The scalar `a = 2 = t^{1/2}`. -/
def alexA : ℚˣ := Units.mk0 2 (by norm_num)

/-- The scalar `b = 1/2 = t^{-1/2}`. -/
def alexB : ℚˣ := Units.mk0 (1 / 2) (by norm_num)

/-- The Alexander R-matrix at `t = 4` with the enhancement `μ = diag(1, -1)` and the scalars
`a = 2`, `b = 1/2` is an enhanced Yang–Baxter operator on `ℚ²`: `R` satisfies the Yang–Baxter
equation, commutes with `μ ⊗ μ`, and `Sp₂(R (id ⊗ μ)) = id`, `Sp₂(R⁻¹ (id ⊗ μ)) = (1/4) • id`.
The trace of `μ` is `0`. -/
noncomputable def alexanderYB : EnhancedYangBaxterOperator ℚ W where
  R := alexR
  μ := twistedMu
  a := alexA
  b := alexB
  yangBaxter := by
    have h : IsYangBaxterOperator alexR := by
      rw [isYangBaxterOperator_iff_toMatrix, toMatrix_alexR]
      decide +kernel
    exact h
  commute_map_μ := by
    show alexR.toLinearMap * TensorProduct.map twistedMu.toLinearMap twistedMu.toLinearMap =
      TensorProduct.map twistedMu.toLinearMap twistedMu.toLinearMap * alexR.toLinearMap
    apply (LinearMap.toMatrix bWW bWW).injective
    rw [LinearMap.toMatrix_mul, LinearMap.toMatrix_mul, TensorProduct.toMatrix_map,
      toMatrix_alexR, toMatrix_twistedMu]
    decide +kernel
  partialTrace_R := by
    apply (LinearMap.toMatrix bW bW).injective
    ext i i'
    rw [AkutsuDeguchiOhtsukiAgreement.toMatrix_partialTrace bW bW, LinearMap.toMatrix_mul,
      toMatrix_alexR, toMatrix_lTensor_twistedMu, map_smul, LinearMap.toMatrix_one,
      show ((alexA * alexB : ℚˣ) : ℚ) = 1 from by simp [alexA, alexB]]
    fin_cases i <;> fin_cases i' <;> decide +kernel
  partialTrace_R_symm := by
    apply (LinearMap.toMatrix bW bW).injective
    ext i i'
    rw [AkutsuDeguchiOhtsukiAgreement.toMatrix_partialTrace bW bW, LinearMap.toMatrix_mul,
      toMatrix_alexR_symm, toMatrix_lTensor_twistedMu, map_smul, LinearMap.toMatrix_one,
      show ((alexA⁻¹ * alexB : ℚˣ) : ℚ) = 1 / 4 from by simp [alexA, alexB]; norm_num]
    fin_cases i <;> fin_cases i' <;> decide +kernel

/-- The enhancement `μ = diag(1, -1)` has trace `0`: the regime `Sp_1(μ) = 0` of the
Alexander polynomial. -/
theorem trace_μ : LinearMap.trace ℚ W alexanderYB.μ.toLinearMap = 0 := by
  rw [LinearMap.trace_eq_matrix_trace ℚ bW, show alexanderYB.μ = twistedMu from rfl,
    toMatrix_twistedMu]
  decide +kernel

/-- `R` is not an involution: `R ∘ R` sends `e₁ ⊗ e₀` to `13 e₁ ⊗ e₀ - 12 e₀ ⊗ e₁`. -/
theorem alexR_mul_self_ne_one : alexanderYB.R.toLinearMap * alexanderYB.R.toLinearMap ≠ 1 := by
  intro h
  have h1 := congrArg (fun f => LinearMap.toMatrix bWW bWW f (1, 0) (1, 0)) h
  simp only [LinearMap.toMatrix_mul, LinearMap.toMatrix_one] at h1
  rw [show alexanderYB.R = alexR from rfl, toMatrix_alexR, Matrix.one_apply_eq,
    show (rMat * rMat) (1, 0) (1, 0) = 13 by decide +kernel] at h1
  norm_num at h1

/-! ### The symmetry -/

/-- The operator `e₁ ↦ e₀`, `e₀ ↦ 0` of the plane. -/
noncomputable def raise : Module.End ℚ W := toLin bW bW (elemMat 0 1)

/-- The operator `e₀ ↦ e₁`, `e₁ ↦ 0` of the plane. -/
noncomputable def lower : Module.End ℚ W := toLin bW bW (elemMat 1 0)

/-- The matrix of `raise`. -/
lemma toMatrix_raise : LinearMap.toMatrix bW bW raise = elemMat 0 1 :=
  LinearMap.toMatrix_toLin bW bW _

/-- The matrix of `lower`. -/
lemma toMatrix_lower : LinearMap.toMatrix bW bW lower = elemMat 1 0 :=
  LinearMap.toMatrix_toLin bW bW _

/-- `diag(4, -4)` and `diag(1/4, -1/4)` are inverse to each other. -/
lemma fourMu_mul_inv : ((4 : ℚ) • muMat) * ((1 / 4 : ℚ) • muMat) = 1 := by decide +kernel

/-- The automorphism `4 μ = diag(4, -4)` of the plane. -/
noncomputable def fourMu : W ≃ₗ[ℚ] W :=
  Matrix.toLinOfInv bW bW fourMu_mul_inv (by decide +kernel)

/-- The matrix of `4 μ`. -/
lemma toMatrix_fourMu : LinearMap.toMatrix bW bW fourMu.toLinearMap = (4 : ℚ) • muMat := by
  rw [show fourMu.toLinearMap = toLin bW bW ((4 : ℚ) • muMat) from LinearMap.ext fun _ => rfl,
    LinearMap.toMatrix_toLin]

/-- `R` commutes with `x ⊗ id + μ ⊗ x` for the raising operator `x`. -/
lemma commute_alexR_raise : Commute alexR.toLinearMap
    (TensorProduct.map raise (1 : Module.End ℚ W) +
      TensorProduct.map twistedMu.toLinearMap raise) := by
  show _ * _ = _ * _
  apply (LinearMap.toMatrix bWW bWW).injective
  rw [LinearMap.toMatrix_mul, LinearMap.toMatrix_mul, map_add, TensorProduct.toMatrix_map,
    TensorProduct.toMatrix_map, toMatrix_alexR, toMatrix_twistedMu, toMatrix_raise,
    LinearMap.toMatrix_one]
  decide +kernel

/-- `R` commutes with `y ⊗ id + 4 μ ⊗ y` for the lowering operator `y`. -/
lemma commute_alexR_lower : Commute alexR.toLinearMap
    (TensorProduct.map lower (1 : Module.End ℚ W) +
      TensorProduct.map fourMu.toLinearMap lower) := by
  show _ * _ = _ * _
  apply (LinearMap.toMatrix bWW bWW).injective
  rw [LinearMap.toMatrix_mul, LinearMap.toMatrix_mul, map_add, TensorProduct.toMatrix_map,
    TensorProduct.toMatrix_map, toMatrix_alexR, toMatrix_fourMu, toMatrix_lower,
    LinearMap.toMatrix_one]
  decide +kernel

/-- `R` commutes with `4 μ ⊗ 4 μ`. -/
lemma commute_alexR_fourMu : Commute alexR.toLinearMap
    (TensorProduct.map fourMu.toLinearMap fourMu.toLinearMap) := by
  show _ * _ = _ * _
  apply (LinearMap.toMatrix bWW bWW).injective
  rw [LinearMap.toMatrix_mul, LinearMap.toMatrix_mul, TensorProduct.toMatrix_map,
    toMatrix_alexR, toMatrix_fourMu]
  decide +kernel

/-- `R` commutes with `id ⊗ id`. -/
lemma commute_alexR_one : Commute alexR.toLinearMap
    (TensorProduct.map (1 : Module.End ℚ W) (1 : Module.End ℚ W)) := by
  rw [TensorProduct.map_one]
  exact Commute.one_right _

/-- For every braid word, `T_{S,1}(ξ)` commutes with the raising operator. -/
theorem commute_alexanderTypeOperator_raise (n : ℕ) (w : List (Fin n × Bool)) :
    Commute (alexanderYB.alexanderTypeOperator n w) raise := by
  refine AkutsuDeguchiOhtsukiTwistedPrimitive.commute_alexanderTypeOperator_of_twistedPrimitive
    alexanderYB raise 1 twistedMu.toLinearMap twistedMu commute_alexR_raise commute_alexR_one
    alexanderYB.commute_map_μ (one_mul _) (mul_one _) ?_ (Commute.refl _) n w
  apply (LinearMap.toMatrix bW bW).injective
  rw [LinearMap.toMatrix_mul, LinearMap.toMatrix_mul, LinearMap.toMatrix_mul,
    LinearMap.toMatrix_mul, toMatrix_twistedMu, toMatrix_raise]
  decide +kernel

/-- For every braid word, `T_{S,1}(ξ)` commutes with the lowering operator. -/
theorem commute_alexanderTypeOperator_lower (n : ℕ) (w : List (Fin n × Bool)) :
    Commute (alexanderYB.alexanderTypeOperator n w) lower := by
  refine AkutsuDeguchiOhtsukiTwistedPrimitive.commute_alexanderTypeOperator_of_twistedPrimitive
    alexanderYB lower 1 twistedMu.toLinearMap fourMu commute_alexR_lower commute_alexR_one
    commute_alexR_fourMu (one_mul _) (mul_one _) ?_ ?_ n w
  · apply (LinearMap.toMatrix bW bW).injective
    rw [LinearMap.toMatrix_mul, LinearMap.toMatrix_mul, LinearMap.toMatrix_mul,
      LinearMap.toMatrix_mul, toMatrix_twistedMu, toMatrix_fourMu, toMatrix_lower]
    decide +kernel
  · show _ * _ = _ * _
    apply (LinearMap.toMatrix bW bW).injective
    rw [LinearMap.toMatrix_mul, LinearMap.toMatrix_mul,
      show alexanderYB.μ = twistedMu from rfl, toMatrix_twistedMu, toMatrix_fourMu]
    decide +kernel

/-- An endomorphism of the plane that commutes with the raising and the lowering operator is a
scalar. -/
lemma exists_eq_smul_one (T : Module.End ℚ W) (h1 : Commute T raise) (h2 : Commute T lower) :
    ∃ c : ℚ, T = c • 1 := by
  have m1 := congrArg (LinearMap.toMatrix bW bW) h1.eq
  have m2 := congrArg (LinearMap.toMatrix bW bW) h2.eq
  rw [LinearMap.toMatrix_mul, LinearMap.toMatrix_mul, toMatrix_raise] at m1
  rw [LinearMap.toMatrix_mul, LinearMap.toMatrix_mul, toMatrix_lower] at m2
  set M := LinearMap.toMatrix bW bW T with hM
  have e00 := congrFun (congrFun m1 0) 0
  have e01 := congrFun (congrFun m1 0) 1
  have f00 := congrFun (congrFun m2 0) 0
  simp [Matrix.mul_apply, elemMat, Matrix.single_apply] at e00 e01 f00
  refine ⟨M 0 0, (LinearMap.toMatrix bW bW).injective ?_⟩
  rw [← hM, map_smul, LinearMap.toMatrix_one]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> linarith

/-- Scalarity for all braids: for every braid word `ξ` on any number of strings, `T_{S,1}(ξ)` is
a scalar multiple of the identity. -/
theorem exists_alexanderTypeOperator_eq_smul_one (n : ℕ) (w : List (Fin n × Bool)) :
    ∃ c : ℚ, alexanderYB.alexanderTypeOperator n w = c • 1 :=
  exists_eq_smul_one _ (commute_alexanderTypeOperator_raise n w)
    (commute_alexanderTypeOperator_lower n w)

/-! ### Values on two strings -/

/-- The matrix of `T_{S,1}` on a word on two strings whose operator is `E`, read through
`W ⊗ W ≃ W^{⊗2}`: the normalising scalar times the partial trace of the matrix of `E` times
`1 ⊗ diag(1, -1)`. -/
lemma toMatrix_alexanderTypeOperator_two (w : List (Fin 1 × Bool))
    (E : Module.End ℚ (W ⊗[ℚ] W))
    (hE : (QuantumGroup.braidWordHom alexR 2
      (FreeGroup.mk w : FreeGroup (Fin (2 - 1)))).toLinearMap =
        TensorPower.tensorSquareEquiv.conj E) :
    LinearMap.toMatrix bW bW (alexanderYB.alexanderTypeOperator 1 w) =
      ((alexA ^ (-GeometricBraid.wordWrithe w) * alexB ^ (-(((1 : ℕ) : ℤ) + 1)) : ℚˣ) : ℚ) •
        AkutsuDeguchiOhtsukiAgreement.printedOperatorTraceToOne 1
          (Matrix.of fun x y : Fin (1 + 1) → Fin 2 =>
            (LinearMap.toMatrix bWW bWW E * ((1 : Matrix (Fin 2) (Fin 2) ℚ) ⊗ₖ muMat))
              (x 0, x 1) (y 0, y 1)) := by
  have hbraid : (QuantumGroup.braidWordHom alexanderYB.R (1 + 1)
      (FreeGroup.mk w)).toLinearMap = TensorPower.tensorSquareEquiv.conj E := hE
  have hmap : (PiTensorProduct.map fun j : Fin (1 + 1) =>
      if j = 0 then LinearMap.id else alexanderYB.μ.toLinearMap) =
      TensorPower.tensorSquareEquiv.conj (TensorProduct.map LinearMap.id twistedMu.toLinearMap) :=
    AkutsuDeguchiOhtsukiFlipExample.map_id_twistedMu
  rw [EnhancedYangBaxterOperator.alexanderTypeOperator, hbraid, hmap, ← LinearEquiv.conj_comp,
    map_smul, AkutsuDeguchiOhtsukiAgreement.toMatrix_partialTraceToOne]
  erw [AkutsuDeguchiOhtsukiFlipExample.toMatrix_tensorSquareEquiv_conj']
  rw [LinearMap.toMatrix_comp bWW bWW bWW, TensorProduct.toMatrix_map, LinearMap.toMatrix_id,
    toMatrix_twistedMu]
  rfl

/-- The operator of the word `σ_1^k` on two strings is `R^k`. -/
lemma braidWordHom_pow (w : List (Fin 1 × Bool)) (k : ℕ)
    (hw : (FreeGroup.mk w : FreeGroup (Fin (2 - 1))) = FreeGroup.of 0 ^ k) :
    (QuantumGroup.braidWordHom alexR 2
      (FreeGroup.mk w : FreeGroup (Fin (2 - 1)))).toLinearMap =
        TensorPower.tensorSquareEquiv.conj (alexR.toLinearMap ^ k) := by
  rw [hw, map_pow, QuantumSlTwoNatBraiding.braidWordHom_two, QuantumSlTwoNatBraiding.conj_pow]

/-- The operator of the word `σ_1^{-k}` on two strings is `R^{-k}`. -/
lemma braidWordHom_inv_pow (w : List (Fin 1 × Bool)) (k : ℕ)
    (hw : (FreeGroup.mk w : FreeGroup (Fin (2 - 1))) = (FreeGroup.of 0)⁻¹ ^ k) :
    (QuantumGroup.braidWordHom alexR 2
      (FreeGroup.mk w : FreeGroup (Fin (2 - 1)))).toLinearMap =
        TensorPower.tensorSquareEquiv.conj (alexR.symm.toLinearMap ^ k) := by
  rw [hw, map_pow, map_inv, QuantumSlTwoNatBraiding.braidWordHom_two,
    show (TensorPower.tensorSquareEquiv.symm ≪≫ₗ alexR ≪≫ₗ TensorPower.tensorSquareEquiv :
        ⨂[ℚ]^2 W ≃ₗ[ℚ] ⨂[ℚ]^2 W)⁻¹ =
      TensorPower.tensorSquareEquiv.symm ≪≫ₗ alexR.symm ≪≫ₗ TensorPower.tensorSquareEquiv from rfl,
    QuantumSlTwoNatBraiding.conj_pow]

/-- The braid `σ_1²` on two strings, whose closure is the Hopf link with linking number `1`:
`T_{S,1} = -3 • id`, and `-3/2 = -(t^{1/2} - t^{-1/2})` at `t = 4` after division by the value
`2` of the unknot. -/
theorem alexanderTypeOperator_hopf :
    alexanderYB.alexanderTypeOperator 1 [(0, true), (0, true)] = (-3 : ℚ) • 1 := by
  apply (LinearMap.toMatrix bW bW).injective
  rw [toMatrix_alexanderTypeOperator_two _ _
      (braidWordHom_pow [(0, true), (0, true)] 2 (by rw [pow_two]; rfl)),
    pow_two, LinearMap.toMatrix_mul, toMatrix_alexR, map_smul, LinearMap.toMatrix_one,
    show ((alexA ^ (-GeometricBraid.wordWrithe ([(0, true), (0, true)] : List (Fin 1 × Bool))) *
      alexB ^ (-(((1 : ℕ) : ℤ) + 1)) : ℚˣ) : ℚ) = 1 from by
        simp [GeometricBraid.wordWrithe, alexA, alexB]]
  ext i i'
  fin_cases i <;> fin_cases i' <;> decide +kernel

/-- The braid `σ_1⁻²` on two strings, whose closure is the Hopf link with linking number `-1`:
`T_{S,1} = 3 • id`, the opposite of the scalar of `σ_1²`: the orientation convention of the
crossings is seen. -/
theorem alexanderTypeOperator_hopf_inv :
    alexanderYB.alexanderTypeOperator 1 [(0, false), (0, false)] = (3 : ℚ) • 1 := by
  apply (LinearMap.toMatrix bW bW).injective
  rw [toMatrix_alexanderTypeOperator_two _ _
      (braidWordHom_inv_pow [(0, false), (0, false)] 2 (by rw [pow_two]; rfl)),
    pow_two, LinearMap.toMatrix_mul, toMatrix_alexR_symm, map_smul, LinearMap.toMatrix_one,
    show ((alexA ^ (-GeometricBraid.wordWrithe
      ([(0, false), (0, false)] : List (Fin 1 × Bool))) *
      alexB ^ (-(((1 : ℕ) : ℤ) + 1)) : ℚˣ) : ℚ) = 16 from by
        simp [GeometricBraid.wordWrithe, alexA, alexB]; norm_num]
  ext i i'
  fin_cases i <;> fin_cases i' <;> decide +kernel

/-- The braid `σ_1³` on two strings, whose closure is a trefoil knot: `T_{S,1} = (13/2) • id`,
and `13/4 = t - 1 + t⁻¹` at `t = 4`, the Alexander polynomial of the trefoil, after division by
the value `2` of the unknot. -/
theorem alexanderTypeOperator_trefoil :
    alexanderYB.alexanderTypeOperator 1 [(0, true), (0, true), (0, true)] =
      (13 / 2 : ℚ) • 1 := by
  apply (LinearMap.toMatrix bW bW).injective
  rw [toMatrix_alexanderTypeOperator_two _ _
      (braidWordHom_pow [(0, true), (0, true), (0, true)] 3 (by rw [pow_succ, pow_two]; rfl)),
    pow_succ, pow_two, LinearMap.toMatrix_mul, LinearMap.toMatrix_mul, toMatrix_alexR, map_smul,
    LinearMap.toMatrix_one,
    show ((alexA ^ (-GeometricBraid.wordWrithe
      ([(0, true), (0, true), (0, true)] : List (Fin 1 × Bool))) *
      alexB ^ (-(((1 : ℕ) : ℤ) + 1)) : ℚˣ) : ℚ) = 1 / 2 from by
        simp [GeometricBraid.wordWrithe, alexA, alexB]; norm_num]
  ext i i'
  fin_cases i <;> fin_cases i' <;> decide +kernel

/-- The braid `σ_1⁻³` on two strings, whose closure is the mirror image of the trefoil of
`σ_1³`: `T_{S,1} = (13/2) • id` again, as the Alexander polynomial does not tell a knot from its
mirror image. -/
theorem alexanderTypeOperator_mirrorTrefoil :
    alexanderYB.alexanderTypeOperator 1 [(0, false), (0, false), (0, false)] =
      (13 / 2 : ℚ) • 1 := by
  apply (LinearMap.toMatrix bW bW).injective
  rw [toMatrix_alexanderTypeOperator_two _ _
      (braidWordHom_inv_pow [(0, false), (0, false), (0, false)] 3
        (by rw [pow_succ, pow_two]; rfl)),
    pow_succ, pow_two, LinearMap.toMatrix_mul, LinearMap.toMatrix_mul, toMatrix_alexR_symm,
    map_smul, LinearMap.toMatrix_one,
    show ((alexA ^ (-GeometricBraid.wordWrithe
      ([(0, false), (0, false), (0, false)] : List (Fin 1 × Bool))) *
      alexB ^ (-(((1 : ℕ) : ℤ) + 1)) : ℚˣ) : ℚ) = 32 from by
        simp [GeometricBraid.wordWrithe, alexA, alexB]; norm_num]
  ext i i'
  fin_cases i <;> fin_cases i' <;> decide +kernel

/-! ### Conjugation -/

/-- `R` is a polynomial in its symmetries: `R = -3/2 + (1/2) (μ ⊗ μ) (Δx Δy - Δy Δx)` for
`Δx = x ⊗ id + μ ⊗ x` and `Δy = y ⊗ id + 4 μ ⊗ y`. -/
lemma alexR_eq : alexR.toLinearMap = (-3 / 2 : ℚ) • (1 : Module.End ℚ (W ⊗[ℚ] W)) +
    (1 / 2 : ℚ) • (TensorProduct.map twistedMu.toLinearMap twistedMu.toLinearMap *
      ((TensorProduct.map raise (1 : Module.End ℚ W) +
          TensorProduct.map twistedMu.toLinearMap raise) *
        (TensorProduct.map lower (1 : Module.End ℚ W) +
          TensorProduct.map fourMu.toLinearMap lower))) +
    (-1 / 2 : ℚ) • (TensorProduct.map twistedMu.toLinearMap twistedMu.toLinearMap *
      ((TensorProduct.map lower (1 : Module.End ℚ W) +
          TensorProduct.map fourMu.toLinearMap lower) *
        (TensorProduct.map raise (1 : Module.End ℚ W) +
          TensorProduct.map twistedMu.toLinearMap raise))) := by
  apply (LinearMap.toMatrix bWW bWW).injective
  simp only [map_add, map_smul, LinearMap.toMatrix_mul, TensorProduct.toMatrix_map,
    LinearMap.toMatrix_one, toMatrix_alexR, toMatrix_twistedMu, toMatrix_raise, toMatrix_lower,
    toMatrix_fourMu]
  decide +kernel

/-- An endomorphism of `W ⊗ W` that commutes with the symmetries `Δx`, `Δy` and `μ ⊗ μ`
commutes with `R`. -/
lemma commute_alexR_of_commute (Y : Module.End ℚ (W ⊗[ℚ] W))
    (hx : Commute Y (TensorProduct.map raise (1 : Module.End ℚ W) +
      TensorProduct.map twistedMu.toLinearMap raise))
    (hy : Commute Y (TensorProduct.map lower (1 : Module.End ℚ W) +
      TensorProduct.map fourMu.toLinearMap lower))
    (hm : Commute Y (TensorProduct.map twistedMu.toLinearMap twistedMu.toLinearMap)) :
    Commute Y alexR.toLinearMap := by
  rw [alexR_eq]
  exact (((Commute.one_right Y).smul_right _).add_right
    ((hm.mul_right (hx.mul_right hy)).smul_right _)).add_right
    ((hm.mul_right (hy.mul_right hx)).smul_right _)

/-- The operator on the first two strands commutes with the operator of `σ_1^{±1}`: for every
braid word `ξ` on `m + 2` strands, `Sp_3 ⋯ Sp_{m+2}(b_R(ξ) (id ⊗ id ⊗ μ^{⊗m}))` commutes with the
symmetries `Δx`, `Δy` and `μ ⊗ μ`, so it commutes with `R`. -/
theorem commute_partialTraceToTwo_alexR (m : ℕ) (w : List (Fin (m + 1) × Bool)) (ε : Bool) :
    Commute
      (AkutsuDeguchiOhtsukiConjugation.partialTraceToTwo m
        ((QuantumGroup.braidWordHom alexanderYB.R (m + 2) (FreeGroup.mk w)).toLinearMap *
          PiTensorProduct.map fun j : Fin (m + 2) =>
            if (j : ℕ) < 2 then LinearMap.id else alexanderYB.μ.toLinearMap))
      (QuantumGroup.braidWordHom alexanderYB.R 2
        (FreeGroup.mk ([(0, ε)] : List (Fin 1 × Bool)))).toLinearMap := by
  set Y := AkutsuDeguchiOhtsukiConjugation.partialTraceToTwo m
    ((QuantumGroup.braidWordHom alexanderYB.R (m + 2) (FreeGroup.mk w)).toLinearMap *
      PiTensorProduct.map fun j : Fin (m + 2) =>
        if (j : ℕ) < 2 then LinearMap.id else alexanderYB.μ.toLinearMap) with hY
  have h3x : twistedMu.toLinearMap * twistedMu.toLinearMap * raise =
      raise * twistedMu.toLinearMap * twistedMu.toLinearMap := by
    apply (LinearMap.toMatrix bW bW).injective
    rw [LinearMap.toMatrix_mul, LinearMap.toMatrix_mul, LinearMap.toMatrix_mul,
      LinearMap.toMatrix_mul, toMatrix_twistedMu, toMatrix_raise]
    decide +kernel
  have h3y : fourMu.toLinearMap * twistedMu.toLinearMap * lower =
      lower * twistedMu.toLinearMap * fourMu.toLinearMap := by
    apply (LinearMap.toMatrix bW bW).injective
    rw [LinearMap.toMatrix_mul, LinearMap.toMatrix_mul, LinearMap.toMatrix_mul,
      LinearMap.toMatrix_mul, toMatrix_twistedMu, toMatrix_fourMu, toMatrix_lower]
    decide +kernel
  have hmu4 : Commute alexanderYB.μ.toLinearMap fourMu.toLinearMap := by
    show _ * _ = _ * _
    apply (LinearMap.toMatrix bW bW).injective
    rw [LinearMap.toMatrix_mul, LinearMap.toMatrix_mul,
      show alexanderYB.μ = twistedMu from rfl, toMatrix_twistedMu, toMatrix_fourMu]
    decide +kernel
  have hxm : Commute Y (AkutsuDeguchiOhtsukiTwistedPrimitive.siteSum twistedMu.toLinearMap
        raise 1 2) ∧
      Commute Y (PiTensorProduct.map fun _ : Fin 2 => twistedMu.toLinearMap) :=
    AkutsuDeguchiOhtsukiConjugation.commute_partialTraceToTwo_siteSum raise 1
    twistedMu.toLinearMap alexanderYB.μ.toLinearMap twistedMu (one_mul _) (mul_one _) h3x
    (Commute.refl _) m _
    (AkutsuDeguchiOhtsukiTwistedPrimitive.commute_braidWordHom_siteSum alexR
      twistedMu.toLinearMap raise 1 commute_alexR_raise commute_alexR_one
      alexanderYB.commute_map_μ (m + 2) (FreeGroup.mk w))
    (AkutsuDeguchiOhtsukiFlipExample.commute_braidWordHom alexR twistedMu
      alexanderYB.commute_map_μ (m + 2) (FreeGroup.mk w))
  have hyl : Commute Y (AkutsuDeguchiOhtsukiTwistedPrimitive.siteSum fourMu.toLinearMap
        lower 1 2) ∧
      Commute Y (PiTensorProduct.map fun _ : Fin 2 => fourMu.toLinearMap) :=
    AkutsuDeguchiOhtsukiConjugation.commute_partialTraceToTwo_siteSum lower 1
    twistedMu.toLinearMap alexanderYB.μ.toLinearMap fourMu (one_mul _) (mul_one _) h3y hmu4 m _
    (AkutsuDeguchiOhtsukiTwistedPrimitive.commute_braidWordHom_siteSum alexR
      fourMu.toLinearMap lower 1 commute_alexR_lower commute_alexR_one
      commute_alexR_fourMu (m + 2) (FreeGroup.mk w))
    (AkutsuDeguchiOhtsukiFlipExample.commute_braidWordHom alexR fourMu
      commute_alexR_fourMu (m + 2) (FreeGroup.mk w))
  obtain ⟨hx, hm⟩ := hxm
  obtain ⟨hy, -⟩ := hyl
  rw [AkutsuDeguchiOhtsukiConjugation.siteSum_two] at hx hy
  rw [AkutsuDeguchiOhtsukiConjugation.map_two] at hm
  have hYc : Y = TensorPower.tensorSquareEquiv.conj (TensorPower.tensorSquareEquiv.symm.conj Y) :=
    (LinearEquiv.conj_conj_symm _ _).symm
  have hR : Commute Y (TensorPower.tensorSquareEquiv.conj alexR.toLinearMap) := by
    rw [hYc] at hx hy hm ⊢
    refine AkutsuDeguchiOhtsukiTwistedPrimitive.commute_conj _ (commute_alexR_of_commute _ ?_ ?_ ?_)
    · have h := AkutsuDeguchiOhtsukiTwistedPrimitive.commute_conj
        (TensorPower.tensorSquareEquiv (F := ℚ) (W := W)).symm hx
      rwa [LinearEquiv.conj_symm_conj, LinearEquiv.conj_symm_conj] at h
    · have h := AkutsuDeguchiOhtsukiTwistedPrimitive.commute_conj
        (TensorPower.tensorSquareEquiv (F := ℚ) (W := W)).symm hy
      rwa [LinearEquiv.conj_symm_conj, LinearEquiv.conj_symm_conj] at h
    · have h := AkutsuDeguchiOhtsukiTwistedPrimitive.commute_conj
        (TensorPower.tensorSquareEquiv (F := ℚ) (W := W)).symm hm
      rwa [LinearEquiv.conj_symm_conj, LinearEquiv.conj_symm_conj] at h
  have htrue : Commute Y (QuantumGroup.braidWordHom alexanderYB.R 2
      (FreeGroup.mk ([(0, true)] : List (Fin 1 × Bool)))).toLinearMap := by
    have h := OpenStrand.braidWordHom_two_mk_true alexR
    rw [show (QuantumGroup.braidWordHom alexanderYB.R 2
      (FreeGroup.mk ([(0, true)] : List (Fin 1 × Bool)))).toLinearMap =
        TensorPower.tensorSquareEquiv.conj alexR.toLinearMap from h]
    exact hR
  cases ε with
  | true => exact htrue
  | false =>
    have hinv : (FreeGroup.mk ([(0, false)] : List (Fin 1 × Bool))) =
        (FreeGroup.mk ([(0, true)] : List (Fin 1 × Bool)))⁻¹ := rfl
    rw [hinv, map_inv]
    exact (TuraevBraid.commute_symm_toLinearMap htrue.symm).symm

/-- Conjugation by a letter: for every braid word `ξ` on any number of strings and every letter
`σ_i^{±1}`, the words `σ_i^{±1} ξ σ_i^{∓1}` and `ξ` have the same `T_{S,1}`. -/
theorem alexanderTypeOperator_conj_letter :
    ∀ (n : ℕ) (a : Fin n × Bool) (w : List (Fin n × Bool)),
      alexanderYB.alexanderTypeOperator n ([a] ++ w ++ FreeGroup.invRev [a]) =
        alexanderYB.alexanderTypeOperator n w
  | 0, a, _ => a.1.elim0
  | m + 1, (i, ε), w => by
    refine Fin.cases ?_ (fun j => ?_) i
    · exact AkutsuDeguchiOhtsukiConjugation.alexanderTypeOperator_conj_zero alexanderYB m ε w
        (commute_partialTraceToTwo_alexR m w ε)
    · exact AkutsuDeguchiOhtsukiConjugation.alexanderTypeOperator_conj_succ alexanderYB m
        [(j, ε)] w

/-- Conjugation invariance: for all braid words `η` and `ξ` on the same number of strings, the
words `η ξ η⁻¹` and `ξ` have the same `T_{S,1}`. The closures are the same link, cut open on
another string. -/
theorem alexanderTypeOperator_conj (n : ℕ) (u w : List (Fin n × Bool)) :
    alexanderYB.alexanderTypeOperator n (u ++ w ++ FreeGroup.invRev u) =
      alexanderYB.alexanderTypeOperator n w := by
  induction u generalizing w with
  | nil => simp [FreeGroup.invRev]
  | cons a u ih =>
    have h : a :: u ++ w ++ FreeGroup.invRev (a :: u) =
        [a] ++ (u ++ w ++ FreeGroup.invRev u) ++ FreeGroup.invRev [a] := by
      simp [FreeGroup.invRev]
    rw [h, alexanderTypeOperator_conj_letter, ih]

end AkutsuDeguchiOhtsukiAlexanderExample
