import Canon.RepresentationTheory.QuantumGroup.AkutsuDeguchiOhtsuki.Widening.Agreement
import Canon.RepresentationTheory.QuantumGroup.AkutsuDeguchiOhtsuki.Widening.ExampleJonesRMatrix
import Canon.Models.QuantumSlTwoNatBraiding
import Canon.Models.TuraevBraid.Stabilization
import Canon.RepresentationTheory.QuantumGroup.TuraevInvariant.Artin

namespace AkutsuDeguchiOhtsukiFlipExample

open TensorProduct Matrix
open scoped Kronecker
open AkutsuDeguchiOhtsukiJonesExample (W bW bWW elemMat oneMat twoMat
  isYangBaxterOperator_iff_toMatrix)

/-- The `4 × 4` matrix of the twisted signed flip: `1` on `e₀ ⊗ e₀`, `-1` on `e₁ ⊗ e₁`, the entry
`x` sending `e₀ ⊗ e₁` to `e₁ ⊗ e₀` and the entry `y` sending `e₁ ⊗ e₀` to `e₀ ⊗ e₁`. -/
def twistMat (x y : ℚ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℚ :=
  elemMat 0 0 ⊗ₖ elemMat 0 0 - elemMat 1 1 ⊗ₖ elemMat 1 1 + x • (elemMat 1 0 ⊗ₖ elemMat 0 1) +
    y • (elemMat 0 1 ⊗ₖ elemMat 1 0)

/-- The matrix `diag(1, -1)` of the enhancement. -/
def muMat : Matrix (Fin 2) (Fin 2) ℚ := elemMat 0 0 - elemMat 1 1

/-- `twistMat 1 (1/2)` is a right inverse of `twistMat 2 1`. -/
lemma twistMat_mul_inv : twistMat 2 1 * twistMat 1 (1 / 2) = 1 := by decide +kernel

/-- `twistMat 1 (1/2)` is a left inverse of `twistMat 2 1`. -/
lemma twistMat_inv_mul : twistMat 1 (1 / 2) * twistMat 2 1 = 1 := by decide +kernel

/-- `diag(1, -1)` is its own inverse. -/
lemma muMat_mul_self : muMat * muMat = 1 := by decide +kernel

/-- The twisted signed flip `R` as an automorphism of `ℚ² ⊗ ℚ²`. -/
noncomputable def twistedR : W ⊗[ℚ] W ≃ₗ[ℚ] W ⊗[ℚ] W :=
  Matrix.toLinOfInv bWW bWW twistMat_mul_inv twistMat_inv_mul

/-- The enhancement `μ = diag(1, -1)` as an automorphism of `ℚ²`. -/
noncomputable def twistedMu : W ≃ₗ[ℚ] W :=
  Matrix.toLinOfInv bW bW muMat_mul_self muMat_mul_self

/-- The matrix of `R` is `twistMat 2 1`. -/
lemma toMatrix_twistedR :
    LinearMap.toMatrix bWW bWW twistedR.toLinearMap = twistMat 2 1 := by
  rw [show twistedR.toLinearMap = toLin bWW bWW (twistMat 2 1) from LinearMap.ext fun _ => rfl,
    LinearMap.toMatrix_toLin]

/-- The matrix of `R⁻¹` is `twistMat 1 (1/2)`. -/
lemma toMatrix_twistedR_symm :
    LinearMap.toMatrix bWW bWW twistedR.symm.toLinearMap = twistMat 1 (1 / 2) := by
  rw [show twistedR.symm.toLinearMap = toLin bWW bWW (twistMat 1 (1 / 2)) from
    LinearMap.ext fun _ => rfl, LinearMap.toMatrix_toLin]

/-- The matrix of `μ` is `diag(1, -1)`. -/
lemma toMatrix_twistedMu : LinearMap.toMatrix bW bW twistedMu.toLinearMap = muMat := by
  rw [show twistedMu.toLinearMap = toLin bW bW muMat from LinearMap.ext fun _ => rfl,
    LinearMap.toMatrix_toLin]

/-- The matrix of `id ⊗ μ` on `ℚ² ⊗ ℚ²` is `1 ⊗ diag(1, -1)`. -/
lemma toMatrix_lTensor_twistedMu :
    LinearMap.toMatrix bWW bWW (twistedMu.toLinearMap.lTensor W) = 1 ⊗ₖ muMat := by
  rw [LinearMap.lTensor, TensorProduct.toMatrix_map, LinearMap.toMatrix_id, toMatrix_twistedMu]

/-- The twisted signed flip with the enhancement `diag(1, -1)` and `a = b = 1` is an enhanced
Yang–Baxter operator on `ℚ²`: `R` satisfies the Yang–Baxter equation, commutes with `μ ⊗ μ`, and
`Tr₂(R (id ⊗ μ)) = Tr₂(R⁻¹ (id ⊗ μ)) = id`.
Catalogue: qt-def-enhanced-yang-baxter-operator. -/
noncomputable def twistedFlipYB : EnhancedYangBaxterOperator ℚ W where
  R := twistedR
  μ := twistedMu
  a := 1
  b := 1
  yangBaxter := by
    have h : IsYangBaxterOperator twistedR := by
      rw [isYangBaxterOperator_iff_toMatrix, toMatrix_twistedR]
      decide +kernel
    exact h
  commute_map_μ := by
    show twistedR.toLinearMap * TensorProduct.map twistedMu.toLinearMap twistedMu.toLinearMap =
      TensorProduct.map twistedMu.toLinearMap twistedMu.toLinearMap * twistedR.toLinearMap
    apply (LinearMap.toMatrix bWW bWW).injective
    rw [LinearMap.toMatrix_mul, LinearMap.toMatrix_mul, TensorProduct.toMatrix_map,
      toMatrix_twistedR, toMatrix_twistedMu]
    decide +kernel
  partialTrace_R := by
    apply (LinearMap.toMatrix bW bW).injective
    ext i i'
    rw [AkutsuDeguchiOhtsukiAgreement.toMatrix_partialTrace bW bW, LinearMap.toMatrix_mul,
      toMatrix_twistedR, toMatrix_lTensor_twistedMu]
    simp only [mul_one, Units.val_one, one_smul, LinearMap.toMatrix_one]
    fin_cases i <;> fin_cases i' <;> decide +kernel
  partialTrace_R_symm := by
    apply (LinearMap.toMatrix bW bW).injective
    ext i i'
    rw [AkutsuDeguchiOhtsukiAgreement.toMatrix_partialTrace bW bW, LinearMap.toMatrix_mul,
      toMatrix_twistedR_symm, toMatrix_lTensor_twistedMu]
    simp only [inv_one, mul_one, Units.val_one, one_smul, LinearMap.toMatrix_one]
    fin_cases i <;> fin_cases i' <;> decide +kernel

/-- `R` is not a scalar: it sends `e₀ ⊗ e₁` to `2 e₁ ⊗ e₀`, so no `c` has `R = c · id`.
Catalogue: qt-def-enhanced-yang-baxter-operator. -/
theorem twistedR_ne_smul_one (c : ℚ) : twistedFlipYB.R.toLinearMap ≠ c • 1 := by
  intro h
  have h1 := congrArg (fun f => LinearMap.toMatrix bWW bWW f (1, 0) (0, 1)) h
  simp only [map_smul, LinearMap.toMatrix_one, Matrix.smul_apply] at h1
  rw [show twistedFlipYB.R = twistedR from rfl, toMatrix_twistedR,
    Matrix.one_apply_ne (by decide), smul_zero,
    show twistMat 2 1 (1, 0) (0, 1) = 2 by decide +kernel] at h1
  norm_num at h1

/-- The enhancement `μ = diag(1, -1)` has trace `0`.
Catalogue: qt-def-enhanced-yang-baxter-operator. -/
theorem trace_twistedMu : LinearMap.trace ℚ W twistedFlipYB.μ.toLinearMap = 0 := by
  rw [LinearMap.trace_eq_matrix_trace ℚ bW, show twistedFlipYB.μ = twistedMu from rfl,
    toMatrix_twistedMu]
  decide +kernel

/-- On two strands, the map `id ⊗ μ` of `W^{⊗2}` (identity on the first factor) is `id ⊗ μ` on
`W ⊗ W`, read through `W ⊗ W ≃ W^{⊗2}`. -/
lemma map_id_twistedMu :
    (PiTensorProduct.map fun j : Fin 2 => if j = 0 then LinearMap.id else twistedMu.toLinearMap) =
      TensorPower.tensorSquareEquiv.conj
        (TensorProduct.map LinearMap.id twistedMu.toLinearMap) := by
  refine PiTensorProduct.ext (MultilinearMap.ext fun g => ?_)
  have hg : PiTensorProduct.tprod ℚ g = TensorPower.tensorSquareEquiv (g 0 ⊗ₜ[ℚ] g 1) := by
    rw [QuantumSlTwoNatBraiding.tensorSquareEquiv_tmul]; congr 1; funext i; fin_cases i <;> rfl
  rw [LinearMap.compMultilinearMap_apply, LinearMap.compMultilinearMap_apply, hg,
    LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply, TensorProduct.map_tmul,
    QuantumSlTwoNatBraiding.tensorSquareEquiv_tmul, QuantumSlTwoNatBraiding.tensorSquareEquiv_tmul,
    PiTensorProduct.map_tprod]
  congr 1; funext i; fin_cases i <;> rfl

/-- The identification `W ⊗ W ≃ W^{⊗2}` carries `e_{x 0} ⊗ e_{x 1}` to the product basis vector
`e_x` of `W^{⊗2}`. -/
lemma tensorSquareEquiv_symm_basis (x : Fin 2 → Fin 2) :
    TensorPower.tensorSquareEquiv.symm (AkutsuDeguchiOhtsukiAgreement.tensorPowerBasis bW 2 x) =
      bWW (finTwoArrowEquiv (Fin 2) x) := by
  rw [LinearEquiv.symm_apply_eq, Module.Basis.tensorProduct_apply',
    QuantumSlTwoNatBraiding.tensorSquareEquiv_tmul, Basis.piTensorProduct_apply]
  congr 1; funext i; fin_cases i <;> rfl

/-- The entries of `g` carried to `W^{⊗2}` are the entries of `g` in the basis `e_i ⊗ e_j`. -/
lemma toMatrix_tensorSquareEquiv_conj (g : Module.End ℚ (W ⊗[ℚ] W))
    (x y : Fin (1 + 1) → Fin 2) :
    LinearMap.toMatrix (AkutsuDeguchiOhtsukiAgreement.tensorPowerBasis bW (1 + 1))
        (AkutsuDeguchiOhtsukiAgreement.tensorPowerBasis bW (1 + 1))
        (TensorPower.tensorSquareEquiv.conj g) x y =
      LinearMap.toMatrix bWW bWW g (x 0, x 1) (y 0, y 1) := by
  have h := AkutsuDeguchiOhtsukiAgreement.toMatrix_symm_conj
    (AkutsuDeguchiOhtsukiAgreement.tensorPowerBasis bW 2) bWW TensorPower.tensorSquareEquiv.symm
    (finTwoArrowEquiv (Fin 2)) tensorSquareEquiv_symm_basis g x y
  rw [LinearEquiv.symm_symm] at h
  exact h

/-- The matrix of `g` carried to `W^{⊗2}`, in the product basis, read off the matrix of `g` in the
basis `e_i ⊗ e_j`. -/
lemma toMatrix_tensorSquareEquiv_conj' (g : Module.End ℚ (W ⊗[ℚ] W)) :
    LinearMap.toMatrix (AkutsuDeguchiOhtsukiAgreement.tensorPowerBasis bW (1 + 1))
        (AkutsuDeguchiOhtsukiAgreement.tensorPowerBasis bW (1 + 1))
        (TensorPower.tensorSquareEquiv.conj g) =
      Matrix.of fun x y : Fin (1 + 1) → Fin 2 =>
        LinearMap.toMatrix bWW bWW g (x 0, x 1) (y 0, y 1) := by
  ext x y
  exact toMatrix_tensorSquareEquiv_conj g x y

/-- On the `2`-braid word `σ₁²` (first strand open, second closed with `μ`), `T_{S,1} = -μ`,
that is `diag(-1, 1)`: the entry at `e₀` is `1 + (-1) · 2 · 1 = -1`, the entry at `e₁` is
`2 · 1 + (-1) · 1 = 1`.
Catalogue: qt-con-alexander-type-invariant-t-s-1-from-an-enhanced-yang-baxter. -/
theorem alexanderTypeOperator_sq :
    twistedFlipYB.alexanderTypeOperator 1 [(0, true), (0, true)] =
      -twistedFlipYB.μ.toLinearMap := by
  have hw : (FreeGroup.mk [((0 : Fin (2 - 1)), true), (0, true)]) = FreeGroup.of 0 ^ 2 := by
    rw [pow_two]; rfl
  have hbraid : (QuantumGroup.braidWordHom twistedFlipYB.R (1 + 1)
      (FreeGroup.mk ([(0, true), (0, true)] : List (Fin 1 × Bool)))).toLinearMap =
      TensorPower.tensorSquareEquiv.conj (twistedR.toLinearMap ^ 2) := by
    show (QuantumGroup.braidWordHom twistedR 2
      (FreeGroup.mk [((0 : Fin (2 - 1)), true), (0, true)])).toLinearMap = _
    rw [hw, map_pow, QuantumSlTwoNatBraiding.braidWordHom_two,
      QuantumSlTwoNatBraiding.conj_pow]
  have hmap : (PiTensorProduct.map fun j : Fin (1 + 1) =>
      if j = 0 then LinearMap.id else twistedFlipYB.μ.toLinearMap) =
      TensorPower.tensorSquareEquiv.conj (TensorProduct.map LinearMap.id twistedMu.toLinearMap) :=
    map_id_twistedMu
  have ha : twistedFlipYB.a = 1 := rfl
  have hb : twistedFlipYB.b = 1 := rfl
  have hμ : twistedFlipYB.μ = twistedMu := rfl
  apply (LinearMap.toMatrix bW bW).injective
  rw [EnhancedYangBaxterOperator.alexanderTypeOperator, hbraid, hmap, ← LinearEquiv.conj_comp,
    ha, hb, one_zpow, one_zpow, mul_one, Units.val_one, one_smul,
    AkutsuDeguchiOhtsukiAgreement.toMatrix_partialTraceToOne, map_neg, hμ, toMatrix_twistedMu]
  erw [toMatrix_tensorSquareEquiv_conj']
  rw [LinearMap.toMatrix_comp bWW bWW bWW, pow_two, LinearMap.toMatrix_mul, toMatrix_twistedR,
    TensorProduct.toMatrix_map, LinearMap.toMatrix_id, toMatrix_twistedMu]
  ext i i'
  fin_cases i <;> fin_cases i' <;> decide +kernel

/-- The twisted signed flip is not of Alexander type: at the `2`-braid word `σ₁²` the operator
`T_{S,1} = diag(-1, 1)` is no scalar multiple of the identity.
Catalogue: qt-con-alexander-type-invariant-t-s-1-from-an-enhanced-yang-baxter. -/
theorem not_isAlexanderType_twistedFlipYB : ¬ twistedFlipYB.IsAlexanderType := by
  intro h
  obtain ⟨c, hc, -⟩ := h 1 [(0, true), (0, true)]
  rw [alexanderTypeOperator_sq] at hc
  have hM := congrArg (LinearMap.toMatrix bW bW) hc
  rw [map_neg, show twistedFlipYB.μ = twistedMu from rfl, toMatrix_twistedMu, map_smul,
    LinearMap.toMatrix_one] at hM
  have h0 := congrFun (congrFun hM 0) 0
  have h1 := congrFun (congrFun hM 1) 1
  have e0 : (-muMat) 0 0 = -1 := by decide +kernel
  have e1 : (-muMat) 1 1 = 1 := by decide +kernel
  rw [e0, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h0
  rw [e1, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h1
  linarith

section Flip

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- Conjugating the traced factor leaves the partial trace unchanged:
`Tr₂((id ⊗ g) X (id ⊗ g⁻¹)) = Tr₂(X)`. -/
lemma partialTrace_lTensor_conj {A : Type*} [AddCommGroup A] [Module K A] [FiniteDimensional K A]
    (g : V ≃ₗ[K] V) (X : Module.End K (A ⊗[K] V)) :
    LinearMap.partialTrace K A V (g.toLinearMap.lTensor A * X * g.symm.toLinearMap.lTensor A) =
      LinearMap.partialTrace K A V X := by
  induction X using TuraevBraid.end_tensor_induction with
  | h0 => simp
  | hadd x y hx hy => simp only [mul_add, add_mul, map_add, hx, hy]
  | hmap f h =>
    rw [Module.End.mul_eq_comp, Module.End.mul_eq_comp, LinearMap.lTensor_comp_map,
      LinearMap.map_comp_lTensor, TuraevBraid.partialTrace_map, TuraevBraid.partialTrace_map,
      ← LinearEquiv.conj_apply, LinearMap.trace_conj']

/-- If `X` on `A ⊗ V` commutes with `F ⊗ g`, `g` invertible, then its partial trace over `V`
commutes with `F`. -/
lemma commute_partialTrace {A : Type*} [AddCommGroup A] [Module K A] [FiniteDimensional K A]
    (F : Module.End K A) (g : V ≃ₗ[K] V) (X : Module.End K (A ⊗[K] V))
    (hX : Commute X (TensorProduct.map F g.toLinearMap)) :
    Commute (LinearMap.partialTrace K A V X) F := by
  have hsplit : F.rTensor V =
      TensorProduct.map F g.toLinearMap * g.symm.toLinearMap.lTensor A := by
    rw [Module.End.mul_eq_comp, LinearMap.map_comp_lTensor, LinearEquiv.comp_coe,
      LinearEquiv.symm_trans_self, LinearEquiv.refl_toLinearMap]
    rfl
  have hmap : TensorProduct.map F g.toLinearMap = F.rTensor V * g.toLinearMap.lTensor A := by
    rw [Module.End.mul_eq_comp, LinearMap.rTensor_comp_lTensor]
  show LinearMap.partialTrace K A V X * F = F * LinearMap.partialTrace K A V X
  rw [← TuraevBraid.partialTrace_mul_rTensor, hsplit, ← mul_assoc, hX.eq, hmap, mul_assoc,
    mul_assoc, ← mul_assoc (g.toLinearMap.lTensor A), TuraevBraid.partialTrace_rTensor_mul,
    partialTrace_lTensor_conj]

/-- If `X` on `V^{⊗(k+1)}` commutes with `g^{⊗(k+1)}`, then `Tr_{k+1}(X)` commutes with
`g^{⊗k}`. -/
lemma commute_tensorPowerPartialTrace (g : V ≃ₗ[K] V) (k : ℕ) (X : Module.End K (⨂[K]^(k + 1) V))
    (hX : Commute X (PiTensorProduct.map fun _ : Fin (k + 1) => g.toLinearMap)) :
    Commute (TensorPower.partialTrace k X)
      (PiTensorProduct.map fun _ : Fin k => g.toLinearMap) := by
  rw [TuraevBraid.tensorPower_partialTrace_eq]
  refine commute_partialTrace _ g _ ?_
  have hY : (TuraevBraid.lastSplit k).symm.conj
      (PiTensorProduct.map fun _ : Fin (k + 1) => g.toLinearMap) =
      TensorProduct.map (PiTensorProduct.map fun _ : Fin k => g.toLinearMap) g.toLinearMap := by
    rw [TuraevBraid.map_succ_eq_conj]
    exact LinearMap.ext fun x => by simp
  rw [← hY]
  show _ * _ = _ * _
  rw [← TuraevBraid.conj_mul, ← TuraevBraid.conj_mul, hX.eq]

/-- If `X` on `V^{⊗(m+1)}` commutes with `g^{⊗(m+1)}`, then `Sp_2 ⋯ Sp_{m+1}(X)` commutes with
`g^{⊗1}`. -/
lemma commute_partialTraceToOne (g : V ≃ₗ[K] V) :
    ∀ (m : ℕ) (X : Module.End K (⨂[K]^(m + 1) V)),
      Commute X (PiTensorProduct.map fun _ : Fin (m + 1) => g.toLinearMap) →
      Commute (TensorPower.partialTraceToOne m X)
        (PiTensorProduct.map fun _ : Fin 1 => g.toLinearMap)
  | 0, _, hX => hX
  | m + 1, X, hX =>
    commute_partialTraceToOne g m _ (commute_tensorPowerPartialTrace g (m + 1) X hX)

omit [FiniteDimensional K V] in
/-- Through `V^{⊗1} ≅ V`, the operator `g^{⊗1}` is `g`. -/
lemma subsingletonEquiv_conj_map (g : Module.End K V) :
    (PiTensorProduct.subsingletonEquiv (s := fun _ : Fin 1 => V) 0).conj
      (PiTensorProduct.map fun _ : Fin 1 => g) = g := by
  refine LinearMap.ext fun v => ?_
  rw [LinearEquiv.conj_apply_apply, PiTensorProduct.subsingletonEquiv_symm_apply',
    PiTensorProduct.map_tprod, PiTensorProduct.subsingletonEquiv_apply_tprod]

omit [FiniteDimensional K V] in
/-- If `R` commutes with `g ⊗ g`, every braid word operator commutes with `g^{⊗m}`. -/
lemma commute_braidWordHom (c : V ⊗[K] V ≃ₗ[K] V ⊗[K] V) (g : V ≃ₗ[K] V)
    (hg : Commute c.toLinearMap (TensorProduct.map g.toLinearMap g.toLinearMap)) (m : ℕ)
    (x : FreeGroup (Fin (m - 1))) :
    Commute (QuantumGroup.braidWordHom c m x).toLinearMap
      (PiTensorProduct.map fun _ : Fin m => g.toLinearMap) := by
  refine TuraevBraid.commute_of_closure _ _ (FreeGroup.closure_range_of _) (fun y hy => ?_) x
  obtain ⟨i, rfl⟩ := hy
  rw [QuantumGroup.braidWordHom, FreeGroup.lift_apply_of]
  exact TuraevBraid.braidGeneratorAction_comp_map c g.toLinearMap hg m i

/-- The `4 × 4` permutation matrix of the flip `e_i ⊗ e_j ↦ e_j ⊗ e_i`. -/
def flipMat : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℚ :=
  elemMat 0 0 ⊗ₖ elemMat 0 0 + elemMat 1 1 ⊗ₖ elemMat 1 1 + elemMat 1 0 ⊗ₖ elemMat 0 1 +
    elemMat 0 1 ⊗ₖ elemMat 1 0

/-- The swap `e₀ ↔ e₁` of `ℚ²`. -/
def swapMat : Matrix (Fin 2) (Fin 2) ℚ := elemMat 0 1 + elemMat 1 0

/-- The flip is an involution. -/
lemma flipMat_mul_self : flipMat * flipMat = 1 := by decide +kernel

/-- The swap is an involution. -/
lemma swapMat_mul_self : swapMat * swapMat = 1 := by decide +kernel

/-- The flip as an automorphism of `ℚ² ⊗ ℚ²`. -/
noncomputable def flipR : W ⊗[ℚ] W ≃ₗ[ℚ] W ⊗[ℚ] W :=
  Matrix.toLinOfInv bWW bWW flipMat_mul_self flipMat_mul_self

/-- The swap as an automorphism of `ℚ²`. -/
noncomputable def swapW : W ≃ₗ[ℚ] W :=
  Matrix.toLinOfInv bW bW swapMat_mul_self swapMat_mul_self

/-- The matrix of the flip is `flipMat`. -/
lemma toMatrix_flipR : LinearMap.toMatrix bWW bWW flipR.toLinearMap = flipMat := by
  rw [show flipR.toLinearMap = toLin bWW bWW flipMat from LinearMap.ext fun _ => rfl,
    LinearMap.toMatrix_toLin]

/-- The matrix of the swap is `swapMat`. -/
lemma toMatrix_swapW : LinearMap.toMatrix bW bW swapW.toLinearMap = swapMat := by
  rw [show swapW.toLinearMap = toLin bW bW swapMat from LinearMap.ext fun _ => rfl,
    LinearMap.toMatrix_toLin]

/-- `flipMat` is the matrix of `TensorProduct.comm`: the operator is the flip `x ⊗ y ↦ y ⊗ x`. -/
theorem flipR_eq_comm : flipR = TensorProduct.comm ℚ W W := by
  refine LinearEquiv.toLinearMap_injective ((LinearMap.toMatrix bWW bWW).injective ?_)
  rw [toMatrix_flipR]
  ext ⟨i, j⟩ ⟨i', j'⟩
  rw [LinearMap.toMatrix_apply, Module.Basis.tensorProduct_apply, LinearEquiv.coe_coe,
    TensorProduct.comm_tmul, Module.Basis.tensorProduct_repr_tmul_apply,
    Module.Basis.repr_self, Module.Basis.repr_self]
  simp only [Finsupp.single_apply]
  fin_cases i <;> fin_cases j <;> fin_cases i' <;> fin_cases j' <;> decide +kernel

/-- An endomorphism of `ℚ²` that commutes with `diag(1, -1)` and with the swap is a scalar. -/
lemma exists_eq_smul_one (T : Module.End ℚ W) (h1 : Commute T twistedMu.toLinearMap)
    (h2 : Commute T swapW.toLinearMap) : ∃ c : ℚ, T = c • 1 := by
  have m1 := congrArg (LinearMap.toMatrix bW bW) h1.eq
  have m2 := congrArg (LinearMap.toMatrix bW bW) h2.eq
  rw [LinearMap.toMatrix_mul, LinearMap.toMatrix_mul, toMatrix_twistedMu] at m1
  rw [LinearMap.toMatrix_mul, LinearMap.toMatrix_mul, toMatrix_swapW] at m2
  set M := LinearMap.toMatrix bW bW T with hM
  have e01 := congrFun (congrFun m1 0) 1
  have e10 := congrFun (congrFun m1 1) 0
  have f01 := congrFun (congrFun m2 0) 1
  simp [Matrix.mul_apply, muMat, swapMat, elemMat, Matrix.single_apply]
    at e01 e10 f01
  refine ⟨M 0 0, (LinearMap.toMatrix bW bW).injective ?_⟩
  rw [← hM, map_smul, LinearMap.toMatrix_one]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> linarith

/-- The flip with `μ = id` and `a = b = 1` is an enhanced Yang–Baxter operator on `ℚ²`:
`Tr₂(R) = Tr₂(R⁻¹) = id`.
Catalogue: qt-def-enhanced-yang-baxter-operator. -/
noncomputable def flipYB : EnhancedYangBaxterOperator ℚ W where
  R := flipR
  μ := LinearEquiv.refl ℚ W
  a := 1
  b := 1
  yangBaxter := by
    have h : IsYangBaxterOperator flipR := by
      rw [isYangBaxterOperator_iff_toMatrix, toMatrix_flipR]
      decide +kernel
    exact h
  commute_map_μ := by
    rw [LinearEquiv.refl_toLinearMap, TensorProduct.map_id, ← Module.End.one_eq_id]
    exact Commute.one_right _
  partialTrace_R := by
    apply (LinearMap.toMatrix bW bW).injective
    ext i i'
    rw [AkutsuDeguchiOhtsukiAgreement.toMatrix_partialTrace bW bW, LinearMap.toMatrix_mul,
      toMatrix_flipR, LinearEquiv.refl_toLinearMap, LinearMap.lTensor_id, LinearMap.toMatrix_id]
    simp only [mul_one, Units.val_one, one_smul, LinearMap.toMatrix_one]
    fin_cases i <;> fin_cases i' <;> decide +kernel
  partialTrace_R_symm := by
    have hs : flipR.symm = flipR := by
      refine LinearEquiv.toLinearMap_injective ((LinearMap.toMatrix bWW bWW).injective ?_)
      rw [toMatrix_flipR]
      show LinearMap.toMatrix bWW bWW (toLin bWW bWW flipMat) = flipMat
      rw [LinearMap.toMatrix_toLin]
    apply (LinearMap.toMatrix bW bW).injective
    ext i i'
    rw [hs, AkutsuDeguchiOhtsukiAgreement.toMatrix_partialTrace bW bW, LinearMap.toMatrix_mul,
      toMatrix_flipR, LinearEquiv.refl_toLinearMap, LinearMap.lTensor_id, LinearMap.toMatrix_id]
    simp only [inv_one, mul_one, Units.val_one, one_smul, LinearMap.toMatrix_one]
    fin_cases i <;> fin_cases i' <;> decide +kernel

/-- The flip is not a scalar: it sends `e₀ ⊗ e₁` to `e₁ ⊗ e₀`.
Catalogue: qt-def-enhanced-yang-baxter-operator. -/
theorem flipR_ne_smul_one (c : ℚ) : flipYB.R.toLinearMap ≠ c • 1 := by
  intro h
  have h1 := congrArg (fun f => LinearMap.toMatrix bWW bWW f (1, 0) (0, 1)) h
  simp only [map_smul, LinearMap.toMatrix_one, Matrix.smul_apply] at h1
  rw [show flipYB.R = flipR from rfl, toMatrix_flipR,
    Matrix.one_apply_ne (by decide), smul_zero,
    show flipMat (1, 0) (0, 1) = 1 by decide +kernel] at h1
  norm_num at h1

/-- For the flip, `T_{S,1}(ξ)` commutes with every automorphism `g` of `ℚ²`. -/
lemma commute_alexanderTypeOperator_flip (g : W ≃ₗ[ℚ] W)
    (hg : Commute flipR.toLinearMap (TensorProduct.map g.toLinearMap g.toLinearMap)) (n : ℕ)
    (w : List (Fin n × Bool)) :
    Commute (flipYB.alexanderTypeOperator n w) g.toLinearMap := by
  have hid : (PiTensorProduct.map fun j : Fin (n + 1) =>
      if j = 0 then LinearMap.id else flipYB.μ.toLinearMap) = LinearMap.id := by
    have : (fun j : Fin (n + 1) =>
        if j = 0 then LinearMap.id else flipYB.μ.toLinearMap) = fun _ => LinearMap.id := by
      funext j; split_ifs <;> rfl
    rw [this, PiTensorProduct.map_id]
  rw [EnhancedYangBaxterOperator.alexanderTypeOperator, hid, LinearMap.comp_id]
  refine Commute.smul_left ?_ _
  have h := commute_partialTraceToOne g n _
    (commute_braidWordHom flipR g hg (n + 1) (FreeGroup.mk w))
  have h' : Commute ((PiTensorProduct.subsingletonEquiv (s := fun _ : Fin 1 => W) 0).conj
      (TensorPower.partialTraceToOne n
        (QuantumGroup.braidWordHom flipR (n + 1) (FreeGroup.mk w)).toLinearMap))
      ((PiTensorProduct.subsingletonEquiv (s := fun _ : Fin 1 => W) 0).conj
        (PiTensorProduct.map fun _ : Fin 1 => g.toLinearMap)) := by
    show _ * _ = _ * _
    rw [← TuraevBraid.conj_mul, ← TuraevBraid.conj_mul, h.eq]
  rw [subsingletonEquiv_conj_map] at h'
  exact h'

/-- The flip with `μ = id`, `a = b = 1` on `ℚ²` is of Alexander type: for every braid word,
`T_{S,1}(ξ)` is a scalar `c · id`, and `tr(μ) c = 2c = T_S(ξ)`.
Catalogue: qt-con-alexander-type-invariant-t-s-1-from-an-enhanced-yang-baxter. -/
theorem isAlexanderType_flipYB : flipYB.IsAlexanderType := by
  intro n w
  have hD : Commute flipR.toLinearMap
      (TensorProduct.map twistedMu.toLinearMap twistedMu.toLinearMap) := by
    show _ * _ = _ * _
    apply (LinearMap.toMatrix bWW bWW).injective
    rw [LinearMap.toMatrix_mul, LinearMap.toMatrix_mul, TensorProduct.toMatrix_map,
      toMatrix_flipR, toMatrix_twistedMu]
    decide +kernel
  have hP : Commute flipR.toLinearMap
      (TensorProduct.map swapW.toLinearMap swapW.toLinearMap) := by
    show _ * _ = _ * _
    apply (LinearMap.toMatrix bWW bWW).injective
    rw [LinearMap.toMatrix_mul, LinearMap.toMatrix_mul, TensorProduct.toMatrix_map,
      toMatrix_flipR, toMatrix_swapW]
    decide +kernel
  obtain ⟨c, hc⟩ := exists_eq_smul_one _ (commute_alexanderTypeOperator_flip twistedMu hD n w)
    (commute_alexanderTypeOperator_flip swapW hP n w)
  refine ⟨c, hc, ?_⟩
  have htr := congrArg (LinearMap.trace ℚ W) hc
  have hid : (PiTensorProduct.map fun j : Fin (n + 1) =>
      if j = 0 then LinearMap.id else flipYB.μ.toLinearMap) =
      PiTensorProduct.map fun _ => flipYB.μ.toLinearMap := by
    congr 1; funext j; split_ifs <;> rfl
  rw [EnhancedYangBaxterOperator.alexanderTypeOperator, hid, map_smul,
    AkutsuDeguchiOhtsukiAgreement.trace_conj_partialTraceToOne, map_smul,
    LinearMap.trace_one] at htr
  rw [EnhancedYangBaxterOperator.turaevInvariant]
  have hμ : LinearMap.trace ℚ W flipYB.μ.toLinearMap = 2 := by
    rw [show flipYB.μ = LinearEquiv.refl ℚ W from rfl, LinearEquiv.refl_toLinearMap,
      LinearMap.trace_id]
    simp
  rw [hμ]
  simp only [smul_eq_mul, Module.finrank_fin_fun] at htr
  push_cast at htr ⊢
  linear_combination -htr

/-- The matrix of `T_{S,1}` of the flip on a `2`-braid word acting as `σ₁^k`, read off the matrix
`N` of `R^k`: the entry `(i, i')` is the sum of `N (i, j) (i', j)` over the closed index `j`. -/
lemma toMatrix_alexanderTypeOperator_flip (w : List (Fin 1 × Bool)) (k : ℕ)
    (hw : (FreeGroup.mk w : FreeGroup (Fin (2 - 1))) = FreeGroup.of 0 ^ k)
    (N : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℚ)
    (hN : LinearMap.toMatrix bWW bWW (flipR.toLinearMap ^ k) = N) :
    LinearMap.toMatrix bW bW (flipYB.alexanderTypeOperator 1 w) =
      AkutsuDeguchiOhtsukiAgreement.printedOperatorTraceToOne 1
        (Matrix.of fun x y : Fin (1 + 1) → Fin 2 => N (x 0, x 1) (y 0, y 1)) := by
  have hbraid :
      (QuantumGroup.braidWordHom flipYB.R (1 + 1) (FreeGroup.mk w)).toLinearMap =
        TensorPower.tensorSquareEquiv.conj (flipR.toLinearMap ^ k) := by
    show (QuantumGroup.braidWordHom flipR 2
      (FreeGroup.mk w : FreeGroup (Fin (2 - 1)))).toLinearMap = _
    rw [hw, map_pow, QuantumSlTwoNatBraiding.braidWordHom_two,
      QuantumSlTwoNatBraiding.conj_pow]
  have hid : (PiTensorProduct.map fun j : Fin (1 + 1) =>
      if j = 0 then LinearMap.id else flipYB.μ.toLinearMap) = LinearMap.id := by
    have : (fun j : Fin (1 + 1) =>
        if j = 0 then LinearMap.id else flipYB.μ.toLinearMap) = fun _ => LinearMap.id := by
      funext j; split_ifs <;> rfl
    rw [this, PiTensorProduct.map_id]
  have ha : flipYB.a = 1 := rfl
  have hb : flipYB.b = 1 := rfl
  rw [EnhancedYangBaxterOperator.alexanderTypeOperator, hbraid, hid, LinearMap.comp_id,
    ha, hb, one_zpow, one_zpow, mul_one, Units.val_one, one_smul,
    AkutsuDeguchiOhtsukiAgreement.toMatrix_partialTraceToOne]
  erw [toMatrix_tensorSquareEquiv_conj']
  rw [hN]

/-- For the flip, the trivial `2`-braid word (the `2`-component unlink, cut open) gets
`T_{S,1} = 2 · id`: the closed strand contributes `tr(id) = 2`.
Catalogue: qt-con-alexander-type-invariant-t-s-1-from-an-enhanced-yang-baxter. -/
theorem alexanderTypeOperator_flip_nil : flipYB.alexanderTypeOperator 1 [] = (2 : ℚ) • 1 := by
  apply (LinearMap.toMatrix bW bW).injective
  rw [toMatrix_alexanderTypeOperator_flip [] 0 (by rw [pow_zero]; rfl) 1
    (by rw [pow_zero, LinearMap.toMatrix_one]), map_smul, LinearMap.toMatrix_one]
  ext i i'
  fin_cases i <;> fin_cases i' <;> decide +kernel

/-- For the flip, the `2`-braid word `σ₁` (the unknot, cut open) gets `T_{S,1} = id`: the partial
trace of the flip is the identity.
Catalogue: qt-con-alexander-type-invariant-t-s-1-from-an-enhanced-yang-baxter. -/
theorem alexanderTypeOperator_flip_sigma :
    flipYB.alexanderTypeOperator 1 [(0, true)] = 1 := by
  apply (LinearMap.toMatrix bW bW).injective
  rw [toMatrix_alexanderTypeOperator_flip [(0, true)] 1 (by rw [pow_one]; rfl) flipMat
    (by rw [pow_one, toMatrix_flipR]), LinearMap.toMatrix_one]
  ext i i'
  fin_cases i <;> fin_cases i' <;> decide +kernel

/-- The invariant `T_{S,1}` of the flip separates the two-component unlink from the unknot: it is
`2` on the trivial `2`-braid word and `1` on `σ₁`.
Catalogue: qt-con-alexander-type-invariant-t-s-1-from-an-enhanced-yang-baxter. -/
theorem alexanderTypeInvariant_flip :
    flipYB.alexanderTypeInvariant isAlexanderType_flipYB 1 [] = 2 ∧
      flipYB.alexanderTypeInvariant isAlexanderType_flipYB 1 [(0, true)] = 1 := by
  have h0 := alexanderTypeOperator_flip_nil.symm.trans (isAlexanderType_flipYB 1 []).choose_spec.1
  have h1 := alexanderTypeOperator_flip_sigma.symm.trans
    (isAlexanderType_flipYB 1 [(0, true)]).choose_spec.1
  have m0 := congrArg (fun f => LinearMap.toMatrix bW bW f 0 0) h0
  have m1 := congrArg (fun f => LinearMap.toMatrix bW bW f 0 0) h1
  simp only [map_smul, LinearMap.toMatrix_one, Matrix.smul_apply, Matrix.one_apply_eq,
    smul_eq_mul, mul_one] at m0 m1
  have e (w : List (Fin 1 × Bool)) : flipYB.alexanderTypeInvariant isAlexanderType_flipYB 1 w =
      (isAlexanderType_flipYB 1 w).choose := if_pos (inferInstance : Nontrivial W)
  rw [e, e]
  exact ⟨m0.symm, m1.symm⟩

end Flip

end AkutsuDeguchiOhtsukiFlipExample
