import Canon.RepresentationTheory.GeometricLanglands.Oper.Poisson
import Mathlib.Algebra.Lie.Classical
import Mathlib.RingTheory.PowerSeries.Derivative

open AlgebraicGeometry PowerSeries TensorProduct

noncomputable section

namespace RT.Witnesses.RepresentationTheory.GeometricLanglands.Oper.Poisson

attribute [local instance 100] LieRing.ofAssociativeRing

/-- `𝔰𝔩₂(ℚ)`, trace-zero `2 × 2` matrices. -/
abbrev SlTwo : Type := LieAlgebra.SpecialLinear.sl (Fin 2) ℚ

/-- `e = E₀₁ ∈ 𝔰𝔩₂`. -/
def slE : SlTwo := ⟨!![0, 1; 0, 0], by
  simp [LieAlgebra.SpecialLinear.sl, Matrix.trace_fin_two]⟩

/-- `f = E₁₀ ∈ 𝔰𝔩₂`, the principal nilpotent `p₋₁`. -/
def slF : SlTwo := ⟨!![0, 0; 1, 0], by
  simp [LieAlgebra.SpecialLinear.sl, Matrix.trace_fin_two]⟩

/-- The Borel `𝔟 ⊂ 𝔰𝔩₂` of upper-triangular matrices. -/
def borel : Submodule ℚ SlTwo where
  carrier := {x | x.1 1 0 = 0}
  add_mem' {x y} hx hy := by simp_all
  zero_mem' := by simp
  smul_mem' c x hx := by simp_all

/-- The nilradical `𝔫 = ℚe ⊂ 𝔟`. -/
def nilrad : Submodule ℚ SlTwo where
  carrier := {x | x.1 0 0 = 0 ∧ x.1 1 0 = 0}
  add_mem' {x y} hx hy := by simp_all
  zero_mem' := by simp
  smul_mem' c x hx := by simp_all

theorem nilrad_le_borel : nilrad ≤ borel := fun _ hx => hx.2

theorem slF_bracket_mem_borel {x : SlTwo} (hx : x ∈ nilrad) : ⁅slF, x⁆ ∈ borel := by
  have hx11 : x.1 1 1 = 0 := by
    have h := x.2
    simp only [LieAlgebra.SpecialLinear.sl] at h
    change Matrix.trace x.1 = 0 at h
    rw [Matrix.trace_fin_two, hx.1, zero_add] at h
    exact h
  change (⁅slF, x⁆ : SlTwo).1 1 0 = 0
  rw [LieAlgebra.SpecialLinear.sl_bracket]
  simp [slF, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two, hx.1, hx11]

theorem slE_bracket_mem_borel (x : SlTwo) : ⁅slE, x⁆ ∈ borel := by
  change (⁅slE, x⁆ : SlTwo).1 1 0 = 0
  rw [LieAlgebra.SpecialLinear.sl_bracket]
  simp [slE, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]

/-- The connection `∇ = d/dt + ad(f + q e)` on `𝔤_F^O = ℚ[[t]] ⊗ 𝔰𝔩₂`. -/
def operNabla (q : ℚ⟦X⟧) : ℚ⟦X⟧ ⊗[ℚ] SlTwo →ₗ[ℚ] ℚ⟦X⟧ ⊗[ℚ] SlTwo :=
  ((d⁄dX ℚ : Derivation ℚ ℚ⟦X⟧ ℚ⟦X⟧) : ℚ⟦X⟧ →ₗ[ℚ] ℚ⟦X⟧).rTensor SlTwo +
    (LieAlgebra.ad ℚ SlTwo slF).lTensor ℚ⟦X⟧ +
    TensorProduct.map (LinearMap.mulLeft ℚ q) (LieAlgebra.ad ℚ SlTwo slE)

/-- The `𝔰𝔩₂`-oper `d/dt + f + q(t) e` on `Spec ℚ[[t]]` as an `OperTangentDatum`. -/
def slTwoOper (q : ℚ⟦X⟧) : OperTangentDatum ℚ (ℚ⟦X⟧ ⊗[ℚ] SlTwo) (ℚ⟦X⟧ ⊗[ℚ] SlTwo) where
  n := LinearMap.range (nilrad.subtype.lTensor ℚ⟦X⟧)
  bΩ := LinearMap.range (borel.subtype.lTensor ℚ⟦X⟧)
  nabla := operNabla q
  map_n_le := by
    have tmul_mem : ∀ (a : ℚ⟦X⟧) {y : SlTwo}, y ∈ borel →
        a ⊗ₜ[ℚ] y ∈ LinearMap.range (borel.subtype.lTensor ℚ⟦X⟧) :=
      fun a y hy => ⟨a ⊗ₜ ⟨y, hy⟩, rfl⟩
    rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul a x =>
      simp only [operNabla, LinearMap.lTensor_tmul, Submodule.subtype_apply, LinearMap.add_apply,
        LinearMap.rTensor_tmul, TensorProduct.map_tmul, LieAlgebra.ad_apply]
      exact add_mem (add_mem (tmul_mem _ (nilrad_le_borel x.2))
        (tmul_mem _ (slF_bracket_mem_borel x.2))) (tmul_mem _ (slE_bracket_mem_borel _))
    | add x y hx hy => rw [map_add, map_add]; exact add_mem hx hy

/-- The Airy oper `∂_t² − t` (`∇ = d/dt + f + t e`) on the formal disc `Spec ℚ[[t]]`: its
`n_F^O = ℚ[[t]] ⊗ ℚe`, `b_F^O ⊗ ω_O = ℚ[[t]] ⊗ 𝔟` and connection `∇`, equations (121)-(122). -/
def airyOperDatum : OperTangentDatum ℚ (ℚ⟦X⟧ ⊗[ℚ] SlTwo) (ℚ⟦X⟧ ⊗[ℚ] SlTwo) :=
  slTwoOper X

/-- The Airy oper's connection on `1 ⊗ e` is `1 ⊗ [f, e] + t ⊗ [e, e] = 1 ⊗ [f, e]`, with
`[f, e] = −h ≠ 0`: `∇` does not kill `n_F^O`. -/
theorem airyOperDatum_nabla_e :
    airyOperDatum.nabla (1 ⊗ₜ slE) = 1 ⊗ₜ ⁅slF, slE⁆ ∧ (⁅slF, slE⁆ : SlTwo) ≠ 0 := by
  refine ⟨?_, fun h => ?_⟩
  · simp [airyOperDatum, slTwoOper, operNabla]
  · have := congrArg (fun x : SlTwo => x.1 0 0) h
    simp [slE, slF, Ring.lie_def] at this

section Bracket

attribute [-instance] LieAlgebra.ExtendScalars.instBracketTensorProduct

/-- The bracket of `ℚ[[t]] ⊗ 𝔰𝔩₂` on pure tensors, `⁅a ⊗ x, b ⊗ y⁆ = ab ⊗ ⁅x, y⁆`. -/
theorem lie_tmul_tmul (a b : ℚ⟦X⟧) (x y : SlTwo) :
    ⁅a ⊗ₜ[ℚ] x, b ⊗ₜ[ℚ] y⁆ = (a * b) ⊗ₜ ⁅x, y⁆ := rfl

/-- `d/dt ⊗ id` is a derivation of the bracket of `ℚ[[t]] ⊗ 𝔰𝔩₂`,
`⁅a ⊗ x, b ⊗ y⁆ = ab ⊗ ⁅x, y⁆`. -/
theorem rTensor_d_lie (u v : ℚ⟦X⟧ ⊗[ℚ] SlTwo) :
    ((d⁄dX ℚ : Derivation ℚ ℚ⟦X⟧ ℚ⟦X⟧) : ℚ⟦X⟧ →ₗ[ℚ] ℚ⟦X⟧).rTensor SlTwo ⁅u, v⁆ =
      ⁅u, ((d⁄dX ℚ : Derivation ℚ ℚ⟦X⟧ ℚ⟦X⟧) : ℚ⟦X⟧ →ₗ[ℚ] ℚ⟦X⟧).rTensor SlTwo v⁆ +
        ⁅((d⁄dX ℚ : Derivation ℚ ℚ⟦X⟧ ℚ⟦X⟧) : ℚ⟦X⟧ →ₗ[ℚ] ℚ⟦X⟧).rTensor SlTwo u, v⁆ := by
  induction u using TensorProduct.induction_on with
  | zero => simp
  | add u₁ u₂ h₁ h₂ => simp only [add_lie, map_add, h₁, h₂]; abel
  | tmul a x =>
    induction v using TensorProduct.induction_on with
    | zero => simp
    | add v₁ v₂ h₁ h₂ => simp only [lie_add, map_add, h₁, h₂]; abel
    | tmul b y =>
      simp only [lie_tmul_tmul, LinearMap.rTensor_tmul,
        Derivation.coeFn_coe, Derivation.leibniz, smul_eq_mul, ← TensorProduct.add_tmul]
      ring_nf

/-- The connection `∇ = d/dt + ad(f + q e)` is `d/dt ⊗ id` plus the bracket with `1 ⊗ f + q ⊗ e`
in `ℚ[[t]] ⊗ 𝔰𝔩₂`. -/
theorem operNabla_eq (q : ℚ⟦X⟧) (w : ℚ⟦X⟧ ⊗[ℚ] SlTwo) :
    operNabla q w =
      ((d⁄dX ℚ : Derivation ℚ ℚ⟦X⟧ ℚ⟦X⟧) : ℚ⟦X⟧ →ₗ[ℚ] ℚ⟦X⟧).rTensor SlTwo w +
        ⁅(1 : ℚ⟦X⟧) ⊗ₜ[ℚ] slF + q ⊗ₜ[ℚ] slE, w⁆ := by
  induction w using TensorProduct.induction_on with
  | zero => simp
  | add w₁ w₂ h₁ h₂ => rw [map_add, h₁, h₂, map_add, lie_add]; abel
  | tmul a x =>
    simp only [operNabla, LinearMap.add_apply, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul,
      TensorProduct.map_tmul, LinearMap.mulLeft_apply, LieAlgebra.ad_apply, add_lie,
      lie_tmul_tmul, one_mul]
    abel

/-- The Airy oper `∂_t² − t` on the formal disc `Spec ℚ[[t]]` with its Lie structure:
`𝔤_F^O = ℚ[[t]] ⊗ 𝔰𝔩₂` with the `ℚ[[t]]`-linear bracket, `𝔤_F^O ⊗ ω_O = ℚ[[t]] ⊗ 𝔰𝔩₂` (`ω_O`
trivialised by `dt`) the adjoint module, `n_F^O = ℚ[[t]] ⊗ ℚe`, `b_F^O ⊗ ω_O = ℚ[[t]] ⊗ 𝔟`,
and `∇ = d/dt + ad(f + t e)`, which satisfies `∇⁅u, v⁆ = ⁅u, ∇v⁆ − ⁅v, ∇u⁆` (equation (126)).
See more: beilinson-drinfeld-hitchin, §3.7, unnumbered (equations (121)-(126)).
Catalogue: rt-def-lie-subalgebra-af-kernel-oper-tangent-space-operator. -/
def airyOperLieDatum : OperLieDatum ℚ (ℚ⟦X⟧ ⊗[ℚ] SlTwo) (ℚ⟦X⟧ ⊗[ℚ] SlTwo) where
  toOperTangentDatum := airyOperDatum
  nabla_lie u v := by
    change operNabla X ⁅u, v⁆ = ⁅u, operNabla X v⁆ - ⁅v, operNabla X u⁆
    rw [operNabla_eq, operNabla_eq, operNabla_eq, rTensor_d_lie, lie_add, leibniz_lie, lie_add,
      ← lie_skew (((d⁄dX ℚ : Derivation ℚ ℚ⟦X⟧ ℚ⟦X⟧) : ℚ⟦X⟧ →ₗ[ℚ] ℚ⟦X⟧).rTensor SlTwo u) v,
      ← lie_skew ⁅(1 : ℚ⟦X⟧) ⊗ₜ[ℚ] slF + X ⊗ₜ[ℚ] slE, u⁆ v]
    abel

end Bracket

/-- The Airy oper's `a_F` is proper: `1 ⊗ e` is not flat, as `∇(1 ⊗ e) = 1 ⊗ [f, e] ≠ 0`. -/
theorem one_tmul_slE_not_mem_flatAlgebra :
    (1 : ℚ⟦X⟧) ⊗ₜ[ℚ] slE ∉ airyOperLieDatum.flatAlgebra := fun h => by
  have h' : airyOperDatum.nabla (1 ⊗ₜ slE) = 0 := h
  rw [airyOperDatum_nabla_e.1] at h'
  refine airyOperDatum_nabla_e.2 ?_
  simpa using congrArg
    ((TensorProduct.lid ℚ SlTwo).toLinearMap ∘ₗ (PowerSeries.coeff 0).rTensor SlTwo) h'

end RT.Witnesses.RepresentationTheory.GeometricLanglands.Oper.Poisson
