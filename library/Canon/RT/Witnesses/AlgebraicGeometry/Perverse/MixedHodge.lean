import Canon.AlgebraicGeometry.Perverse.MixedHodge
import Mathlib.LinearAlgebra.TensorProduct.Pi

open scoped TensorProduct

noncomputable section

namespace RT.Witnesses.AlgebraicGeometry.Perverse.MixedHodge

/-- Complex conjugation on `ℂ ⊗[ℚ] ℚ²`, as in the module. -/
local notation "σ" =>
  TensorProduct.map (AlgHom.toLinearMap (RingHom.toRatAlgHom (starRingEnd ℂ)))
    (LinearMap.id : (Fin 2 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ))

/-- `V_ℂ ≅ ℂ²`. -/
abbrev φ : ℂ ⊗[ℚ] (Fin 2 → ℚ) ≃ₗ[ℂ] (Fin 2 → ℂ) := TensorProduct.piScalarRight ℚ ℂ ℂ (Fin 2)

theorem conj_smul (c : ℂ) (x : ℂ ⊗[ℚ] (Fin 2 → ℚ)) : σ (c • x) = star c • σ x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a v => simp [TensorProduct.smul_tmul', RingHom.toRatAlgHom_apply]
  | add x y hx hy => rw [smul_add, map_add, hx, hy, map_add, smul_add]

theorem conj_conj (x : ℂ ⊗[ℚ] (Fin 2 → ℚ)) : σ (σ x) = x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a v => simp [RingHom.toRatAlgHom_apply]
  | add x y hx hy => rw [map_add, map_add, hx, hy]

theorem span_conj_top : Submodule.span ℂ (Set.range σ) = ⊤ :=
  eq_top_iff.2 fun x _ => Submodule.subset_span ⟨σ x, conj_conj x⟩

/-- The holomorphic form `dz = 1 ⊗ e₀ + i ⊗ e₁` on `ℂ / (ℤ + ℤ i)`. -/
def dz : ℂ ⊗[ℚ] (Fin 2 → ℚ) := (1 : ℂ) ⊗ₜ Pi.single 0 1 + Complex.I ⊗ₜ Pi.single 1 1

theorem conj_dz : σ dz = (1 : ℂ) ⊗ₜ Pi.single 0 1 + (-Complex.I) ⊗ₜ Pi.single 1 1 := by
  simp [dz, RingHom.toRatAlgHom_apply]

theorem φ_dz : φ dz = ![1, Complex.I] := by
  ext j; fin_cases j <;> simp [dz]

theorem φ_conj_dz : φ (σ dz) = ![1, -Complex.I] := by
  rw [conj_dz]; ext j; fin_cases j <;> simp

theorem span_conj_span (v : ℂ ⊗[ℚ] (Fin 2 → ℚ)) :
    Submodule.span ℂ (σ '' (Submodule.span ℂ {v} : Set _)) = Submodule.span ℂ {σ v} := by
  refine le_antisymm (Submodule.span_le.2 ?_)
    (Submodule.span_mono (Set.singleton_subset_iff.2 ⟨v, Submodule.mem_span_singleton_self v, rfl⟩))
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hx
  rw [conj_smul]
  exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)

/-- `H^{1,0} + H^{0,1} = V_ℂ`. -/
theorem sup_eq_top : Submodule.span ℂ {dz} ⊔ Submodule.span ℂ {σ dz} = ⊤ := by
  refine eq_top_iff.2 fun x _ => ?_
  obtain ⟨y, rfl⟩ := φ.symm.surjective x
  have hx : φ.symm y =
      ((y 0 - Complex.I * y 1) / 2) • dz + ((y 0 + Complex.I * y 1) / 2) • σ dz := by
    apply φ.injective
    rw [LinearEquiv.apply_symm_apply, map_add, map_smul, map_smul, φ_dz, φ_conj_dz]
    ext j; fin_cases j
    · simp; ring
    · simp; linear_combination y 1 * Complex.I_sq
  rw [hx]
  exact Submodule.add_mem_sup (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
    (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))

/-- `H^{1,0} ∩ H^{0,1} = 0`. -/
theorem inf_eq_bot : Submodule.span ℂ {dz} ⊓ Submodule.span ℂ {σ dz} = ⊥ := by
  refine eq_bot_iff.2 fun x hx => ?_
  obtain ⟨⟨c, rfl⟩, ⟨d, hd⟩⟩ :=
    And.imp Submodule.mem_span_singleton.1 Submodule.mem_span_singleton.1 hx
  have h := congrArg φ hd
  rw [map_smul, map_smul, φ_dz, φ_conj_dz] at h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp at h0 h1
  have : c = 0 := by
    subst h0
    have : 2 * d * Complex.I = 0 := by linear_combination -h1
    simpa [Complex.I_ne_zero] using this
  simp [this]

/-- The Hodge filtration of `H¹(E)`: `F^0 = V_ℂ`, `F^1 = ℂ · dz`, `F^2 = 0`. -/
def hodgeFil (p : ℤ) : Submodule ℂ (ℂ ⊗[ℚ] (Fin 2 → ℚ)) :=
  if p ≤ 0 then ⊤ else if p = 1 then Submodule.span ℂ {dz} else ⊥

theorem span_conj_hodgeFil (q : ℤ) :
    Submodule.span ℂ (σ '' (hodgeFil q : Set _)) =
      if q ≤ 0 then ⊤ else if q = 1 then Submodule.span ℂ {σ dz} else ⊥ := by
  unfold hodgeFil
  split_ifs
  · rw [Submodule.top_coe, Set.image_univ, span_conj_top]
  · exact span_conj_span dz
  · simp

/-- `H¹(E, ℚ)` of the elliptic curve `E = ℂ / (ℤ + ℤ i)` (the curve `y² = x³ - x`), with its pure
Hodge structure of weight `1`: `W_0 = 0 ⊆ W_1 = V = ℚ²`, `F^1 = H^{1,0} = ℂ · dz`,
`conj F^1 = H^{0,1}`, Hodge numbers `h^{1,0} = h^{0,1} = 1`.
Catalogue: rt-def-mixed-hodge-structure. -/
def hOneEllipticCurve : MixedHodgeStructure (Fin 2 → ℚ) where
  weight k := if 1 ≤ k then ⊤ else ⊥
  weight_mono a b h := by
    dsimp only
    split_ifs <;> first | exact le_rfl | exact le_top | exact bot_le | (exfalso; omega)
  weight_finite := ⟨0, 1, by simp, by simp⟩
  hodge := hodgeFil
  hodge_anti a b h := by
    unfold hodgeFil
    split_ifs <;> first | exact le_rfl | exact le_top | exact bot_le | (exfalso; omega)
  hodge_finite := ⟨0, 2, by simp [hodgeFil], by simp [hodgeFil]⟩
  opposed_sup k p := by
    rw [span_conj_hodgeFil]
    unfold hodgeFil
    split_ifs <;> first | (exfalso; omega) |
      simp [Submodule.baseChange_top, Submodule.baseChange_bot, sup_eq_top]
  opposed_inf k p := by
    rw [span_conj_hodgeFil]
    unfold hodgeFil
    split_ifs <;> first | (exfalso; omega) |
      simp [Submodule.baseChange_top, Submodule.baseChange_bot, inf_eq_bot]

end RT.Witnesses.AlgebraicGeometry.Perverse.MixedHodge
