import Canon.CategoryTheory.Monoidal.Fusion.Extension.Associativity
import Canon.CategoryTheory.Monoidal.Fusion.Extension.Associativity.Sanity
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.LinearAlgebra.Matrix.ToLin

open CategoryTheory MonoidalCategory groupCohomology MulCohomologySanity

namespace RT.Witnesses.CategoryTheory.Monoidal.Fusion.Extension.Associativity

/-- `ℤ/2`, written multiplicatively. -/
abbrev Z2 : Type := Multiplicative (ZMod 2)

/-- The standard `3`-cochain `(a, b, c) ↦ abc` of `ℤ/2` in `ℤ/2` (value `t` at `(t, t, t)` only). -/
def cubeCochain (x : Fin 3 → Z2) : Z2 :=
  Multiplicative.ofAdd ((x 0).toAdd * (x 1).toAdd * (x 2).toAdd)

/-- The cocycle identity of `cubeCochain`, on explicit arguments. -/
theorem cubeCochain_cocycle_aux (a b c d : Z2) :
    cubeCochain ![b, c, d] * (cubeCochain ![a * b, c, d])⁻¹ * cubeCochain ![a, b * c, d] *
      (cubeCochain ![a, b, c * d])⁻¹ * cubeCochain ![a, b, c] = 1 := by
  revert a b c d
  decide

/-- `cubeCochain` is a `3`-cocycle for the trivial action. -/
theorem cubeCochain_isCocycle : mulAutCoboundary (1 : Z2 →* MulAut Z2) 3 cubeCochain = 1 := by
  funext x
  have hx : x = ![x 0, x 1, x 2, x 3] := by
    funext i; fin_cases i <;> rfl
  rw [hx, mulAutCoboundary_three_apply]
  exact cubeCochain_cocycle_aux _ _ _ _

/-- `cubeCochain` is not a coboundary (`∂β(t,t,t) = ∂β(t,t,1) ∂β(1,t,t)` fails). -/
theorem cubeCochain_not_mem_coboundaries :
    cubeCochain ∉ mulCoboundaries (1 : Z2 →* MulAut Z2) 3 := by
  intro h
  obtain ⟨β, hβ⟩ := MonoidHom.mem_range.mp h
  change mulAutCoboundary 1 2 β = cubeCochain at hβ
  have e := coboundary_ttt β
  rw [hβ] at e
  revert e
  decide

/-- The class of `cubeCochain` in `H³(ℤ/2, ℤ/2)`, for the trivial action.
See more: Etingof–Nikshych–Ostrik, Fusion categories and homotopy theory, Definition 8.3. -/
def cubeClass : MulCohomology (1 : Z2 →* MulAut Z2) 3 :=
  QuotientGroup.mk ⟨cubeCochain, MonoidHom.mem_ker.mpr cubeCochain_isCocycle⟩

/-- Nondegeneracy: `cubeClass` is the nonzero element of `H³(ℤ/2, ℤ/2)`. -/
theorem cubeClass_ne_one : cubeClass ≠ 1 := by
  intro h
  have h' : (⟨cubeCochain, MonoidHom.mem_ker.mpr cubeCochain_isCocycle⟩ :
      (mulAutCoboundaryHom (1 : Z2 →* MulAut Z2) 3).ker) ∈
        (mulCoboundaries (1 : Z2 →* MulAut Z2) 3).subgroupOf
          (mulAutCoboundaryHom (1 : Z2 →* MulAut Z2) 3).ker :=
    (QuotientGroup.eq_one_iff _).mp h
  exact cubeCochain_not_mem_coboundaries (Subgroup.mem_subgroupOf.mp h')


/-- `ℚ³` as an object of `ModuleCat ℚ`. -/
abbrev V3 : ModuleCat.{0} ℚ := ModuleCat.of ℚ (Fin 3 → ℚ)

/-- The dot product `ℚ³ ⊗ ℚ³ → ℚ`. -/
def evMap : TensorProduct ℚ (Fin 3 → ℚ) (Fin 3 → ℚ) →ₗ[ℚ] ℚ :=
  TensorProduct.lift (dotProductBilin ℚ ℚ)

/-- The copairing `1 ↦ ∑ᵢ eᵢ ⊗ eᵢ`. -/
def coevMap : ℚ →ₗ[ℚ] TensorProduct ℚ (Fin 3 → ℚ) (Fin 3 → ℚ) :=
  LinearMap.toSpanSingleton ℚ _ (∑ i : Fin 3, Pi.single i 1 ⊗ₜ[ℚ] Pi.single i 1)

/-- The cross product `ℚ³ ⊗ ℚ³ → ℚ³`. -/
def mulMap : TensorProduct ℚ (Fin 3 → ℚ) (Fin 3 → ℚ) →ₗ[ℚ] (Fin 3 → ℚ) :=
  TensorProduct.lift crossProduct

/-- The dual of the cross product, `v ↦ ∑ⱼ eⱼ ⊗ (v × eⱼ)`. -/
def comulMap : (Fin 3 → ℚ) →ₗ[ℚ] TensorProduct ℚ (Fin 3 → ℚ) (Fin 3 → ℚ) :=
  ∑ j : Fin 3, (TensorProduct.mk ℚ _ _ (Pi.single j 1)).comp (crossProduct.flip (Pi.single j 1))

/-- Nondegeneracy: `mul ∘ comul` takes `e₀` to a vector with first coordinate `2`, so that neither
map is zero. (`ℚ³` is not simple in `ModuleCat ℚ`, so these maps do not make it a
`TrivalentObject` there.)
See more: Etingof–Ostrik, On semisimplification of tensor categories, proof of Theorem A.1, p. 31. -/
theorem so3Trivalent_comul_mul : mulMap (comulMap (Pi.single 0 1)) 0 = 2 := by
  simp [mulMap, comulMap, Fin.sum_univ_three, cross_apply]; norm_num

/-- Nondegeneracy: `ev ∘ coev = 3`, the dimension of `ℚ³`. -/
theorem so3Trivalent_coev_ev : evMap (coevMap 1) = 3 := by
  simp [evMap, coevMap, Fin.sum_univ_three, dotProduct]
  norm_num

/-- Nondegeneracy: `mul (e₀ ⊗ e₁) = e₂` (the cross product is not zero). -/
theorem so3Trivalent_mul_apply :
    mulMap (Pi.single 0 1 ⊗ₜ[ℚ] Pi.single 1 1) = (Pi.single 2 1 : Fin 3 → ℚ) := by
  change crossProduct (Pi.single 0 1 : Fin 3 → ℚ) (Pi.single 1 1 : Fin 3 → ℚ) = _
  ext i
  fin_cases i <;> simp [cross_apply]

end RT.Witnesses.CategoryTheory.Monoidal.Fusion.Extension.Associativity
