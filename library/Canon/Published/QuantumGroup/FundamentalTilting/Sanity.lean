/-
Tests for the fundamental tilting module of quantum `sl₂`.
-/
import Canon.Published.QuantumGroup.FundamentalTilting
import Canon.QuantumSl2.SpinHalf

/-!
# Tests for the fundamental tilting module

The fundamental tilting module has the matrices of the two-dimensional representation, its quantum
dimension is `q + q⁻¹`, its only endomorphisms are the scalars, it receives no morphism from the
unit, and its image in the Verlinde category is the object of spin one half.
-/

namespace Published.QuantumGroup.FundamentalTiltingSanity

open CategoryTheory MonoidalCategory QuantumSl2

universe u

variable {k : Type u} [Field k] (q : kˣ)

/-- Value. `E` sends `v₁` to `v₀` and `v₀` to `0`. -/
theorem E_fundamentalTilting :
    (fundamentalTilting q).obj.obj.E = (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) k) :=
  rfl

/-- Value. `F` sends `v₀` to `v₁` and `v₁` to `0`. -/
theorem F_fundamentalTilting :
    (fundamentalTilting q).obj.obj.F = (!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) k) :=
  rfl

/-- Value. `K` multiplies `v₀` by `q` and `v₁` by `q⁻¹`. -/
theorem K_fundamentalTilting :
    (fundamentalTilting q).obj.obj.K =
      (!![(q : k), 0; 0, (q : k)⁻¹] : Matrix (Fin 2) (Fin 2) k) := by
  change (Matrix.diagonal fun i => ((q ^ (![1, -1] i : ℤ) : kˣ) : k) :
    Matrix (Fin 2) (Fin 2) k) = _
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Value. The divided powers `E^(r)` and `F^(r)` with `r ≥ 2` vanish, `E^(1) = E` and
`F^(1) = F`. -/
theorem div_fundamentalTilting :
    (∀ r, 2 ≤ r → (fundamentalTilting q).obj.divE r = 0 ∧ (fundamentalTilting q).obj.divF r = 0) ∧
      (fundamentalTilting q).obj.divE 1 = (fundamentalTilting q).obj.obj.E ∧
        (fundamentalTilting q).obj.divF 1 = (fundamentalTilting q).obj.obj.F := by
  refine ⟨fun r hr => ⟨?_, ?_⟩, rfl, rfl⟩
  · exact (if_neg (by omega)).trans (if_neg (by omega))
  · exact (if_neg (by omega)).trans (if_neg (by omega))

/-- Link. The image of the fundamental tilting module in the Verlinde category is the object of
spin one half. -/
theorem functor_obj_fundamentalTilting (s : kˣ) :
    (VerlindeCat.functor s).obj (fundamentalTilting (s ^ 2)) = VerlindeCat.spinHalf s :=
  rfl

/-- Property. Every endomorphism of the fundamental tilting module is a scalar. -/
theorem exists_eq_smul_id (f : fundamentalTilting q ⟶ fundamentalTilting q) :
    ∃ c : k, f = c • 𝟙 (fundamentalTilting q) := by
  let M : Matrix (Fin 2) (Fin 2) k := f.hom.1.1
  have hE : M * !![0, 1; 0, 0] = !![0, 1; 0, 0] * M := WeightModuleB.hom_mul_E f.hom.1
  have hF : M * !![0, 0; 1, 0] = !![0, 0; 1, 0] * M := WeightModuleB.hom_mul_F f.hom.1
  have h10 : M 1 0 = 0 := by simpa [Matrix.mul_apply] using (congrFun₂ hE 0 0).symm
  have h11 : M 0 0 = M 1 1 := by simpa [Matrix.mul_apply] using congrFun₂ hE 0 1
  have h01 : M 0 1 = 0 := by simpa [Matrix.mul_apply] using congrFun₂ hF 0 0
  refine ⟨M 0 0, ObjectProperty.hom_ext _ (LusztigModule.hom_ext (WeightModuleB.hom_ext ?_))⟩
  change M = M 0 0 • (1 : Matrix (Fin 2) (Fin 2) k)
  ext i j
  fin_cases i <;> fin_cases j <;> simp [h10, h11, h01]

/-- Non-example. The fundamental tilting module is not the unit: every morphism from the unit to it
is zero. -/
theorem hom_unit_eq_zero (f : 𝟙_ (TiltingCat q) ⟶ fundamentalTilting q) : f = 0 := by
  let M : Matrix (Fin 2) Unit k := f.hom.1.1
  have hM : ∀ i, M i () ≠ 0 → (![1, -1] : Fin 2 → ℤ) i = 0 := fun i h =>
    WeightModuleB.hom_wt f.hom.1 h
  refine ObjectProperty.hom_ext _ (LusztigModule.hom_ext (WeightModuleB.hom_ext ?_))
  change M = 0
  ext i ⟨⟩
  by_contra h
  have := hM i h
  fin_cases i <;> simp at this

/-- Value. The quantum dimension of the fundamental tilting module, the trace of `K`, is
`q + q⁻¹`. -/
theorem qTrace_id_fundamentalTilting :
    WeightModuleB.qTrace (𝟙 (fundamentalTilting q).obj.obj) = (q : k) + (q : k)⁻¹ := by
  have h : WeightModuleB.qTrace (𝟙 (fundamentalTilting q).obj.obj) =
      Matrix.trace ((1 : Matrix (Fin 2) (Fin 2) k) *
        Matrix.diagonal fun i => ((q ^ (![1, -1] i : ℤ) : kˣ) : k)) := rfl
  rw [h, Matrix.one_mul, Matrix.trace_diagonal, Fin.sum_univ_two]
  simp

end Published.QuantumGroup.FundamentalTiltingSanity
