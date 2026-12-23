import Canon.Algebra.Vertex.Wightman
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier

open Complex Real
open scoped SchwartzMap InnerProductSpace FourierTransform

namespace QT.Witnesses.Algebra.Vertex.Wightman

variable {n : ℕ}

/-- The Fourier amplitude `f ↦ f̂(q)` of a real test function on `ℝ^n` at the momentum `q`. -/
noncomputable def amplitude (q : EuclideanSpace ℝ (Fin n)) : 𝓢(Fin n → ℝ, ℝ) →L[ℝ] ℂ :=
  BoundedContinuousFunction.evalCLM ℝ q ∘L
    SchwartzMap.toBoundedContinuousFunctionCLM ℝ (EuclideanSpace ℝ (Fin n)) ℂ ∘L
    SchwartzMap.fourierTransformCLM ℝ ∘L
    SchwartzMap.compCLMOfContinuousLinearEquiv ℝ (EuclideanSpace.equiv (Fin n) ℝ) ∘L
    SchwartzMap.postcompCLM Complex.ofRealCLM

/-- The plane-wave phase `a ↦ e^{-2πi⟨a, q⟩}`. -/
noncomputable def phase (q : EuclideanSpace ℝ (Fin n)) : Multiplicative (Fin n → ℝ) →* Circle where
  toFun a := 𝐞 (-⟪(EuclideanSpace.equiv (Fin n) ℝ).symm a.toAdd, q⟫_ℝ)
  map_one' := by simp
  map_mul' a b := by
    simp only [toAdd_mul, map_add, inner_add_left, neg_add]
    exact AddChar.map_add_eq_mul _ _ _

/-- Translating a test function multiplies its Fourier amplitude by the plane-wave phase. -/
theorem amplitude_compSubConst (q : EuclideanSpace ℝ (Fin n)) (a : Multiplicative (Fin n → ℝ))
    (f : 𝓢(Fin n → ℝ, ℝ)) :
    amplitude q (f.compSubConstCLM ℝ a.toAdd) = (phase q a : ℂ) * amplitude q f := by
  set e := EuclideanSpace.equiv (Fin n) ℝ
  set g : EuclideanSpace ℝ (Fin n) → ℂ := fun v => (f (e v) : ℂ)
  have h1 : ⇑(SchwartzMap.compCLMOfContinuousLinearEquiv ℝ e
      (SchwartzMap.postcompCLM ofRealCLM (f.compSubConstCLM ℝ a.toAdd))) =
      g ∘ fun v => v + -e.symm a.toAdd := by
    ext v
    simp [g, sub_eq_add_neg]
  have h2 : ⇑(SchwartzMap.compCLMOfContinuousLinearEquiv ℝ e
      (SchwartzMap.postcompCLM ofRealCLM f)) = g := by
    ext v
    simp [g]
  simp only [amplitude, ContinuousLinearMap.coe_comp, Function.comp_apply,
    BoundedContinuousFunction.evalCLM_apply, SchwartzMap.toBoundedContinuousFunctionCLM_apply,
    SchwartzMap.fourierTransformCLM_apply, SchwartzMap.fourier_coe]
  rw [h1, h2]
  refine (congrFun (VectorFourier.fourierIntegral_comp_add_right 𝐞 MeasureTheory.volume
    (innerₗ (EuclideanSpace ℝ (Fin n))) g (-e.symm a.toAdd)) q).trans ?_
  simp [phase, Circle.smul_def, e]
  rfl

/-- Multiplication by a unit complex number, as a unitary operator on `ℂ`. -/
noncomputable def rotation (z : Circle) : ℂ ≃ₗᵢ[ℂ] ℂ where
  toFun x := z * x
  invFun x := (z⁻¹ : Circle) * x
  map_add' x y := mul_add _ _ _
  map_smul' c x := by simp only [smul_eq_mul, RingHom.id_apply]; ring
  left_inv x := by simp
  right_inv x := by simp
  norm_map' x := by simp [Circle.norm_coe]

/-- The unitary representation of the translations on `ℂ² = span{Ω, ψ_q}`: trivial on the vacuum
`Ω = e₀`, the plane-wave phase on the one-particle state `ψ_q = e₁`. -/
noncomputable def translationRep (q : EuclideanSpace ℝ (Fin n)) :
    Multiplicative (Fin n → ℝ) →* (EuclideanSpace ℂ (Fin 2) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin 2)) where
  toFun a := LinearIsometryEquiv.piLpCongrRight 2 ![rotation 1, rotation (phase q a)]
  map_one' := by
    ext v i
    fin_cases i <;> simp [LinearIsometryEquiv.piLpCongrRight_apply, rotation]
  map_mul' a b := by
    ext v i
    fin_cases i <;> simp [LinearIsometryEquiv.piLpCongrRight_apply, rotation, mul_assoc]

/-- The matrix of `Φ(f)` in the basis `(Ω, ψ_q)`: `Φ(f)Ω = z ψ_q`, `Φ(f)ψ_q = conj z Ω`. -/
def fieldMatrix (z : ℂ) : Matrix (Fin 2) (Fin 2) ℂ := !![0, star z; z, 0]

theorem fieldMatrix_isHermitian (z : ℂ) : (fieldMatrix z).IsHermitian :=
  Matrix.IsHermitian.ext fun i j => by fin_cases i <;> fin_cases j <;> simp [fieldMatrix]

/-- The field operator `Φ(f)`, with `z = f̂(q)`. -/
noncomputable def fieldOp (q : EuclideanSpace ℝ (Fin n)) (f : 𝓢(Fin n → ℝ, ℝ)) :
    EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2) :=
  Matrix.toEuclideanLin (fieldMatrix (amplitude q f))

theorem fieldOp_apply_zero (q : EuclideanSpace ℝ (Fin n)) (f : 𝓢(Fin n → ℝ, ℝ))
    (v : EuclideanSpace ℂ (Fin 2)) : fieldOp q f v 0 = star (amplitude q f) * v 1 := by
  simp [fieldOp, fieldMatrix, Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_two]

theorem fieldOp_apply_one (q : EuclideanSpace ℝ (Fin n)) (f : 𝓢(Fin n → ℝ, ℝ))
    (v : EuclideanSpace ℂ (Fin 2)) : fieldOp q f v 1 = amplitude q f * v 0 := by
  simp [fieldOp, fieldMatrix, Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_two]

/-- The vacuum expectation value of `Φ(f₁) Φ(f₂)` is `conj (f̂₁(q)) f̂₂(q)`: the one-particle
state `ψ_q` is the only intermediate state. -/
theorem twoPointFunction_oneParticleField (q : EuclideanSpace ℝ (Fin n))
    (f₁ f₂ : 𝓢(Fin n → ℝ, ℝ)) :
    ⟪(EuclideanSpace.single 0 1 : EuclideanSpace ℂ (Fin 2)),
      fieldOp q f₁ (fieldOp q f₂ (EuclideanSpace.single 0 1))⟫_ℂ =
      star (amplitude q f₁) * amplitude q f₂ := by
  simp [EuclideanSpace.inner_single_left, fieldOp_apply_zero, fieldOp_apply_one]

end QT.Witnesses.Algebra.Vertex.Wightman
