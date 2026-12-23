import Canon.Algebra.Vertex.OperatorFormalism
import Canon.Algebra.Vertex.OperatorFormalism.Sanity
import Mathlib.Analysis.Normed.Lp.Matrix

open Complex ConformalFieldTheory CFT MeasureTheory OperatorFormalismSanity

noncomputable section

namespace QT.Witnesses.Algebra.Vertex.OperatorFormalism

/-- The sigma model with target `Fin 2` on the plane: fields the two constant maps, counting
measure, and the vertex operator of the observable `f : Fin 2 → ℂ` evaluating `f` on the field. -/
def sigmaModel : PathIntegral (Fin 2 → ℂ) ℂ where
  Config := Fin 2
  measure := Measure.count
  vertex f _ φ := f φ

/-- The `n`-point function of the sigma model: `∑_t ∏_i f_i t`. -/
theorem nPointFunction_sigmaModel {n : ℕ} (q : Fin n → Fin 2 → ℂ) (x : Fin n → ℂ) :
    nPointFunction sigmaModel q x = ∑ t, ∏ i, q i t := by
  show ∫ t : Fin 2, ∏ i, q i t ∂Measure.count = _
  rw [integral_fintype]
  · simp
  · exact Integrable.of_finite

/-- Multiplication by a function on `Fin 2`, as an operator on `ℂ²` (the diagonal matrix). -/
def mulHom : (Fin 2 → ℂ) →+* Module.End ℂ E2 :=
  ((Matrix.toLpLinAlgEquiv 2 : Matrix (Fin 2) (Fin 2) ℂ ≃ₐ[ℂ] _).toRingEquiv.toRingHom).comp
    (Matrix.diagonalRingHom (Fin 2) ℂ)

theorem mulHom_apply (f : Fin 2 → ℂ) (ψ : E2) (k : Fin 2) : mulHom f ψ k = f k * ψ k := by
  simp [mulHom, Matrix.mulVec_diagonal]

/-- A radially ordered product of multiplication operators is multiplication by the product. -/
theorem mulHom_prod_ofFn {n : ℕ} (q : Fin n → Fin 2 → ℂ) :
    (List.ofFn fun i => mulHom (q i)).prod = mulHom (∏ i, q i) := by
  rw [show (fun i => mulHom (q i)) = mulHom ∘ q from rfl, ← List.map_ofFn, ← map_list_prod,
    List.prod_ofFn]

/-- The scalar `1/√2`. -/
def invSqrtTwo : ℂ := ((Real.sqrt 2)⁻¹ : ℝ)

theorem invSqrtTwo_mul_self : invSqrtTwo * invSqrtTwo = 1 / 2 := by
  rw [invSqrtTwo, ← ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
  norm_num

/-- The vacuum `(e₀ + e₁)/√2`, the normalised unit of the algebra `ℂ²`. -/
def vacVec : E2 := WithLp.toLp 2 fun _ => invSqrtTwo

theorem inner_vacVec (ψ : E2) : inner ℂ vacVec ψ = invSqrtTwo * (ψ 0 + ψ 1) := by
  simp [vacVec, PiLp.inner_apply, Fin.sum_univ_two, invSqrtTwo]
  ring

theorem norm_vacVec : ‖vacVec‖ = 1 := by
  have h : inner ℂ vacVec vacVec = (1 : ℂ) := by
    rw [inner_vacVec]
    simp only [vacVec]
    change invSqrtTwo * (invSqrtTwo + invSqrtTwo) = 1
    rw [mul_add, invSqrtTwo_mul_self]
    norm_num
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), h]
  simp

/-- The radial quantization of the sigma model: `H = ℂ²`, vacuum `(e₀ + e₁)/√2`, the observable
`f` acting by multiplication by `f` at every point, and the correlator `⟨0| ∏ f_i |0⟩`. -/
def sigmaRQ : RadialQuantization (Fin 2 → ℂ) E2 where
  vacuum := vacVec
  norm_vacuum := norm_vacVec
  op f _ := mulHom f
  corr l := inner ℂ vacVec (mulHom (l.map Prod.fst).prod vacVec)
  corr_eq l _ _ := by
    have h : ∀ L : List ((Fin 2 → ℂ) × ℂ),
        (L.map fun p => mulHom p.1).prod = mulHom (L.map Prod.fst).prod := fun L => by
      rw [map_list_prod, List.map_map]
      rfl
    rw [h, ((List.mergeSort_perm l _).map Prod.fst).prod_eq]

/-- The bra `⟨0| V_f` on a vector: `(f 0 ψ 0 + f 1 ψ 1)/√2`. -/
theorem vacBra_mulHom (f : Fin 2 → ℂ) (ψ : E2) :
    inner ℂ vacVec (mulHom f ψ) = invSqrtTwo * (f 0 * ψ 0 + f 1 * ψ 1) := by
  rw [inner_vacVec, mulHom_apply, mulHom_apply]

/-- The state of the sphere with one hole in the two-point sigma model:
`|Σ⟩ = Z(S²) |0⟩ = 2 |0⟩`, so `⟨0| ∏ V_{f_i} |Σ⟩ = ∑_t ∏_i f_i t`, the correlator on the
sphere. -/
def discState : SurfaceState sigmaModel planeBoundary sigmaRQ where
  state := (2 : ℂ) • (Module.Dual.eval ℂ E2 vacVec).domRestrict sigmaRQ.capBras
  nPointFunction_eq n q z _ _ := by
    change _ = (2 : ℂ) * inner ℂ vacVec ((List.ofFn fun i => mulHom (q i)).prod vacVec)
    rw [nPointFunction_sigmaModel, mulHom_prod_ofFn, vacBra_mulHom, Fin.sum_univ_two]
    simp only [vacVec, Finset.prod_apply]
    linear_combination (-(2 : ℂ) * ((∏ i, q i 0) + ∏ i, q i 1)) * invSqrtTwo_mul_self

/-- The sphere's partition function in the two-point sigma model: `Z(S²) = ⟨0|Σ⟩ = 2`. -/
theorem discState_vacuum :
    discState.state ⟨innerₛₗ ℂ sigmaRQ.vacuum, vacuumBra_mem_capBras sigmaRQ⟩ = 2 := by
  change (2 : ℂ) * inner ℂ vacVec vacVec = 2
  rw [inner_vacVec]
  change (2 : ℂ) * (invSqrtTwo * (invSqrtTwo + invSqrtTwo)) = 2
  linear_combination (4 : ℂ) * invSqrtTwo_mul_self

/-- The density matrix of the sphere with two holes (the cylinder) in the two-point sigma
model: the copairing `ρ = 2 (e₀ ⊗ e₀ + e₁ ⊗ e₁)` of the Frobenius algebra `ℂ²`, so that
`(⟨0| ∏ V_{f_i} ⊗ ⟨0| ∏ V_{g_j}) ρ = ∑_t ∏_i f_i t ∏_j g_j t`, the correlator on the
sphere. -/
def annulusRho : DensityMatrix sigmaModel twoCaps sigmaRQ where
  density := pairingDensity.domRestrict₁₂ sigmaRQ.capBras sigmaRQ.capBras
  nPointFunction_eq m n q z q' z' _ _ _ _ := by
    change _ = pairingDensity
      (innerₛₗ ℂ vacVec ∘ₗ (List.ofFn fun i => mulHom (q i)).prod)
      (innerₛₗ ℂ vacVec ∘ₗ (List.ofFn fun j => mulHom (q' j)).prod)
    rw [nPointFunction_sigmaModel, mulHom_prod_ofFn, mulHom_prod_ofFn]
    simp only [pairingDensity, LinearMap.smul_apply, LinearMap.add_apply, pureDensity_apply,
      LinearMap.comp_apply, innerₛₗ_apply_apply, vacBra_mulHom, Fin.sum_univ_two,
      Fin.prod_univ_add, Fin.append_left, Fin.append_right, Finset.prod_apply, basisVec,
      PiLp.single_apply, smul_eq_mul]
    simp only [Fin.isValue, if_true, one_ne_zero, zero_ne_one, if_false, mul_one, mul_zero,
      add_zero, zero_add]
    linear_combination (-(2 : ℂ) * ((∏ i, q i 0) * (∏ j, q' j 0) +
      (∏ i, q i 1) * (∏ j, q' j 1))) * invSqrtTwo_mul_self

end QT.Witnesses.Algebra.Vertex.OperatorFormalism

