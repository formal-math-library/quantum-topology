/-
Tests for the braiding of the weight modules of the unrolled quantum group of `sl(2)`.
-/
import Canon.QuantumGroup.UnrolledBraiding

/-!
# Tests for the braiding of weight modules of `U_q^H sl(2)`

* Values: the braiding on tensors of weight vectors; on a highest weight vector in the first
  factor or a lowest weight vector in the second it is `q ^ (μ ν / 2)` times the flip, and its
  inverse is `q ^ (-μ ν / 2)` times the flip; explicit values on `S_1 ⊗ S_1` and on the
  one-dimensional modules.
* The braiding is not a symmetry: for every `r ≥ 2` its square on `S_1 ⊗ S_1` is not the
  identity.
* Outside the range of the source: for `r = 1` the braiding is `q ^ (μ ν / 2)` times the flip on
  all weight vectors.
-/

namespace QuantumGroup

namespace UnrolledSl2

namespace WeightModuleB

open scoped TensorProduct

open CategoryTheory MonoidalCategory

variable {r : ℕ} [NeZero r] {V W : WeightModuleB r}

/-- The linear map under the braiding of `V` and `W` is the R-matrix of `V ⊗ W` followed by the
flip of the two factors. -/
theorem braiding_hom_eq_comm_comp_rMatrix (V W : WeightModuleB r) :
    (β_ V W).hom.hom.1 = (TensorProduct.comm ℂ V.obj.V W.obj.V).toLinearMap ∘ₗ rMatrix V W :=
  rfl

/-- The braiding on weight vectors `v` of weight `μ` and `w` of weight `ν`, as a sum of the
vectors `F ^ n w ⊗ E ^ n v`. -/
theorem braiding_hom_tmul_eq_sum {μ ν : ℂ} {v : V.obj.V} {w : W.obj.V}
    (hv : V.obj.ρ H v = μ • v) (hw : W.obj.ρ H w = ν • w) :
    (β_ V W).hom.hom.1 (v ⊗ₜ[ℂ] w) = ∑ n ∈ Finset.range r,
      (CGP.qBrace r 1 ^ (2 * n) / CGP.qBraceFactorial r n * CGP.qPow r (n * (n - 1) / 2) *
          CGP.qPow r ((μ + 2 * n) * (ν - 2 * n) / 2)) •
        ((W.obj.ρ F ^ n) w ⊗ₜ[ℂ] (V.obj.ρ E ^ n) v) := by
  change (TensorProduct.comm ℂ V.obj.V W.obj.V) (rMatrix V W (v ⊗ₜ[ℂ] w)) = _
  rw [rMatrix_apply_tmul hv hw, map_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [map_smul, TensorProduct.comm_tmul]
  rfl

/-- On a highest weight vector `v` of weight `μ` and a vector `w` of weight `ν` the braiding is
`c (v ⊗ w) = q ^ (μ ν / 2) w ⊗ v`. -/
theorem braiding_hom_tmul_of_E_apply_eq_zero {μ ν : ℂ} {v : V.obj.V} {w : W.obj.V}
    (hv : V.obj.ρ H v = μ • v) (hw : W.obj.ρ H w = ν • w) (hE : V.obj.ρ E v = 0) :
    (β_ V W).hom.hom.1 (v ⊗ₜ[ℂ] w) = CGP.qPow r (μ * ν / 2) • (w ⊗ₜ[ℂ] v) := by
  change (TensorProduct.comm ℂ V.obj.V W.obj.V) (rOperator V W (v ⊗ₜ[ℂ] w)) = _
  rw [rOperator_apply_tmul_of_E_apply_eq_zero hv hw hE, map_smul, TensorProduct.comm_tmul]

/-- On a vector `v` of weight `μ` and a lowest weight vector `w` of weight `ν` the braiding is
`c (v ⊗ w) = q ^ (μ ν / 2) w ⊗ v`. -/
theorem braiding_hom_tmul_of_F_apply_eq_zero {μ ν : ℂ} {v : V.obj.V} {w : W.obj.V}
    (hv : V.obj.ρ H v = μ • v) (hw : W.obj.ρ H w = ν • w) (hF : W.obj.ρ F w = 0) :
    (β_ V W).hom.hom.1 (v ⊗ₜ[ℂ] w) = CGP.qPow r (μ * ν / 2) • (w ⊗ₜ[ℂ] v) := by
  change (TensorProduct.comm ℂ V.obj.V W.obj.V) (rOperator V W (v ⊗ₜ[ℂ] w)) = _
  rw [rOperator_apply_tmul_of_F_apply_eq_zero hv hw hF, map_smul, TensorProduct.comm_tmul]

/-- For `r = 1`, outside the range of the source, the braiding on weight vectors `v` of weight
`μ` and `w` of weight `ν` is `c (v ⊗ w) = q ^ (μ ν / 2) w ⊗ v`. -/
theorem braiding_hom_one_tmul {V W : WeightModuleB 1} {μ ν : ℂ} {v : V.obj.V} {w : W.obj.V}
    (hv : V.obj.ρ H v = μ • v) (hw : W.obj.ρ H w = ν • w) :
    (β_ V W).hom.hom.1 (v ⊗ₜ[ℂ] w) = CGP.qPow 1 (μ * ν / 2) • (w ⊗ₜ[ℂ] v) := by
  rw [braiding_hom_tmul_eq_sum hv hw]
  simp [CGP.qBraceFactorial, CGP.QPow.zero]

/-- The inverse of the braiding of `W` and `V` on `v ⊗ w`, for a vector `v` of weight `μ` and a
highest weight vector `w` of weight `ν`: `c⁻¹ (v ⊗ w) = q ^ (-μ ν / 2) w ⊗ v`. -/
theorem braiding_inv_tmul_of_E_apply_eq_zero {μ ν : ℂ} {v : V.obj.V} {w : W.obj.V}
    (hv : V.obj.ρ H v = μ • v) (hw : W.obj.ρ H w = ν • w) (hE : W.obj.ρ E w = 0) :
    (β_ W V).inv.hom.1 (v ⊗ₜ[ℂ] w) = CGP.qPow r (-(μ * ν / 2)) • (w ⊗ₜ[ℂ] v) := by
  change (rMatrixEquiv W V).symm ((TensorProduct.comm ℂ W.obj.V V.obj.V).symm (v ⊗ₜ[ℂ] w)) = _
  rw [TensorProduct.comm_symm_tmul, LinearEquiv.symm_apply_eq, map_smul]
  change _ = CGP.qPow r (-(μ * ν / 2)) • rOperator W V (w ⊗ₜ[ℂ] v)
  rw [rOperator_apply_tmul_of_E_apply_eq_zero hw hv hE, smul_smul, mul_comm ν μ, mul_comm,
    CGP.QPow.mul_neg, one_smul]

/-- The braiding on `S_1 ⊗ S_1`, for the basis `v_0`, `v_1` of the two-dimensional module `S_1`
with weights `1`, `-1`: `c (v_1 ⊗ v_0) = q ^ (-1/2) (v_0 ⊗ v_1 + {1} v_1 ⊗ v_0)`. -/
theorem braiding_standardModule_one (hr : 1 < r) :
    (β_ (standardModule r ⟨1, hr⟩) (standardModule r ⟨1, hr⟩)).hom.hom.1
        ((Pi.single 1 1 : Fin 2 → ℂ) ⊗ₜ[ℂ] (Pi.single 0 1 : Fin 2 → ℂ)) =
      CGP.qPow r (-1 / 2) • ((Pi.single 0 1 : Fin 2 → ℂ) ⊗ₜ[ℂ] (Pi.single 1 1 : Fin 2 → ℂ) +
        CGP.qBrace r 1 • ((Pi.single 1 1 : Fin 2 → ℂ) ⊗ₜ[ℂ] (Pi.single 0 1 : Fin 2 → ℂ))) := by
  obtain ⟨hH0, hH1, hE1, hE0, hF0⟩ := standardModule_one_actions hr
  have hr2 : Finset.range 2 ⊆ Finset.range r := Finset.range_subset_range.2 hr
  have hb := CGP.QBrace.one_ne_zero hr
  have hf1 : CGP.qBraceFactorial r 1 = CGP.qBrace r 1 := by
    rw [CGP.QBraceFactorial.succ, CGP.QBraceFactorial.zero]
    simp
  have t0 : (CGP.qBrace r 1 ^ (2 * 0) / CGP.qBraceFactorial r 0 *
        CGP.qPow r (((0 : ℕ) : ℂ) * (((0 : ℕ) : ℂ) - 1) / 2) *
        CGP.qPow r ((-1 + 2 * ((0 : ℕ) : ℂ)) * (1 - 2 * ((0 : ℕ) : ℂ)) / 2)) •
      (((standardModule r ⟨1, hr⟩).obj.ρ F ^ 0) (Pi.single 0 1 : Fin 2 → ℂ) ⊗ₜ[ℂ]
        ((standardModule r ⟨1, hr⟩).obj.ρ E ^ 0) (Pi.single 1 1 : Fin 2 → ℂ)) =
      CGP.qPow r (-1 / 2) • ((Pi.single 0 1 : Fin 2 → ℂ) ⊗ₜ[ℂ] (Pi.single 1 1 : Fin 2 → ℂ)) := by
    have e : CGP.qPow r ((-1 + 2 * ((0 : ℕ) : ℂ)) * (1 - 2 * ((0 : ℕ) : ℂ)) / 2) =
        CGP.qPow r (-1 / 2) := CGP.QPow.congr r (by norm_num)
    rw [e]
    simp [CGP.QBraceFactorial.zero, CGP.QPow.zero]
  have t1 : (CGP.qBrace r 1 ^ (2 * 1) / CGP.qBraceFactorial r 1 *
        CGP.qPow r (((1 : ℕ) : ℂ) * (((1 : ℕ) : ℂ) - 1) / 2) *
        CGP.qPow r ((-1 + 2 * ((1 : ℕ) : ℂ)) * (1 - 2 * ((1 : ℕ) : ℂ)) / 2)) •
      (((standardModule r ⟨1, hr⟩).obj.ρ F ^ 1) (Pi.single 0 1 : Fin 2 → ℂ) ⊗ₜ[ℂ]
        ((standardModule r ⟨1, hr⟩).obj.ρ E ^ 1) (Pi.single 1 1 : Fin 2 → ℂ)) =
      (CGP.qPow r (-1 / 2) * CGP.qBrace r 1) •
        ((Pi.single 1 1 : Fin 2 → ℂ) ⊗ₜ[ℂ] (Pi.single 0 1 : Fin 2 → ℂ)) := by
    have e : CGP.qPow r ((-1 + 2 * ((1 : ℕ) : ℂ)) * (1 - 2 * ((1 : ℕ) : ℂ)) / 2) =
        CGP.qPow r (-1 / 2) := CGP.QPow.congr r (by norm_num)
    have e' : CGP.qPow r (((1 : ℕ) : ℂ) * (((1 : ℕ) : ℂ) - 1) / 2) = 1 :=
      (CGP.QPow.congr r (by norm_num)).trans (CGP.QPow.zero r)
    rw [e, e', hf1, pow_one, pow_one, hE1, hF0]
    congr 1
    field_simp
  rw [braiding_hom_tmul_eq_sum hH1 hH0, ← Finset.sum_subset hr2, Finset.sum_range_succ,
    Finset.sum_range_one, t0, t1, smul_add, smul_smul]
  intro n _ hn
  rw [Finset.mem_range, not_lt] at hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  have h0 : ((standardModule r ⟨1, hr⟩).obj.ρ E ^ (2 + m)) (Pi.single 1 1 : Fin 2 → ℂ) = 0 := by
    rw [add_comm, pow_add, pow_two, Module.End.mul_apply, Module.End.mul_apply, hE1, hE0,
      map_zero]
  rw [h0, TensorProduct.tmul_zero, smul_zero]

/-- The braiding of the one-dimensional modules of weights `k r` and `l r` is the scalar
`q ^ (k l r² / 2)` times the flip. -/
theorem braiding_oneDimModule (k l : ℤ) :
    (β_ (oneDimModule r k) (oneDimModule r l)).hom.hom.1
        ((Pi.single 0 1 : Fin 1 → ℂ) ⊗ₜ[ℂ] (Pi.single 0 1 : Fin 1 → ℂ)) =
      CGP.qPow r ((k : ℂ) * r * ((l : ℂ) * r) / 2) •
        ((Pi.single 0 1 : Fin 1 → ℂ) ⊗ₜ[ℂ] (Pi.single 0 1 : Fin 1 → ℂ)) := by
  obtain ⟨hHk, hEk, -⟩ := oneDimModule_actions (r := r) k
  obtain ⟨hHl, -, -⟩ := oneDimModule_actions (r := r) l
  exact braiding_hom_tmul_of_E_apply_eq_zero hHk hHl hEk

/-- The braiding is not a symmetry: for every `r ≥ 2` the square of the braiding of the
two-dimensional module `S_1` with itself multiplies `v_0 ⊗ v_0` by `q`, which is not `1`. -/
theorem braiding_comp_braiding_ne_id (hr : 1 < r) :
    (β_ (standardModule r ⟨1, hr⟩) (standardModule r ⟨1, hr⟩)).hom ≫
        (β_ (standardModule r ⟨1, hr⟩) (standardModule r ⟨1, hr⟩)).hom ≠
      𝟙 (standardModule r ⟨1, hr⟩ ⊗ standardModule r ⟨1, hr⟩) := by
  intro h
  obtain ⟨hH0, -, -, hE0, -⟩ := standardModule_one_actions hr
  have h1 := braiding_hom_tmul_of_E_apply_eq_zero hH0 hH0 hE0
  have h2 : (β_ (standardModule r ⟨1, hr⟩) (standardModule r ⟨1, hr⟩)).hom.hom.1
      ((β_ (standardModule r ⟨1, hr⟩) (standardModule r ⟨1, hr⟩)).hom.hom.1
        ((Pi.single 0 1 : Fin 2 → ℂ) ⊗ₜ[ℂ] (Pi.single 0 1 : Fin 2 → ℂ))) =
      (Pi.single 0 1 : Fin 2 → ℂ) ⊗ₜ[ℂ] (Pi.single 0 1 : Fin 2 → ℂ) :=
    congrArg (fun f => f.hom.1 ((Pi.single 0 1 : Fin 2 → ℂ) ⊗ₜ[ℂ] (Pi.single 0 1 : Fin 2 → ℂ))) h
  rw [h1, map_smul, h1, smul_smul, ← CGP.QPow.add] at h2
  have h3 := congrArg ((TensorProduct.lid ℂ ℂ).toLinearMap ∘ₗ
    TensorProduct.map (LinearMap.proj (0 : Fin 2)) (LinearMap.proj (0 : Fin 2))) h2
  simp only [map_smul, LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.proj_apply,
    Pi.single_eq_same, LinearEquiv.coe_coe, TensorProduct.lid_tmul, smul_eq_mul, mul_one] at h3
  unfold CGP.qPow at h3
  rw [Complex.exp_eq_one_iff] at h3
  obtain ⟨n, hn⟩ := h3
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  have hr0 : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne r)
  have h4 : (1 : ℂ) = 2 * (r * n) := by
    field_simp at hn
    linear_combination hn / 2
  have h5 : (1 : ℤ) = 2 * (r * n) := by exact_mod_cast h4
  exact absurd (Dvd.intro _ h5.symm) (by norm_num)

end WeightModuleB

end UnrolledSl2

end QuantumGroup
