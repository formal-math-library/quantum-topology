/-
Tests for the R-matrix of the unrolled quantum group of `sl(2)` on weight modules.
-/
import Canon.QuantumGroup.UnrolledRMatrix
import Canon.QuantumGroup.UnrolledSimple
import Canon.Lemmas.QuantumGroup.UnrolledRMatrix
import Canon.Lemmas.QuantumGroup.UnrolledHexagon

/-!
# Tests for the R-matrix on weight modules of `U_q^H sl(2)`

* Values: the R-matrix on tensors of weight vectors; on highest and lowest weight vectors it is
  the scalar `q ^ (μ ν / 2)`; to first order it is `q ^ (H ⊗ H / 2) (1 + {1} E ⊗ F)`; explicit
  values on `S_1 ⊗ S_1` and on `S_2 ⊗ S_2`, the latter with the coefficient of `E² ⊗ F²`.
* Properties: the R-matrix is the only operator with these values on tensors of weight vectors;
  followed by the flip, it commutes with the action of the algebra; it is natural and
  invertible; it satisfies the two hexagon identities of a braiding; it is not the identity.
* Outside the range of the sources: for `r = 0` it is zero, and for `r = 1` it is the factor
  `q ^ (H ⊗ H / 2)` alone.
-/

namespace QuantumGroup

namespace UnrolledSl2

namespace WeightModuleB

open CategoryTheory MonoidalCategory
open scoped TensorProduct

variable {r : ℕ} {V W : WeightModuleB r}

/-- The R-matrix is the product of the factor `q ^ (H ⊗ H / 2)` and the sum over `E ^ n ⊗ F ^ n`
that the lemma file builds separately. -/
theorem rMatrix_eq_cartanPart_mul_quasiR (V W : WeightModuleB r) :
    rMatrix V W = cartanPart V W * quasiR V W :=
  rfl

/-- The R-matrix on weight vectors `v` of weight `μ` and `w` of weight `ν`, as a sum of the
vectors `E ^ n v ⊗ F ^ n w`: the term `n` has weights `μ + 2 n` and `ν - 2 n`. -/
theorem rMatrix_tmul_eq_sum {μ ν : ℂ} {v : V.obj.V} {w : W.obj.V}
    (hv : V.obj.ρ H v = μ • v) (hw : W.obj.ρ H w = ν • w) :
    rMatrix V W (v ⊗ₜ[ℂ] w) = ∑ n ∈ Finset.range r,
      (CGP.qBrace r 1 ^ (2 * n) / CGP.qBraceFactorial r n * CGP.qPow r (n * (n - 1) / 2) *
          CGP.qPow r ((μ + 2 * n) * (ν - 2 * n) / 2)) •
        ((V.obj.ρ E ^ n) v ⊗ₜ[ℂ] (W.obj.ρ F ^ n) w) :=
  rOperator_apply_tmul hv hw

/-- The R-matrix is the only operator on `V ⊗ W` with the values of formula (31) on the tensors
of weight vectors: these values define it, since the weight vectors span `V` and `W`. -/
theorem eq_rMatrix_of_apply_tmul {T : Module.End ℂ (V.obj.V ⊗[ℂ] W.obj.V)}
    (hT : ∀ (μ ν : ℂ) (v : V.obj.V) (w : W.obj.V), V.obj.ρ H v = μ • v → W.obj.ρ H w = ν • w →
      T (v ⊗ₜ[ℂ] w) = ∑ n ∈ Finset.range r,
        (CGP.qBrace r 1 ^ (2 * n) / CGP.qBraceFactorial r n * CGP.qPow r (n * (n - 1) / 2) *
            CGP.qPow r ((μ + 2 * n) * (ν - 2 * n) / 2)) •
          ((V.obj.ρ E ^ n) v ⊗ₜ[ℂ] (W.obj.ρ F ^ n) w)) :
    T = rMatrix V W :=
  Module.End.ext_tmul_of_iSup_eigenspace V.iSup_eigenspace W.iSup_eigenspace
    fun μ ν v w hv hw => (hT μ ν v w hv hw).trans (rMatrix_tmul_eq_sum hv hw).symm

/-- On a highest weight vector `v` of weight `μ` and a vector `w` of weight `ν` the R-matrix is
the scalar `q ^ (μ ν / 2)`. -/
theorem rMatrix_apply_tmul_of_E_apply_eq_zero [NeZero r] {μ ν : ℂ} {v : V.obj.V} {w : W.obj.V}
    (hv : V.obj.ρ H v = μ • v) (hw : W.obj.ρ H w = ν • w) (hE : V.obj.ρ E v = 0) :
    rMatrix V W (v ⊗ₜ[ℂ] w) = CGP.qPow r (μ * ν / 2) • (v ⊗ₜ[ℂ] w) :=
  rOperator_apply_tmul_of_E_apply_eq_zero hv hw hE

/-- On a vector `v` of weight `μ` and a lowest weight vector `w` of weight `ν` the R-matrix is
the scalar `q ^ (μ ν / 2)`. -/
theorem rMatrix_apply_tmul_of_F_apply_eq_zero [NeZero r] {μ ν : ℂ} {v : V.obj.V} {w : W.obj.V}
    (hv : V.obj.ρ H v = μ • v) (hw : W.obj.ρ H w = ν • w) (hF : W.obj.ρ F w = 0) :
    rMatrix V W (v ⊗ₜ[ℂ] w) = CGP.qPow r (μ * ν / 2) • (v ⊗ₜ[ℂ] w) :=
  rOperator_apply_tmul_of_F_apply_eq_zero hv hw hF

/-- If `E ^ k` kills the weight vector `v`, the sum in the R-matrix stops at `n = k - 1`. -/
theorem rMatrix_apply_tmul_of_E_pow_apply_eq_zero {k : ℕ} (hk : k ≤ r) {μ ν : ℂ} {v : V.obj.V}
    {w : W.obj.V} (hv : V.obj.ρ H v = μ • v) (hw : W.obj.ρ H w = ν • w)
    (hE : (V.obj.ρ E ^ k) v = 0) :
    rMatrix V W (v ⊗ₜ[ℂ] w) = ∑ n ∈ Finset.range k,
      (CGP.qBrace r 1 ^ (2 * n) / CGP.qBraceFactorial r n * CGP.qPow r (n * (n - 1) / 2) *
          CGP.qPow r ((μ + 2 * n) * (ν - 2 * n) / 2)) •
        ((V.obj.ρ E ^ n) v ⊗ₜ[ℂ] (W.obj.ρ F ^ n) w) := by
  rw [rMatrix_tmul_eq_sum hv hw]
  symm
  refine Finset.sum_subset (Finset.range_subset_range.2 hk) fun n _ hn => ?_
  rw [Finset.mem_range, not_lt] at hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  have h0 : (V.obj.ρ E ^ (k + m)) v = 0 := by
    rw [add_comm, pow_add, Module.End.mul_apply, hE, map_zero]
  rw [h0, TensorProduct.zero_tmul, smul_zero]

/-- To first order the R-matrix is `q ^ (H ⊗ H / 2) (1 + {1} E ⊗ F)`: on weight vectors `v`, `w`
of weights `μ`, `ν` with `E ^ 2 v = 0`,
`R (v ⊗ w) = q ^ (μ ν / 2) v ⊗ w + {1} q ^ ((μ + 2) (ν - 2) / 2) E v ⊗ F w`. -/
theorem rMatrix_apply_tmul_of_E_sq_apply_eq_zero (hr : 1 < r) {μ ν : ℂ} {v : V.obj.V}
    {w : W.obj.V} (hv : V.obj.ρ H v = μ • v) (hw : W.obj.ρ H w = ν • w)
    (hE : (V.obj.ρ E ^ 2) v = 0) :
    rMatrix V W (v ⊗ₜ[ℂ] w) = CGP.qPow r (μ * ν / 2) • (v ⊗ₜ[ℂ] w) +
      (CGP.qBrace r 1 * CGP.qPow r ((μ + 2) * (ν - 2) / 2)) •
        (V.obj.ρ E v ⊗ₜ[ℂ] W.obj.ρ F w) := by
  rw [rMatrix_apply_tmul_of_E_pow_apply_eq_zero hr hv hw hE, Finset.sum_range_succ,
    Finset.sum_range_one]
  have h1 : CGP.qBraceFactorial r 1 = CGP.qBrace r 1 := by
    rw [CGP.QBraceFactorial.succ, CGP.QBraceFactorial.zero]
    simp
  have h2 : CGP.qBrace r 1 ^ 2 / CGP.qBrace r 1 = CGP.qBrace r 1 := by
    rw [pow_two, mul_self_div_self]
  simp [CGP.QBraceFactorial.zero, CGP.QPow.zero, h1, h2]


/-- The R-matrix on `S_1 ⊗ S_1`, for the basis `v_0`, `v_1` of the two-dimensional module `S_1`
with weights `1`, `-1`: `R (v_1 ⊗ v_0) = q ^ (-1/2) (v_1 ⊗ v_0 + {1} v_0 ⊗ v_1)`. -/
theorem rMatrix_standardModule_one (hr : 1 < r) :
    rMatrix (standardModule r ⟨1, hr⟩) (standardModule r ⟨1, hr⟩)
        ((Pi.single 1 1 : Fin 2 → ℂ) ⊗ₜ[ℂ] (Pi.single 0 1 : Fin 2 → ℂ)) =
      CGP.qPow r (-1 / 2) • ((Pi.single 1 1 : Fin 2 → ℂ) ⊗ₜ[ℂ] (Pi.single 0 1 : Fin 2 → ℂ) +
        CGP.qBrace r 1 • ((Pi.single 0 1 : Fin 2 → ℂ) ⊗ₜ[ℂ] (Pi.single 1 1 : Fin 2 → ℂ))) := by
  obtain ⟨hH0, hH1, hE1, hE0, hF0⟩ := standardModule_one_actions hr
  have hE2 : ((standardModule r ⟨1, hr⟩).obj.ρ E ^ 2) (Pi.single 1 1 : Fin 2 → ℂ) = 0 := by
    rw [pow_two, Module.End.mul_apply, hE1, hE0]
  rw [rMatrix_apply_tmul_of_E_sq_apply_eq_zero hr hH1 hH0 hE2, hE1, hF0, smul_add, smul_smul]
  have e1 : (-1 : ℂ) * 1 / 2 = -1 / 2 := by norm_num
  have e2 : ((-1 : ℂ) + 2) * (1 - 2) / 2 = -1 / 2 := by norm_num
  rw [e1, e2, mul_comm]

/-- The R-matrix followed by the flip of the two factors commutes with the action of the
unrolled quantum group: it is a morphism `V ⊗ W → W ⊗ V`. -/
theorem comm_comp_rMatrix_isRepHom (V W : WeightModuleB r) :
    Hopf.IsRepHom (Hopf.tensorRep V.obj.ρ W.obj.ρ) (Hopf.tensorRep W.obj.ρ V.obj.ρ)
      ((TensorProduct.comm ℂ V.obj.V W.obj.V).toLinearMap ∘ₗ rMatrix V W) :=
  isRepHom_comm_comp_rOperator V W

/-- The R-matrix is natural: it commutes with the tensor product of two morphisms. -/
theorem rMatrix_natural {V' W' : WeightModuleB r} {g : V.obj.V →ₗ[ℂ] V'.obj.V}
    {f : W.obj.V →ₗ[ℂ] W'.obj.V} (hg : Hopf.IsRepHom V.obj.ρ V'.obj.ρ g)
    (hf : Hopf.IsRepHom W.obj.ρ W'.obj.ρ f) :
    TensorProduct.map g f ∘ₗ rMatrix V W = rMatrix V' W' ∘ₗ TensorProduct.map g f :=
  map_comp_rOperator hg hf

/-- The R-matrix is invertible when `r ≠ 0`. -/
theorem rMatrix_isUnit [NeZero r] (V W : WeightModuleB r) : IsUnit (rMatrix V W) :=
  isUnit_rOperator V W

/-- The first hexagon identity of a braiding, for the R-matrix followed by the flip `τ`: on
`X ⊗ (Y ⊗ Z)` the map `τ ∘ R` of `X` and `Y ⊗ Z` is `τ ∘ R` of `X` and `Y` on the first two
factors, followed by `τ ∘ R` of `X` and `Z` on the last two. -/
theorem rMatrix_hexagon_forward [NeZero r] (X Y Z : WeightModuleB r) :
    (TensorProduct.assoc ℂ Y.obj.V Z.obj.V X.obj.V).toLinearMap ∘ₗ
        ((TensorProduct.comm ℂ X.obj.V (Y.obj.V ⊗[ℂ] Z.obj.V)).toLinearMap ∘ₗ
          rMatrix X (Y ⊗ Z)) ∘ₗ
        (TensorProduct.assoc ℂ X.obj.V Y.obj.V Z.obj.V).toLinearMap =
      TensorProduct.map LinearMap.id
          ((TensorProduct.comm ℂ X.obj.V Z.obj.V).toLinearMap ∘ₗ rMatrix X Z) ∘ₗ
        (TensorProduct.assoc ℂ Y.obj.V X.obj.V Z.obj.V).toLinearMap ∘ₗ
        TensorProduct.map ((TensorProduct.comm ℂ X.obj.V Y.obj.V).toLinearMap ∘ₗ rMatrix X Y)
          LinearMap.id :=
  hexagon_forward_linear X Y Z

/-- The second hexagon identity of a braiding, for the R-matrix followed by the flip `τ`: on
`(X ⊗ Y) ⊗ Z` the map `τ ∘ R` of `X ⊗ Y` and `Z` is `τ ∘ R` of `Y` and `Z` on the last two
factors, followed by `τ ∘ R` of `X` and `Z` on the first two. -/
theorem rMatrix_hexagon_reverse [NeZero r] (X Y Z : WeightModuleB r) :
    (TensorProduct.assoc ℂ Z.obj.V X.obj.V Y.obj.V).symm.toLinearMap ∘ₗ
        ((TensorProduct.comm ℂ (X.obj.V ⊗[ℂ] Y.obj.V) Z.obj.V).toLinearMap ∘ₗ
          rMatrix (X ⊗ Y) Z) ∘ₗ
        (TensorProduct.assoc ℂ X.obj.V Y.obj.V Z.obj.V).symm.toLinearMap =
      TensorProduct.map ((TensorProduct.comm ℂ X.obj.V Z.obj.V).toLinearMap ∘ₗ rMatrix X Z)
          LinearMap.id ∘ₗ
        (TensorProduct.assoc ℂ X.obj.V Z.obj.V Y.obj.V).symm.toLinearMap ∘ₗ
        TensorProduct.map LinearMap.id
          ((TensorProduct.comm ℂ Y.obj.V Z.obj.V).toLinearMap ∘ₗ rMatrix Y Z) :=
  hexagon_reverse_linear X Y Z

/-- For `r = 0`, outside the range of the sources, the sum is empty and the operator is zero. -/
theorem rMatrix_zero (V W : WeightModuleB 0) : rMatrix V W = 0 := by
  simp [rMatrix]

/-- For `r = 1`, outside the range of the sources, only the term `n = 0` of the sum is left: on
weight vectors `v` of weight `μ` and `w` of weight `ν` the R-matrix is the scalar
`q ^ (μ ν / 2)`, as the operator `q ^ (H ⊗ H / 2)` is. -/
theorem rMatrix_one_apply_tmul {V W : WeightModuleB 1} {μ ν : ℂ} {v : V.obj.V} {w : W.obj.V}
    (hv : V.obj.ρ H v = μ • v) (hw : W.obj.ρ H w = ν • w) :
    rMatrix V W (v ⊗ₜ[ℂ] w) = CGP.qPow 1 (μ * ν / 2) • (v ⊗ₜ[ℂ] w) := by
  rw [rMatrix_tmul_eq_sum hv hw]
  simp [CGP.qBraceFactorial, CGP.QPow.zero]

/-- The R-matrix is not the identity: on `S_1 ⊗ S_1` it does not fix `v_1 ⊗ v_0`. -/
theorem rMatrix_standardModule_one_ne_one (hr : 1 < r) :
    rMatrix (standardModule r ⟨1, hr⟩) (standardModule r ⟨1, hr⟩) ≠ 1 := by
  intro h
  have h1 := rMatrix_standardModule_one hr
  rw [h, Module.End.one_apply] at h1
  have h2 := congrArg ((TensorProduct.lid ℂ ℂ).toLinearMap ∘ₗ
    TensorProduct.map (LinearMap.proj (0 : Fin 2)) (LinearMap.proj (1 : Fin 2))) h1
  simp at h2
  rcases h2 with h2 | h2
  · exact CGP.QPow.ne_zero r _ h2
  · exact CGP.QBrace.one_ne_zero hr h2

/-- The R-matrix on `S_2 ⊗ S_2`, for the basis `v_0`, `v_1`, `v_2` of the three-dimensional
module `S_2` with weights `2`, `0`, `-2`:
`R (v_2 ⊗ v_0) = q ^ (-2) v_2 ⊗ v_0 + {2} v_1 ⊗ v_1 + {1}{2} q ^ (-1) v_0 ⊗ v_2`. -/
theorem rMatrix_standardModule_two (hr : 2 < r) :
    rMatrix (standardModule r ⟨2, hr⟩) (standardModule r ⟨2, hr⟩)
        ((Pi.single 2 1 : Fin 3 → ℂ) ⊗ₜ[ℂ] (Pi.single 0 1 : Fin 3 → ℂ)) =
      CGP.qPow r (-2) • ((Pi.single 2 1 : Fin 3 → ℂ) ⊗ₜ[ℂ] (Pi.single 0 1 : Fin 3 → ℂ)) +
        CGP.qBrace r 2 • ((Pi.single 1 1 : Fin 3 → ℂ) ⊗ₜ[ℂ] (Pi.single 1 1 : Fin 3 → ℂ)) +
        (CGP.qBrace r 1 * CGP.qBrace r 2 * CGP.qPow r (-1)) •
          ((Pi.single 0 1 : Fin 3 → ℂ) ⊗ₜ[ℂ] (Pi.single 2 1 : Fin 3 → ℂ)) := by
  obtain ⟨hH0, hH2, hE2, hE1, hE0, hF0, hF1⟩ := standardModule_two_actions hr
  have hb1 := CGP.QBrace.one_ne_zero (Nat.lt_of_succ_lt hr)
  have hb2 : CGP.qBrace r 2 ≠ 0 := by
    have := CGP.QBrace.natCast_ne_zero (r := r) (j := 2) (by norm_num) hr
    simpa using this
  have hE3 : ((standardModule r ⟨2, hr⟩).obj.ρ E ^ 3) (Pi.single 2 1 : Fin 3 → ℂ) = 0 := by
    rw [pow_succ, pow_two, Module.End.mul_apply, Module.End.mul_apply, hE2, map_smul, hE1,
      map_smul, map_smul, hE0, smul_zero, smul_zero]
  have hf1 : CGP.qBraceFactorial r 1 = CGP.qBrace r 1 := by
    rw [CGP.QBraceFactorial.succ, CGP.QBraceFactorial.zero]
    simp
  have hf2 : CGP.qBraceFactorial r 2 = CGP.qBrace r 1 * CGP.qBrace r 2 := by
    rw [CGP.QBraceFactorial.succ, hf1]
    norm_num
  have t0 : (CGP.qBrace r 1 ^ (2 * 0) / CGP.qBraceFactorial r 0 *
        CGP.qPow r (((0 : ℕ) : ℂ) * (((0 : ℕ) : ℂ) - 1) / 2) *
        CGP.qPow r ((-2 + 2 * ((0 : ℕ) : ℂ)) * (2 - 2 * ((0 : ℕ) : ℂ)) / 2)) •
      (((standardModule r ⟨2, hr⟩).obj.ρ E ^ 0) (Pi.single 2 1 : Fin 3 → ℂ) ⊗ₜ[ℂ]
        ((standardModule r ⟨2, hr⟩).obj.ρ F ^ 0) (Pi.single 0 1 : Fin 3 → ℂ)) =
      CGP.qPow r (-2) • ((Pi.single 2 1 : Fin 3 → ℂ) ⊗ₜ[ℂ] (Pi.single 0 1 : Fin 3 → ℂ)) := by
    have e : CGP.qPow r ((-2 + 2 * ((0 : ℕ) : ℂ)) * (2 - 2 * ((0 : ℕ) : ℂ)) / 2) =
        CGP.qPow r (-2) := CGP.QPow.congr r (by norm_num)
    rw [e]
    simp [CGP.QBraceFactorial.zero, CGP.QPow.zero]
  have t1 : (CGP.qBrace r 1 ^ (2 * 1) / CGP.qBraceFactorial r 1 *
        CGP.qPow r (((1 : ℕ) : ℂ) * (((1 : ℕ) : ℂ) - 1) / 2) *
        CGP.qPow r ((-2 + 2 * ((1 : ℕ) : ℂ)) * (2 - 2 * ((1 : ℕ) : ℂ)) / 2)) •
      (((standardModule r ⟨2, hr⟩).obj.ρ E ^ 1) (Pi.single 2 1 : Fin 3 → ℂ) ⊗ₜ[ℂ]
        ((standardModule r ⟨2, hr⟩).obj.ρ F ^ 1) (Pi.single 0 1 : Fin 3 → ℂ)) =
      CGP.qBrace r 2 • ((Pi.single 1 1 : Fin 3 → ℂ) ⊗ₜ[ℂ] (Pi.single 1 1 : Fin 3 → ℂ)) := by
    have e : CGP.qPow r ((-2 + 2 * ((1 : ℕ) : ℂ)) * (2 - 2 * ((1 : ℕ) : ℂ)) / 2) = 1 :=
      (CGP.QPow.congr r (by norm_num)).trans (CGP.QPow.zero r)
    have e' : CGP.qPow r (((1 : ℕ) : ℂ) * (((1 : ℕ) : ℂ) - 1) / 2) = 1 :=
      (CGP.QPow.congr r (by norm_num)).trans (CGP.QPow.zero r)
    rw [e, e', hf1, pow_one, pow_one, hE2, hF0, ← TensorProduct.smul_tmul', smul_smul]
    congr 1
    field_simp
  have t2 : (CGP.qBrace r 1 ^ (2 * 2) / CGP.qBraceFactorial r 2 *
        CGP.qPow r (((2 : ℕ) : ℂ) * (((2 : ℕ) : ℂ) - 1) / 2) *
        CGP.qPow r ((-2 + 2 * ((2 : ℕ) : ℂ)) * (2 - 2 * ((2 : ℕ) : ℂ)) / 2)) •
      (((standardModule r ⟨2, hr⟩).obj.ρ E ^ 2) (Pi.single 2 1 : Fin 3 → ℂ) ⊗ₜ[ℂ]
        ((standardModule r ⟨2, hr⟩).obj.ρ F ^ 2) (Pi.single 0 1 : Fin 3 → ℂ)) =
      (CGP.qBrace r 1 * CGP.qBrace r 2 * CGP.qPow r (-1)) •
        ((Pi.single 0 1 : Fin 3 → ℂ) ⊗ₜ[ℂ] (Pi.single 2 1 : Fin 3 → ℂ)) := by
    have e : CGP.qPow r (((2 : ℕ) : ℂ) * (((2 : ℕ) : ℂ) - 1) / 2) *
        CGP.qPow r ((-2 + 2 * ((2 : ℕ) : ℂ)) * (2 - 2 * ((2 : ℕ) : ℂ)) / 2) =
        CGP.qPow r (-1) := by
      rw [← CGP.QPow.add]
      exact CGP.QPow.congr r (by norm_num)
    rw [mul_assoc, e, hf2, pow_two, pow_two, Module.End.mul_apply, Module.End.mul_apply, hE2,
      map_smul, hE1, hF0, hF1, smul_smul, ← TensorProduct.smul_tmul', smul_smul]
    congr 1
    field_simp
  rw [rMatrix_apply_tmul_of_E_pow_apply_eq_zero hr hH2 hH0 hE3, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one, t0, t1, t2]

end WeightModuleB

end UnrolledSl2

end QuantumGroup
