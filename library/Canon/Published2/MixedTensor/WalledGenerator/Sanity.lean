/-
Tests for the contraction operator on mixed tensors of a super vector space.
-/
import Canon.Lemmas.LieSuper.Supertrace
import Canon.Published2.MixedTensor.WalledGenerator

/-!
# Tests for the contraction operator on mixed tensors of a super vector space

The value on `x ⊗ φ`; the square is the superdimension times the operator; on the linear operators
on `V` it is `f ↦ str f • 1`; without odd vectors it is `coev ∘ ev` for the ordinary evaluation; on
an odd line it is `-1`.
-/

namespace Published2.MixedTensor.WalledGeneratorSanity

open scoped TensorProduct

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  (S : SuperVectorSpace K V)

/-- Value. For `x` of degree `i` the tensor `x ⊗ φ` has the contraction `(-1)^i φ(x)`. -/
theorem walledGenerator_tmul {i : ZMod 2} {x : V} (hx : x ∈ S.part i) (φ : Module.Dual K V) :
    walledGenerator S (x ⊗ₜ φ) = ((-1) ^ i.val * φ x) • coevaluation K V 1 := by
  simp only [walledGenerator, LinearMap.comp_apply, LinearMap.rTensor_tmul,
    LieSuper.parityOperator_apply_of_mem S.part S.isCompl hx]
  rw [← map_smul, contractRight_apply, map_smul, smul_eq_mul, smul_eq_mul, mul_one]

/-- The linear operator on `V` that belongs to an element of `V ⊗ V*`: `x ⊗ φ` belongs to the
operator `v ↦ φ(v) x`. -/
noncomputable def toEnd : V ⊗[K] Module.Dual K V →ₗ[K] Module.End K V :=
  dualTensorHom K V V ∘ₗ (TensorProduct.comm K V (Module.Dual K V)).toLinearMap

/-- The canonical element belongs to the identity. -/
theorem toEnd_coevaluation : toEnd (coevaluation K V 1) = 1 := by
  refine LinearMap.ext fun v => ?_
  rw [coevaluation_apply_one]
  simp only [toEnd, map_sum, LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.comm_tmul,
    LinearMap.sum_apply, dualTensorHom_apply]
  exact (Module.Basis.ofVectorSpace K V).sum_repr v

/-- Value. The contraction of an element of `V ⊗ V*` is the supertrace of its linear operator. -/
theorem walledGenerator_apply (t : V ⊗[K] Module.Dual K V) :
    walledGenerator S t = LieSuper.supertrace S.part S.isCompl (toEnd t) • coevaluation K V 1 := by
  have h : walledGenerator S =
      (LieSuper.supertrace S.part S.isCompl ∘ₗ toEnd).smulRight (coevaluation K V 1) := by
    refine TensorProduct.ext' fun x φ => ?_
    have h1 : LieSuper.parityOperator S.part S.isCompl * toEnd (x ⊗ₜ[K] φ) =
        dualTensorHom K V V (φ ⊗ₜ LieSuper.parityOperator S.part S.isCompl x) :=
      LinearMap.ext fun v => by simp [toEnd]
    rw [LinearMap.smulRight_apply, LinearMap.comp_apply, LieSuper.supertrace_apply, h1,
      LinearMap.trace_eq_contract_apply, contractLeft_apply, walledGenerator, LinearMap.comp_apply,
      LinearMap.comp_apply, LinearMap.rTensor_tmul, contractRight_apply, ← map_smul, smul_eq_mul,
      mul_one]
  exact LinearMap.congr_fun h t

/-- Property. On the linear operators on `V` it is the map `f ↦ str f • 1`. -/
theorem toEnd_walledGenerator (t : V ⊗[K] Module.Dual K V) :
    toEnd (walledGenerator S t) = LieSuper.supertrace S.part S.isCompl (toEnd t) • 1 := by
  rw [walledGenerator_apply, map_smul, toEnd_coevaluation]

/-- Property. The square is the superdimension `dim V₀ - dim V₁` times the operator. -/
theorem walledGenerator_mul_self : walledGenerator S * walledGenerator S =
    ((Module.finrank K (S.part 0) : K) - Module.finrank K (S.part 1)) • walledGenerator S := by
  refine LinearMap.ext fun t => ?_
  rw [Module.End.mul_apply, LinearMap.smul_apply, walledGenerator_apply, toEnd_walledGenerator,
    map_smul, LieSuper.supertrace_one, smul_eq_mul, mul_comm, mul_smul, ← walledGenerator_apply]

/-- Property. Without odd vectors the contraction is the ordinary evaluation `φ(x)`. -/
theorem walledGenerator_even (h : S.part 0 = ⊤) :
    walledGenerator S = coevaluation K V ∘ₗ contractRight K V := by
  rw [walledGenerator, LieSuper.parityOperator_eq_one_of_even S.part S.isCompl fun x => by simp [h]]
  refine TensorProduct.ext' fun x φ => ?_
  simp

/-- Example. On an odd line the operator is `-1`. -/
theorem walledGenerator_oddLine (S : SuperVectorSpace K K) (h : S.part 1 = ⊤)
    (t : K ⊗[K] Module.Dual K K) : toEnd (walledGenerator S t) = -toEnd t := by
  rw [toEnd_walledGenerator, LieSuper.supertrace_eq_neg_trace_of_odd S.part S.isCompl fun x => by
    simp [h]]
  refine LinearMap.ext_ring ?_
  simp [LinearMap.trace_eq_matrix_trace K (Module.Basis.singleton Unit K), Matrix.trace,
    LinearMap.toMatrix_apply]

end Published2.MixedTensor.WalledGeneratorSanity
