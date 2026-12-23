/-
Tests for the isometry of L²-spaces induced by a trace-preserving inclusion.
-/
import Canon.Lemmas.Links2.GNS.BasicConstruction
import Canon.Lemmas.Links2.GNS.CStarAlgebra
import Canon.Lemmas.Links2.GNS.Inclusion
import Canon.Published2.L2Inclusion
import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# Tests for the isometry of `L²`-spaces induced by a trace-preserving inclusion

* The isometry is determined by its values on the elements of the algebra, and composites induce
  composites.
* For a subalgebra its range is the closed subspace of the basic construction, and its adjoint is the
  conditional expectation.
* The operator of `x` is linear over the subalgebra, and is determined by this and its value at the
  unit.
* For `2 × 2` matrices the operator of the matrix unit `e₂₁` sends `e₁₂` to `e₁₁`.
-/

namespace Published2.L2InclusionSanity

open AdmissibleFunctional TracialState
open scoped InnerProductSpace

section General

variable {N M P : Type*} [Ring N] [StarRing N] [Algebra ℂ N] [StarModule ℂ N]
  [Ring M] [StarRing M] [Algebra ℂ M] [StarModule ℂ M]
  [Ring P] [StarRing P] [Algebra ℂ P] [StarModule ℂ P]

section Isometry

variable {φ : AdmissibleFunctional N} {ψ : AdmissibleFunctional M} {χ : AdmissibleFunctional P}
  (f : N →⋆ₐ[ℂ] M) (h : ∀ n, ψ (f n) = φ n) (g : M →⋆ₐ[ℂ] P) (h' : ∀ m, χ (g m) = ψ m)

/-- Only one bounded operator sends the class of `n` to the class of `f n` for every `n`. -/
theorem eq_l2Map_iff (T : φ.L2 →L[ℂ] ψ.L2) :
    T = (l2Map f h).toContinuousLinearMap ↔ ∀ n, T (φ.toL2 n) = ψ.toL2 (f n) :=
  ⟨fun hT n => hT ▸ l2Map_toL2 f h n, fun hT => φ.ext_toL2 fun n => (hT n).trans (by simp)⟩

/-- Composites induce composites. -/
theorem l2Map_comp (k : ∀ n, χ (g.comp f n) = φ n) (ξ : φ.L2) :
    l2Map (g.comp f) k ξ = l2Map g h' (l2Map f h ξ) :=
  φ.denseRange_toL2.induction_on ξ (isClosed_eq (by fun_prop) (by fun_prop)) fun n => by simp

end Isometry

section Subalgebra

variable {τ : TracialState M} {S : StarSubalgebra ℂ M} {σ : TracialState S}
  (h : ∀ n : S, τ (S.subtype n) = σ n)

/-- The range of the isometry is the closed subspace of the subalgebra. -/
theorem range_l2Map : Set.range (l2Map S.subtype h) = τ.l2Subspace S := by
  refine subset_antisymm ?_ fun x hx => ?_
  · rintro _ ⟨x, rfl⟩
    refine σ.denseRange_toL2.induction_on x
      (τ.isClosed_l2Subspace.preimage (l2Map S.subtype h).continuous) fun n => ?_
    rw [l2Map_toL2]
    exact τ.toL2_mem_l2Subspace n.2
  · exact τ.l2Subspace_induction (l2Map S.subtype h).isometry.isClosedEmbedding.isClosed_range
      (fun n hn => ⟨σ.toL2 ⟨n, hn⟩, l2Map_toL2 S.subtype h ⟨n, hn⟩⟩) hx

/-- The adjoint of the isometry is the conditional expectation. -/
theorem adjoint_l2Map_toL2 (E : M → S) (hE : ∀ m, ∀ n : S, τ (E m * n) = τ (m * n)) (m : M) :
    (l2Map S.subtype h).toContinuousLinearMap.adjoint (τ.toL2 m) = σ.toL2 (E m) := by
  refine ext_inner_left ℂ fun x => σ.denseRange_toL2.induction_on x
    (isClosed_eq (by fun_prop) (by fun_prop)) fun n => ?_
  rw [ContinuousLinearMap.adjoint_inner_right, LinearIsometry.coe_toContinuousLinearMap, l2Map_toL2,
    inner_toL2, inner_toL2, ← h (star n * E m), τ.map_mul_comm]
  exact (hE m (star n)).symm.trans (τ.map_mul_comm _ _)

end Subalgebra

section Operator

variable {σ : TracialState N} {τ : TracialState M} (f : N →⋆ₐ[ℂ] M) (h : ∀ n, τ (f n) = σ n)

/-- A bounded operator from `L²(N)` to `L²(M)` is that of the element `x` if and only if it commutes with
the left multiplications by the elements of `N` and sends the class of `1` to that of `x`. -/
theorem eq_vectorMap_iff (x : M) (T : σ.L2 →L[ℂ] τ.L2) :
    T = vectorMap f h x ↔ (∀ n ξ, T (σ.leftMul n ξ) = τ.leftMul (f n) (T ξ)) ∧
      T (σ.toL2 1) = τ.toL2 x := by
  refine ⟨?_, fun hT => σ.ext_toL2 fun n => ?_⟩
  · rintro rfl
    refine ⟨fun n ξ => σ.denseRange_toL2.induction_on ξ (isClosed_eq (by fun_prop) (by fun_prop))
      fun m => ?_, by simp⟩
    simp [mul_assoc]
  · rw [vectorMap_toL2, ← mul_one n, ← leftMul_toL2, hT.1, hT.2]
    simp

end Operator

end General

section Matrix

open scoped Matrix.Norms.L2Operator ComplexOrder

/-- The normalised trace of `2 × 2` matrices. -/
noncomputable def matrixTrace : TracialState (Matrix (Fin 2) (Fin 2) ℂ) where
  toAdmissibleFunctional := .ofCStarAlgebra ((2 : ℂ)⁻¹ • Matrix.traceLinearMap (Fin 2) ℂ ℂ) fun a =>
    mul_nonneg (by simp) (Matrix.posSemidef_conjTranspose_mul_self a).trace_nonneg
  map_one := by simp [AdmissibleFunctional.ofCStarAlgebra]
  map_mul_comm a b := by simp [AdmissibleFunctional.ofCStarAlgebra, Matrix.trace_mul_comm a b]

/-- Matrices multiply on the right: the operator of `e₂₁` sends `e₁₂` to `e₁₂ e₂₁ = e₁₁`. -/
theorem vectorMap_matrix (h : ∀ a, matrixTrace (StarAlgHom.id ℂ _ a) = matrixTrace a) :
    vectorMap (.id ℂ _) h !![0, 0; 1, 0] (matrixTrace.toL2 !![0, 1; 0, 0]) =
      matrixTrace.toL2 !![1, 0; 0, 0] := by
  rw [vectorMap_toL2]
  refine congrArg matrixTrace.toL2 (Matrix.ext fun i j => ?_)
  fin_cases i <;> fin_cases j <;> simp

end Matrix

end Published2.L2InclusionSanity
