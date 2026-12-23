import Canon.RepresentationTheory.Soergel.Classical.Basic.GradedGraph
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.LinearAlgebra.SymmetricAlgebra.Basis

universe u w

namespace SoergelClassical.GradedGraph.Sanity

open Module TensorProduct CoxeterMatrix

variable {B : Type u} {M : CoxeterMatrix B} {k h : Type w} [CommRing k] [AddCommGroup h]
  [Module k h] [Module.Free k h] [Module.Finite k h] (P : M.Realization k h) {W : Type u}
  [Group W] (cs : CoxeterSystem M W)

local notation "𝓡" => SymmetricAlgebra k (Dual k h)
local notation "𝒜" => SymmetricAlgebra.evenGrading k (Dual k h)

/-- `y (y⁻¹ r) = r` for the action of `W` on `R`. -/
theorem polyAction_polyAction_inv (y : W) (r : 𝓡) :
    P.polyAction cs y (P.polyAction cs y⁻¹ r) = r := by
  have e : (P.polyAction cs y).comp (P.polyAction cs y⁻¹) = AlgHom.id k 𝓡 := by
    apply SymmetricAlgebra.algHom_ext
    refine LinearMap.ext fun φ ↦ ?_
    show P.polyAction cs y (P.polyAction cs y⁻¹ (SymmetricAlgebra.ι k _ φ)) =
      SymmetricAlgebra.ι k _ φ
    simp only [Realization.polyAction, SymmetricAlgebra.lift_ι_apply, LinearMap.comp_apply]
    congr 1
    refine LinearMap.ext fun v ↦ ?_
    show φ ((P.representation cs y⁻¹⁻¹) ((P.representation cs y⁻¹) v)) = φ v
    rw [inv_inv, ← End.mul_apply, ← map_mul, mul_inv_cancel, map_one, End.one_apply]
  exact congrArg (fun f : 𝓡 →ₐ[k] 𝓡 ↦ f r) e

/-- The unit class `1 ⊗ 1` of `R(A)` has degree `0`.
Catalogue: rt-con-graded-r-bimodule-r-regular-functions-graph. -/
theorem mk_one_mem_gradedGraphBimodule_grading_zero (A : Set W) :
    (Ideal.Quotient.mk (P.graphIdeal cs A) ((1 : 𝓡) ⊗ₜ[k] (1 : 𝓡)) :
      (P.gradedGraphBimodule cs A).bimod) ∈ (P.gradedGraphBimodule cs A).grading 0 := by
  have := P.mk_tmul_mem_graphBimoduleGrading cs A (SetLike.GradedOne.one_mem (A := 𝒜))
    (SetLike.GradedOne.one_mem (A := 𝒜))
  rw [add_zero] at this
  exact this

/-- `α ⊗ 1` has degree `2` in `R(A)`, for `α ∈ 𝔥^*`.
Catalogue: rt-con-graded-r-bimodule-r-regular-functions-graph. -/
theorem mk_ι_tmul_one_mem_gradedGraphBimodule_grading_two (A : Set W) (α : Dual k h) :
    (Ideal.Quotient.mk (P.graphIdeal cs A) (SymmetricAlgebra.ι k (Dual k h) α ⊗ₜ[k] (1 : 𝓡)) :
      (P.gradedGraphBimodule cs A).bimod) ∈ (P.gradedGraphBimodule cs A).grading 2 := by
  have hα : SymmetricAlgebra.ι k (Dual k h) α ∈ 𝒜 2 := by
    rw [SymmetricAlgebra.evenGrading, if_pos ⟨by norm_num, 1, rfl⟩,
      show (2 : ℤ).toNat / 2 = 1 from rfl, pow_one]
    exact LinearMap.mem_range_self _ α
  have := P.mk_tmul_mem_graphBimoduleGrading cs A hα (SetLike.GradedOne.one_mem (A := 𝒜))
  rw [add_zero] at this
  exact this

/-- The bimodule structure of `R(A)`: `f ⊗ op g` acts on the unit class by `f ⊗ g`, so the left
factor of `R ⊗ Rᵐᵒᵖ` acts through the first factor of `R ⊗ R`.
Catalogue: rt-con-graded-r-bimodule-r-regular-functions-graph. -/
theorem tmul_op_smul_mk_one (A : Set W) (f g : 𝓡) :
    (f ⊗ₜ[k] MulOpposite.op g) •
      (show (P.gradedGraphBimodule cs A).bimod from
        Ideal.Quotient.mk (P.graphIdeal cs A) ((1 : 𝓡) ⊗ₜ[k] (1 : 𝓡))) =
      (show (P.gradedGraphBimodule cs A).bimod from
        Ideal.Quotient.mk (P.graphIdeal cs A) (f ⊗ₜ[k] g)) := by
  have e : (Algebra.TensorProduct.map (AlgHom.id k 𝓡)
      (AlgEquiv.toOpposite k 𝓡).symm.toAlgHom) (f ⊗ₜ[k] MulOpposite.op g) = f ⊗ₜ[k] g := by
    rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply]; rfl
  have h1 := P.smul_mk_graphBimodule cs A (f ⊗ₜ[k] g) ((1 : 𝓡) ⊗ₜ[k] (1 : 𝓡))
  rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, mul_one] at h1
  rw [← h1, ← e]
  rfl

/-- `r ⊗ 1 - 1 ⊗ r^y` lies in the ideal of `Gr(y)`, `r^y = y⁻¹ · r` (`r^y(λ) = r(yλ)`).
Catalogue: rt-con-graded-r-bimodule-r-regular-functions-graph. -/
theorem tmul_one_sub_one_tmul_mem_graphIdeal (y : W) (r : 𝓡) :
    r ⊗ₜ[k] (1 : 𝓡) - (1 : 𝓡) ⊗ₜ[k] P.polyAction cs y⁻¹ r ∈ P.graphIdeal cs {y} := by
  simp only [Realization.graphIdeal, Set.mem_singleton_iff, iInf_iInf_eq_left, RingHom.mem_ker,
    map_sub, Algebra.TensorProduct.productMap_apply_tmul, AlgHom.id_apply, map_one, mul_one,
    one_mul, polyAction_polyAction_inv, sub_self]

/-- In `R(y)`, `r 1_y = 1_y r^y` with `r^y = y⁻¹ · r` (`r^y(λ) = r(yλ)`): the source's relation,
which tells `Gr(y)` from `Gr(y⁻¹)`.
Catalogue: rt-con-graded-r-bimodule-r-regular-functions-graph. -/
theorem smul_one_eq_one_smul_polyAction_inv (y : W) (r : 𝓡) :
    (r ⊗ₜ[k] (1 : 𝓡ᵐᵒᵖ)) •
      (show (P.gradedGraphBimodule cs {y}).bimod from
        Ideal.Quotient.mk (P.graphIdeal cs {y}) ((1 : 𝓡) ⊗ₜ[k] (1 : 𝓡))) =
      ((1 : 𝓡) ⊗ₜ[k] MulOpposite.op (P.polyAction cs y⁻¹ r)) •
      (show (P.gradedGraphBimodule cs {y}).bimod from
        Ideal.Quotient.mk (P.graphIdeal cs {y}) ((1 : 𝓡) ⊗ₜ[k] (1 : 𝓡))) := by
  rw [← MulOpposite.op_one, tmul_op_smul_mk_one, tmul_op_smul_mk_one]
  exact Ideal.Quotient.eq.2 (tmul_one_sub_one_tmul_mem_graphIdeal P cs y r)

section Vanishing

variable {B : Type u} {M : CoxeterMatrix B} {K h : Type w} [Field K] [AddCommGroup h]
  [Module K h] [Module.Free K h] [Module.Finite K h] (P : M.Realization K h) {W : Type u}
  [Group W] (cs : CoxeterSystem M W)

/-- Evaluation at `v ∈ 𝔥` after `x ∈ W` is evaluation at `x⁻¹ v`. -/
theorem lift_eval_polyAction (x : W) (v : h) :
    (SymmetricAlgebra.lift (Dual.eval K h v)).comp (P.polyAction cs x) =
      SymmetricAlgebra.lift (Dual.eval K h (P.representation cs x⁻¹ v)) := by
  apply SymmetricAlgebra.algHom_ext
  refine LinearMap.ext fun φ ↦ ?_
  show SymmetricAlgebra.lift (Dual.eval K h v) (P.polyAction cs x (SymmetricAlgebra.ι K _ φ)) =
    SymmetricAlgebra.lift (Dual.eval K h (P.representation cs x⁻¹ v)) (SymmetricAlgebra.ι K _ φ)
  rw [Realization.polyAction, SymmetricAlgebra.lift_ι_apply, LinearMap.comp_apply,
    SymmetricAlgebra.lift_ι_apply, SymmetricAlgebra.lift_ι_apply, Dual.eval_apply, Dual.eval_apply,
    LinearMap.dualMap_apply]

/-- Evaluating `f · x(g)` at `v` is evaluating `f ⊗ g` at `(v, x⁻¹ v)`. -/
theorem lift_eval_productMap (x : W) (v : h)
    (F : SymmetricAlgebra K (Dual K h) ⊗[K] SymmetricAlgebra K (Dual K h)) :
    SymmetricAlgebra.lift (Dual.eval K h v)
        (Algebra.TensorProduct.productMap (AlgHom.id K _) (P.polyAction cs x) F) =
      Algebra.TensorProduct.productMap (SymmetricAlgebra.lift (Dual.eval K h v))
        (SymmetricAlgebra.lift (Dual.eval K h (P.representation cs x⁻¹ v))) F := by
  induction F using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero, map_zero]
  | add F G hF hG => rw [map_add, map_add, hF, hG, map_add]
  | tmul f g =>
    rw [Algebra.TensorProduct.productMap_apply_tmul, Algebra.TensorProduct.productMap_apply_tmul,
      map_mul, AlgHom.id_apply, ← lift_eval_polyAction P cs x v, AlgHom.comp_apply]

/-- Over an infinite field, a polynomial function on `𝔥` vanishing everywhere is zero. -/
theorem eq_zero_of_lift_eval [Infinite K] (r : SymmetricAlgebra K (Dual K h))
    (hr : ∀ v : h, SymmetricAlgebra.lift (Dual.eval K h v) r = 0) : r = 0 := by
  classical
  let b := Module.Free.chooseBasis K h
  let e := SymmetricAlgebra.equivMvPolynomial b.dualBasis
  have key : ∀ c, MvPolynomial.eval c (e r) =
      SymmetricAlgebra.lift (Dual.eval K h (b.equivFun.symm c)) r := by
    intro c
    have hh : (MvPolynomial.aeval c).comp e.toAlgHom =
        SymmetricAlgebra.lift (Dual.eval K h (b.equivFun.symm c)) := by
      apply SymmetricAlgebra.algHom_ext
      refine b.dualBasis.ext fun i ↦ ?_
      show MvPolynomial.aeval c (SymmetricAlgebra.equivMvPolynomial b.dualBasis
          (SymmetricAlgebra.ι K _ (b.dualBasis i))) =
        SymmetricAlgebra.lift (Dual.eval K h (b.equivFun.symm c))
          (SymmetricAlgebra.ι K _ (b.dualBasis i))
      rw [SymmetricAlgebra.equivMvPolynomial_ι_apply, MvPolynomial.aeval_X,
        SymmetricAlgebra.lift_ι_apply, Dual.eval_apply, Basis.dualBasis_apply,
        ← Basis.equivFun_apply, LinearEquiv.apply_symm_apply]
    rw [← hh]; rfl
  have h0 : e r = 0 := MvPolynomial.funext fun c ↦ by rw [key, hr, map_zero]
  exact e.injective (h0.trans (map_zero e).symm)

/-- Over an infinite field, `graphIdeal A` is the ideal of the `F ∈ R ⊗ R` vanishing on
`Gr(A) = ⋃_{x ∈ A} {(xλ, λ)}`, with `(f ⊗ g)(μ, λ) = f(μ) g(λ)`.
Catalogue: rt-con-graded-r-bimodule-r-regular-functions-graph. -/
theorem mem_graphIdeal_iff_forall_eval_eq_zero [Infinite K] (A : Set W)
    (F : SymmetricAlgebra K (Dual K h) ⊗[K] SymmetricAlgebra K (Dual K h)) :
    F ∈ P.graphIdeal cs A ↔ ∀ x ∈ A, ∀ v : h,
      Algebra.TensorProduct.productMap
        (SymmetricAlgebra.lift (Dual.eval K h (P.representation cs x v)))
        (SymmetricAlgebra.lift (Dual.eval K h v)) F = 0 := by
  simp only [Realization.graphIdeal, Submodule.mem_iInf, RingHom.mem_ker]
  refine forall₂_congr fun x _ ↦ ⟨fun hF v ↦ ?_, fun hF ↦ eq_zero_of_lift_eval _ fun u ↦ ?_⟩
  · have := congrArg (SymmetricAlgebra.lift (Dual.eval K h (P.representation cs x v))) hF
    rw [map_zero, lift_eval_productMap, ← End.mul_apply, ← map_mul, inv_mul_cancel, map_one,
      End.one_apply] at this
    exact this
  · have := hF (P.representation cs x⁻¹ u)
    rw [← End.mul_apply, ← map_mul, mul_inv_cancel, map_one, End.one_apply] at this
    rw [lift_eval_productMap]
    exact this

end Vanishing

end SoergelClassical.GradedGraph.Sanity
