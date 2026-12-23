import Canon.Topology.Knot.Khovanov.Frobenius.CobordismMap
import Canon.Topology.Knot.Khovanov.Invariance

noncomputable section

open scoped TensorProduct

namespace Khovanov.TangleCurl

variable (S : Type*) [Ring S] (M : Type*) [AddCommGroup M] [Module S M]
  [Module (DualNumber ℤ) M] [SMulCommClass S (DualNumber ℤ) M]

/-- Khovanov's `m0 : F(D2){1} → F(D)`, induced by the saddle that merges the small circle of
`D2` into the arc of `D`: on `F(D2) = M ⊗ A` it is `t ⊗ a ↦ a t`, an `S`-linear map.
See more: Khovanov, A functor-valued invariant of tangles, §4.3, eq. (27).
Catalogue: qt-con-the-maps-m0-0-0-0-for-the-left-twisted-curl. -/
def merge : M ⊗[ℤ] DualNumber ℤ →ₗ[S] M where
  toFun x := actionMul (R := ℤ) M (TensorProduct.comm ℤ M (DualNumber ℤ) x)
  map_add' x y := by simp only [map_add]
  map_smul' s x := by
    induction x using TensorProduct.induction_on with
    | zero => simp only [smul_zero, map_zero]
    | tmul t a =>
      simp only [TensorProduct.smul_tmul', TensorProduct.comm_tmul, actionMul,
        TensorProduct.lift.tmul, AlgHom.toLinearMap_apply, Algebra.lsmul_coe, RingHom.id_apply]
      exact (smul_comm s a t).symm
    | add x y hx hy => simp only [smul_add, map_add, hx, hy]

/-- Khovanov's `Δ0 : F(D){1} → F(D2)`, induced by the saddle that splits the small circle of `D2`
off the arc of `D`: `t ↦ t ⊗ X + X t ⊗ 1` (the coaction `Δ_M` of `A` at `c = 0`), `S`-linear.
See more: Khovanov, A functor-valued invariant of tangles, §4.3, eq. (27).
Catalogue: qt-con-the-maps-m0-0-0-0-for-the-left-twisted-curl. -/
def split : M →ₗ[S] M ⊗[ℤ] DualNumber ℤ where
  toFun t := TensorProduct.comm ℤ (DualNumber ℤ) M (deformedCoaction (R := ℤ) M 0 t)
  map_add' x y := by simp only [map_add]
  map_smul' s t := by
    simp only [deformedCoaction, LinearMap.add_apply, LinearMap.comp_apply,
      TensorProduct.mk_apply, Algebra.lsmul_coe, map_add, TensorProduct.comm_tmul,
      RingHom.id_apply, smul_add, TensorProduct.smul_tmul', smul_comm s (DualNumber.eps : _) t]

/-- Khovanov's `ι0 : F(D) → F(D2){1}`, induced by the birth of the small circle of `D2`:
`t ↦ t ⊗ 1`, `S`-linear.
See more: Khovanov, A functor-valued invariant of tangles, §4.3, eq. (27).
Catalogue: qt-con-the-maps-m0-0-0-0-for-the-left-twisted-curl. -/
def birth : M →ₗ[S] M ⊗[ℤ] DualNumber ℤ where
  toFun t := TensorProduct.comm ℤ (DualNumber ℤ) M (unitInclusion (R := ℤ) M t)
  map_add' x y := by simp only [map_add]
  map_smul' s t := by
    simp only [unitInclusion, TensorProduct.mk_apply, TensorProduct.comm_tmul, RingHom.id_apply,
      TensorProduct.smul_tmul']

/-- Khovanov's `κ0 = Δ0 - ι0 m0 Δ0 : F(D){1} → F(D2)` for the left-twisted curl. On `M` it is
`t ↦ t ⊗ X - X t ⊗ 1`, and `m0 κ0 = 0`.
See more: Khovanov, A functor-valued invariant of tangles, §4.3, eq. (27).
Catalogue: qt-con-the-maps-m0-0-0-0-for-the-left-twisted-curl. -/
def kappa : M →ₗ[S] M ⊗[ℤ] DualNumber ℤ :=
  split S M - birth S M ∘ₗ merge S M ∘ₗ split S M

/-- Khovanov's `ε0 : F(D2) → F(D){1}` for the right-twisted curl, induced by the death of the
small circle of `D2`: `t ⊗ a ↦ ε(a) t`, with `ε(1) = 0`, `ε(X) = 1`, `S`-linear.
See more: Khovanov, A functor-valued invariant of tangles, §4.4, eq. (28).
Catalogue: qt-con-the-map-0-for-the-right-twisted-curl. -/
def death : M ⊗[ℤ] DualNumber ℤ →ₗ[S] M where
  toFun x := deformedCounitContraction (R := ℤ) M 0 (TensorProduct.comm ℤ M (DualNumber ℤ) x)
  map_add' x y := by simp only [map_add]
  map_smul' s x := by
    induction x using TensorProduct.induction_on with
    | zero => simp only [smul_zero, map_zero]
    | tmul t a =>
      simp only [TensorProduct.smul_tmul', TensorProduct.comm_tmul, deformedCounitContraction,
        LinearMap.comp_apply, LinearMap.rTensor_tmul, TensorProduct.lid_tmul,
        LinearEquiv.coe_coe, RingHom.id_apply]
      exact smul_comm _ s t
    | add x y hx hy => simp only [smul_add, map_add, hx, hy]

/-- Khovanov's `℘ = m0 - m0 Δ0 ε0 : F(D2){1} → F(D)` for the right-twisted curl, built from `m0`,
`Δ0` (§4.3) and `ε0`. On `M ⊗ A` it is `t ⊗ 1 ↦ t`, `t ⊗ X ↦ -X t`, and `℘ ι0 = id`.
See more: Khovanov, A functor-valued invariant of tangles, §4.4, unnumbered.
Catalogue: qt-con-the-map-for-the-right-twisted-curl. -/
def wp : M ⊗[ℤ] DualNumber ℤ →ₗ[S] M :=
  merge S M - merge S M ∘ₗ split S M ∘ₗ death S M

end Khovanov.TangleCurl
