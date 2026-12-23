import Canon.Lemmas.Links3.Comodule.IntervalCoalgebra
import Canon.Published3.Comodule.DualAction
import Mathlib.RingTheory.Coalgebra.Convolution

/-!
# Tests for the action of linear forms on comodules

The action is linear in the form, the counit acts as the identity, and the convolution of two forms
acts by composition, so that a comodule is a left module over the convolution algebra. On a vector
that is homogeneous for a group-like element the form acts by its value there. On the coalgebra
itself `f` acts by `c ↦ ∑ f(c₂) c₁`; this is computed for the incidence coalgebra of two points.
-/

namespace Published3

open TensorProduct Coalgebra

namespace ComoduleDualActionTest

variable {R C M : Type*} [CommSemiring R] [AddCommMonoid C] [Module R C] [Coalgebra R C]
  [AddCommMonoid M] [Module R M] (P : RightComodule R C M)

/-- The action is additive in the linear form. -/
theorem comoduleDualAction_add (f g : Module.Dual R C) :
    comoduleDualAction P (f + g) = comoduleDualAction P f + comoduleDualAction P g := by
  ext m
  simp [comoduleDualAction, LinearMap.lTensor_add]

/-- The action is homogeneous in the linear form. -/
theorem comoduleDualAction_smul (r : R) (f : Module.Dual R C) :
    comoduleDualAction P (r • f) = r • comoduleDualAction P f := by
  ext m
  simp [comoduleDualAction, LinearMap.lTensor_smul]

/-- The unit of the convolution algebra, the counit, acts as the identity. -/
theorem comoduleDualAction_counit : comoduleDualAction P counit = 1 :=
  P.coact_counit

/-- The convolution of two linear forms acts by composition. -/
theorem comoduleDualAction_mul (f g : WithConv (C →ₗ[R] R)) :
    comoduleDualAction P (f * g).ofConv =
      comoduleDualAction P f.ofConv * comoduleDualAction P g.ofConv := by
  have key : ∀ (t : M ⊗[R] C) (c : C), TensorProduct.rid R M
      ((LinearMap.mul' R R ∘ₗ TensorProduct.map f.ofConv g.ofConv).lTensor M
        (TensorProduct.assoc R M C C (t ⊗ₜ[R] c))) =
      g.ofConv c • TensorProduct.rid R M (f.ofConv.lTensor M t) := by
    intro t c
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul m a =>
      simp only [TensorProduct.assoc_tmul, LinearMap.lTensor_tmul, LinearMap.comp_apply,
        TensorProduct.map_tmul, LinearMap.mul'_apply, TensorProduct.rid_tmul, smul_smul]
      rw [mul_comm]
    | add x y hx hy => simp only [TensorProduct.add_tmul, map_add, hx, hy, smul_add]
  have h1 : comoduleDualAction P f.ofConv ∘ₗ (TensorProduct.rid R M).toLinearMap ∘ₗ
        g.ofConv.lTensor M =
      (TensorProduct.rid R M).toLinearMap ∘ₗ
        (LinearMap.mul' R R ∘ₗ TensorProduct.map f.ofConv g.ofConv).lTensor M ∘ₗ
          (TensorProduct.assoc R M C C).toLinearMap ∘ₗ P.coact.rTensor C :=
    TensorProduct.ext' fun m c => by
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.lTensor_tmul,
        TensorProduct.rid_tmul, map_smul, LinearMap.rTensor_tmul]
      rw [key]
      rfl
  have h2 : (f * g).ofConv.lTensor M =
      (LinearMap.mul' R R ∘ₗ TensorProduct.map f.ofConv g.ofConv).lTensor M ∘ₗ
        (comul (R := R) (A := C)).lTensor M :=
    LinearMap.lTensor_comp M (LinearMap.mul' R R ∘ₗ TensorProduct.map f.ofConv g.ofConv) comul
  calc comoduleDualAction P (f * g).ofConv
      = (TensorProduct.rid R M).toLinearMap ∘ₗ
          (LinearMap.mul' R R ∘ₗ TensorProduct.map f.ofConv g.ofConv).lTensor M ∘ₗ
            ((comul (R := R) (A := C)).lTensor M ∘ₗ P.coact) := by
        rw [comoduleDualAction, h2]
        rfl
    _ = (comoduleDualAction P f.ofConv ∘ₗ (TensorProduct.rid R M).toLinearMap ∘ₗ
          g.ofConv.lTensor M) ∘ₗ P.coact := by
        rw [← P.coassoc, h1]
        rfl
    _ = comoduleDualAction P f.ofConv * comoduleDualAction P g.ofConv := rfl

/-- A vector with coaction `m ⊗ c` is multiplied by the value at `c`. -/
theorem comoduleDualAction_of_coact_eq (f : Module.Dual R C) {m : M} {c : C}
    (h : P.coact m = m ⊗ₜ c) : comoduleDualAction P f m = f c • m := by
  simp [comoduleDualAction, h]

/-- On the coalgebra itself a linear form `f` acts by `c ↦ ∑ f(c₂) c₁`. In the incidence coalgebra
of two points, the interval `x` with comultiplication `e ⊗ x + x ⊗ e'` goes to
`f(x) e + f(e') x`. -/
theorem comoduleDualAction_interval (f : Module.Dual R (IntervalCoalgebra R)) :
    comoduleDualAction (RightComodule.self R (IntervalCoalgebra R)) f
        (IntervalCoalgebra.interval 1) =
      f (IntervalCoalgebra.interval 1) • IntervalCoalgebra.interval 0 +
        f (IntervalCoalgebra.interval 2) • IntervalCoalgebra.interval 1 := by
  simp [comoduleDualAction, RightComodule.self, IntervalCoalgebra.comul_interval]

end ComoduleDualActionTest

end Published3
