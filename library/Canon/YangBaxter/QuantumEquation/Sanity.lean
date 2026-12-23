/-
Tests for the quantum Yang-Baxter equation.
-/
import Canon.Lemmas.Hopf.FRT.QuantumEquation
import Canon.RepresentationTheory.QuantumGroup.AkutsuDeguchiOhtsuki
import Canon.YangBaxter.QuantumEquation
import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.TensorProduct.Tower

/-!
# Tests for `IsQuantumYangBaxter`

* The solutions of the quantum equation are exactly the operators that, composed with the flip,
  satisfy the braid equation.
* An invertible operator is a solution exactly when its composite with the flip is a Yang-Baxter
  operator in the sense of `IsYangBaxterOperator`; the matrix of a solution solves the equation in
  coordinates.
* The identity, the flip and the products `A ⊗ B` of commuting operators are solutions; a product
  of two non-commuting idempotents is not.
-/

namespace QuantumYangBaxterSanity

open TensorProduct

variable {k V : Type*} [CommSemiring k] [AddCommMonoid V] [Module k V]

/-- An operator on the first two factors. -/
noncomputable def onFirst (R : Module.End k (V ⊗[k] V)) : Module.End k (V ⊗[k] V ⊗[k] V) :=
  R.rTensor V

/-- An operator on the last two factors. -/
noncomputable def onLast (R : Module.End k (V ⊗[k] V)) : Module.End k (V ⊗[k] V ⊗[k] V) :=
  (TensorProduct.assoc k V V V).symm.conj (R.lTensor V)

/-- An operator on the outer factors. -/
noncomputable def onOuter (R : Module.End k (V ⊗[k] V)) : Module.End k (V ⊗[k] V ⊗[k] V) :=
  (TensorProduct.rightComm k V V V).conj (R.rTensor V)

theorem onFirst_tmul (R : Module.End k (V ⊗[k] V)) (x y z : V) :
    onFirst R (x ⊗ₜ y ⊗ₜ z) = R (x ⊗ₜ y) ⊗ₜ z :=
  rfl

theorem onLast_tmul (R : Module.End k (V ⊗[k] V)) (x y z : V) :
    onLast R (x ⊗ₜ y ⊗ₜ z) = (TensorProduct.assoc k V V V).symm (x ⊗ₜ R (y ⊗ₜ z)) := by
  simp [onLast, LinearEquiv.conj_apply]

theorem onOuter_tmul (R : Module.End k (V ⊗[k] V)) (x y z : V) :
    onOuter R (x ⊗ₜ y ⊗ₜ z) = TensorProduct.rightComm k V V V (R (x ⊗ₜ z) ⊗ₜ y) := by
  simp [onOuter, LinearEquiv.conj_apply]

theorem onFirst_mul (R S : Module.End k (V ⊗[k] V)) : onFirst (R * S) = onFirst R * onFirst S :=
  LinearMap.rTensor_mul V R S

theorem onLast_mul (R S : Module.End k (V ⊗[k] V)) : onLast (R * S) = onLast R * onLast S := by
  rw [onLast, LinearMap.lTensor_mul]
  exact LinearEquiv.conj_comp _ _ _

/-- The flip of the two factors. -/
noncomputable def swap : Module.End k (V ⊗[k] V) := (TensorProduct.comm k V V).toLinearMap

theorem swap_tmul (x y : V) : swap (k := k) (x ⊗ₜ y) = y ⊗ₜ x := rfl

theorem onLast_mul_onFirst_swap (R : Module.End k (V ⊗[k] V)) :
    onLast R * onFirst swap = onFirst swap * onOuter R := by
  refine TensorProduct.ext_threefold fun x y z => ?_
  simp only [Module.End.mul_apply, onFirst_tmul, onLast_tmul, onOuter_tmul, swap_tmul]
  induction R (x ⊗ₜ z) using TensorProduct.induction_on with
  | zero => simp
  | add u v hu hv => simp only [tmul_add, add_tmul, map_add, hu, hv]
  | tmul a b => simp [onFirst_tmul, swap_tmul]

theorem onFirst_mul_onLast_swap (R : Module.End k (V ⊗[k] V)) :
    onFirst R * onLast swap = onLast swap * onOuter R := by
  refine TensorProduct.ext_threefold fun x y z => ?_
  simp only [Module.End.mul_apply, onFirst_tmul, onLast_tmul, onOuter_tmul, swap_tmul,
    TensorProduct.assoc_symm_tmul]
  induction R (x ⊗ₜ z) using TensorProduct.induction_on with
  | zero => simp
  | add u v hu hv => rw [add_tmul, map_add, map_add, ← hu, ← hv]
  | tmul a b => simp [onLast_tmul, swap_tmul]

theorem onOuter_mul_onFirst_swap (R : Module.End k (V ⊗[k] V)) :
    onOuter R * onFirst swap = onFirst swap * onLast R := by
  refine TensorProduct.ext_threefold fun x y z => ?_
  simp only [Module.End.mul_apply, onFirst_tmul, onLast_tmul, onOuter_tmul, swap_tmul]
  induction R (y ⊗ₜ z) using TensorProduct.induction_on with
  | zero => simp
  | add u v hu hv => simp only [tmul_add, add_tmul, map_add, hu, hv]
  | tmul a b => simp [onFirst_tmul, swap_tmul]

theorem onOuter_mul_onLast_swap (R : Module.End k (V ⊗[k] V)) :
    onOuter R * onLast swap = onLast swap * onFirst R := by
  refine TensorProduct.ext_threefold fun x y z => ?_
  simp only [Module.End.mul_apply, onFirst_tmul, onLast_tmul, onOuter_tmul, swap_tmul,
    TensorProduct.assoc_symm_tmul]
  induction R (x ⊗ₜ y) using TensorProduct.induction_on with
  | zero => simp
  | add u v hu hv => simp only [add_tmul, map_add, hu, hv]
  | tmul a b => simp [onLast_tmul, swap_tmul]

/-- The flips of neighbouring factors satisfy the braid equation. -/
theorem swap_braid : onFirst (swap (k := k) (V := V)) * onLast swap * onFirst swap =
    onLast swap * onFirst swap * onLast swap := by
  refine TensorProduct.ext_threefold fun x y z => ?_
  simp [Module.End.mul_apply, onFirst_tmul, onLast_tmul, swap_tmul]

/-- Composition with the flip turns the quantum equation into the braid equation. -/
theorem isQuantumYangBaxter_iff_braid (R : Module.End k (V ⊗[k] V)) :
    IsQuantumYangBaxter R ↔
      onFirst (swap * R) * onLast (swap * R) * onFirst (swap * R) =
        onLast (swap * R) * onFirst (swap * R) * onLast (swap * R) := by
  have hl : onFirst (swap * R) * onLast (swap * R) * onFirst (swap * R) =
      onFirst swap * onLast swap * onFirst swap * (onLast R * onOuter R * onFirst R) := by
    rw [onFirst_mul, onLast_mul]
    calc _ = onFirst swap * (onFirst R * onLast swap) * (onLast R * onFirst swap) * onFirst R := by
            simp only [mul_assoc]
      _ = onFirst swap * onLast swap * (onOuter R * onFirst swap) * onOuter R * onFirst R := by
            rw [onFirst_mul_onLast_swap, onLast_mul_onFirst_swap]; simp only [mul_assoc]
      _ = _ := by rw [onOuter_mul_onFirst_swap]; simp only [mul_assoc]
  have hr : onLast (swap * R) * onFirst (swap * R) * onLast (swap * R) =
      onLast swap * onFirst swap * onLast swap * (onFirst R * onOuter R * onLast R) := by
    rw [onFirst_mul, onLast_mul]
    calc _ = onLast swap * (onLast R * onFirst swap) * (onFirst R * onLast swap) * onLast R := by
            simp only [mul_assoc]
      _ = onLast swap * onFirst swap * (onOuter R * onLast swap) * onOuter R * onLast R := by
            rw [onFirst_mul_onLast_swap, onLast_mul_onFirst_swap]; simp only [mul_assoc]
      _ = _ := by rw [onOuter_mul_onLast_swap]; simp only [mul_assoc]
  rw [hl, hr, ← swap_braid]
  have hu : Function.Bijective
      (onFirst swap * onLast swap * onFirst swap : Module.End k (V ⊗[k] V ⊗[k] V)) := by
    have hf : Function.Involutive (onFirst (swap (k := k) (V := V))) := fun t => by
      rw [← Module.End.mul_apply, ← onFirst_mul]
      have : (swap : Module.End k (V ⊗[k] V)) * swap = 1 :=
        LinearMap.ext fun u => (TensorProduct.comm k V V).symm_apply_apply u
      rw [this]; simp [onFirst, Module.End.one_eq_id]
    have hg : Function.Involutive (onLast (swap (k := k) (V := V))) := fun t => by
      rw [← Module.End.mul_apply, ← onLast_mul]
      have : (swap : Module.End k (V ⊗[k] V)) * swap = 1 :=
        LinearMap.ext fun u => (TensorProduct.comm k V V).symm_apply_apply u
      rw [this]; simp [onLast, Module.End.one_eq_id, LinearEquiv.conj_id]
    exact hf.bijective.comp (hg.bijective.comp hf.bijective)
  constructor
  · intro h
    exact congrArg _ h.symm
  · intro h
    refine (LinearMap.ext fun t => hu.1 ?_).symm
    exact LinearMap.congr_fun h t

/-- An invertible operator solves the quantum equation exactly when its composite with the flip is a
Yang-Baxter operator, that is, satisfies the braid equation. -/
theorem isQuantumYangBaxter_iff_isYangBaxterOperator {K W : Type*} [CommRing K] [AddCommGroup W]
    [Module K W] (R : W ⊗[K] W ≃ₗ[K] W ⊗[K] W) :
    IsQuantumYangBaxter R.toLinearMap ↔
      IsYangBaxterOperator (R.trans (TensorProduct.comm K W W)) := by
  rw [isQuantumYangBaxter_iff_braid]
  have hf : ∀ T : Module.End K (W ⊗[K] W),
      (TensorProduct.assoc K W W W).conj (T.rTensor W) = (TensorProduct.assoc K W W W).conj
        (onFirst T) := fun _ => rfl
  have hl : ∀ T : Module.End K (W ⊗[K] W),
      T.lTensor W = (TensorProduct.assoc K W W W).conj (onLast T) := fun T => by
    refine LinearMap.ext fun t => ?_
    simp [onLast, LinearEquiv.conj_apply]
  have hc : ∀ f g : Module.End K (W ⊗[K] W ⊗[K] W),
      (TensorProduct.assoc K W W W).conj (f * g) =
        (TensorProduct.assoc K W W W).conj f * (TensorProduct.assoc K W W W).conj g :=
    fun f g => LinearEquiv.conj_comp _ _ _
  rw [IsYangBaxterOperator, hf, hl, ← hc, ← hc, ← hc, ← hc]
  exact ((TensorProduct.assoc K W W W).conj.injective.eq_iff).symm

/-- The matrix of a solution in a basis solves the equation entry by entry. -/
theorem isQYBE_toMatrix {K W ι : Type} [CommRing K] [AddCommGroup W] [Module K W] [Fintype ι]
    [DecidableEq ι] (b : Module.Basis ι K W) {R : Module.End K (W ⊗[K] W)}
    (hR : IsQuantumYangBaxter R) :
    Bialgebra.FRT.IsQYBE (LinearMap.toMatrix (b.tensorProduct b) (b.tensorProduct b) R) :=
  Bialgebra.FRT.IsQYBE.of_isQuantumYangBaxter b hR

/-- The identity is a solution. -/
theorem isQuantumYangBaxter_one : IsQuantumYangBaxter (1 : Module.End k (V ⊗[k] V)) := by
  refine TensorProduct.ext_threefold fun x y z => ?_
  simp [Module.End.mul_apply, LinearEquiv.conj_apply]

/-- The flip is a solution. -/
theorem isQuantumYangBaxter_flip : IsQuantumYangBaxter (swap : Module.End k (V ⊗[k] V)) := by
  refine TensorProduct.ext_threefold fun x y z => ?_
  simp [swap, Module.End.mul_apply, LinearEquiv.conj_apply]

/-- The flip of two copies of `ℤ × ℤ` is a solution. -/
theorem isQuantumYangBaxter_flip_plane :
    IsQuantumYangBaxter
      ((TensorProduct.comm ℤ (Fin 2 → ℤ) (Fin 2 → ℤ)).toLinearMap :
        Module.End ℤ ((Fin 2 → ℤ) ⊗[ℤ] (Fin 2 → ℤ))) :=
  isQuantumYangBaxter_flip

/-- For commuting operators `A` and `B`, the operator `A ⊗ B` is a solution. -/
theorem isQuantumYangBaxter_map {A B : Module.End k V} (h : ∀ x, A (B x) = B (A x)) :
    IsQuantumYangBaxter (TensorProduct.map A B) := by
  refine TensorProduct.ext_threefold fun x y z => ?_
  simp [Module.End.mul_apply, LinearEquiv.conj_apply, h]

/-- The projection to the first axis along the second. -/
noncomputable def projA : Module.End ℤ (Fin 2 → ℤ) :=
  (LinearMap.proj (R := ℤ) (φ := fun _ : Fin 2 => ℤ) 0).smulRight (Pi.single 0 1)

/-- The projection to the first axis along the antidiagonal. -/
noncomputable def projB : Module.End ℤ (Fin 2 → ℤ) :=
  (LinearMap.proj (R := ℤ) (φ := fun _ : Fin 2 => ℤ) 0 +
    LinearMap.proj (R := ℤ) (φ := fun _ : Fin 2 => ℤ) 1).smulRight (Pi.single 0 1)

/-- The product of two projections that do not commute is not a solution. -/
theorem not_isQuantumYangBaxter_map :
    ¬ IsQuantumYangBaxter (TensorProduct.map projA projB) := by
  intro h
  let e0 : Fin 2 → ℤ := Pi.single 0 1
  let e1 : Fin 2 → ℤ := Pi.single 1 1
  let φ : (Fin 2 → ℤ) →ₗ[ℤ] ℤ := LinearMap.proj 0
  have := congrArg (fun t => LinearMap.mul' ℤ ℤ (TensorProduct.map
    (LinearMap.mul' ℤ ℤ ∘ₗ TensorProduct.map φ φ) φ t)) (LinearMap.congr_fun h (e0 ⊗ₜ e1 ⊗ₜ e0))
  simp [Module.End.mul_apply, LinearEquiv.conj_apply, projA, projB, e0, e1, φ] at this

end QuantumYangBaxterSanity
