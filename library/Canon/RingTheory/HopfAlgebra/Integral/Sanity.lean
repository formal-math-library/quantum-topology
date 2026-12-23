import Canon.Lemmas.ComplementaryLemmas.HopfModule
import Canon.RingTheory.HopfAlgebra.Integral
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

/-!
# Tests on Hopf modules
-/

namespace ComplementaryLemmas.HopfModuleTests

open Coalgebra HopfAlgebra TensorProduct WithConv

variable (k H V : Type*) [Field k] [Ring H] [AddCommGroup V] [Module k V]

/-- A bialgebra is a Hopf module over itself, with left multiplication as action and the
comultiplication as coaction. -/
theorem exists_self [Bialgebra k H] :
    ∃ M : HopfModule k H H, M.act = Algebra.lmul k H ∧ M.coact = comul := by
  have hmul (x y : H ⊗[k] H) : x * y =
      TensorProduct.map₂ (Algebra.lmul k H).toLinearMap (LinearMap.mul k H) x y := by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      induction y using TensorProduct.induction_on with
      | zero => simp
      | tmul c d => simp
      | add y z hy hz => simp only [mul_add, map_add, hy, hz]
    | add x z hx hz => simp only [add_mul, map_add, LinearMap.add_apply, hx, hz]
  exact ⟨{ RightComodule.self k H with
    act := Algebra.lmul k H
    coact_act := fun h m => (Bialgebra.comul_mul h m).trans (hmul _ _) }, rfl, rfl⟩

/-- The multiples `H ⊗ V` of `H` are Hopf modules: `H` acts and coacts on the first factor. -/
theorem exists_tensor [Bialgebra k H] : ∃ M : HopfModule k H (H ⊗[k] V),
    (∀ (h x : H) (v : V), M.act h (x ⊗ₜ v) = (h * x) ⊗ₜ v) ∧
      ∀ (x : H) (v : V), M.coact (x ⊗ₜ v) =
        TensorProduct.rightComm k H H V (comul x ⊗ₜ v) := by
  obtain ⟨M, hact, hcoact⟩ := exists_self k H
  let τ : H ⊗[k] V →ₗ[k] (H ⊗[k] V) ⊗[k] H :=
    (TensorProduct.rightComm k H H V).toLinearMap ∘ₗ comul.rTensor V
  have h1 (w : H ⊗[k] H) (v : V) : TensorProduct.assoc k (H ⊗[k] V) H H
      (τ.rTensor H (TensorProduct.rightComm k H H V (w ⊗ₜ v))) =
        ((TensorProduct.mk k H V).flip v).rTensor (H ⊗[k] H)
          (TensorProduct.assoc k H H H (comul.rTensor H w)) := by
    induction w using TensorProduct.induction_on with
    | zero => simp
    | tmul x y =>
      have h (z : H ⊗[k] H) : TensorProduct.assoc k (H ⊗[k] V) H H
          (TensorProduct.rightComm k H H V (z ⊗ₜ v) ⊗ₜ y) =
            ((TensorProduct.mk k H V).flip v).rTensor (H ⊗[k] H)
              (TensorProduct.assoc k H H H (z ⊗ₜ y)) := by
        induction z using TensorProduct.induction_on with
        | zero => simp
        | tmul a b => simp
        | add a b ha hb => simp only [TensorProduct.add_tmul, map_add, ha, hb]
      simpa [τ] using h (comul x)
    | add a b ha hb => simp only [TensorProduct.add_tmul, map_add, ha, hb]
  have h2 (w : H ⊗[k] H) (v : V) : comul.lTensor (H ⊗[k] V)
      (TensorProduct.rightComm k H H V (w ⊗ₜ v)) =
        ((TensorProduct.mk k H V).flip v).rTensor (H ⊗[k] H) (comul.lTensor H w) := by
    induction w using TensorProduct.induction_on with
    | zero => simp
    | tmul x y => simp
    | add a b ha hb => simp only [TensorProduct.add_tmul, map_add, ha, hb]
  have h3 (w : H ⊗[k] H) (v : V) : TensorProduct.rid k (H ⊗[k] V) (counit.lTensor (H ⊗[k] V)
      (TensorProduct.rightComm k H H V (w ⊗ₜ v))) =
        TensorProduct.rid k H (counit.lTensor H w) ⊗ₜ v := by
    induction w using TensorProduct.induction_on with
    | zero => simp
    | tmul x y => simp [TensorProduct.smul_tmul']
    | add a b ha hb => simp only [TensorProduct.add_tmul, map_add, ha, hb]
  have h4 (w z : H ⊗[k] H) (v : V) : TensorProduct.rightComm k H H V
      (TensorProduct.map₂ M.act.toLinearMap (LinearMap.mul k H) z w ⊗ₜ v) =
        TensorProduct.map₂ ((Module.End.rTensorAlgHom k H V).comp (Algebra.lmul k H)).toLinearMap
          (LinearMap.mul k H) z (TensorProduct.rightComm k H H V (w ⊗ₜ v)) := by
    induction w using TensorProduct.induction_on with
    | zero => simp
    | tmul x y =>
      induction z using TensorProduct.induction_on with
      | zero => simp
      | tmul a b => rw [hact]; rfl
      | add a b ha hb =>
        simp only [map_add, LinearMap.add_apply, TensorProduct.add_tmul, ha, hb]
    | add a b ha hb => simp only [TensorProduct.add_tmul, map_add, ha, hb]
  refine ⟨{
    coact := τ
    coassoc := TensorProduct.ext' fun x v => ?_
    coact_counit := TensorProduct.ext' fun x v => ?_
    act := (Module.End.rTensorAlgHom k H V).comp (Algebra.lmul k H)
    coact_act := fun h u => ?_ }, fun _ _ _ => rfl, fun _ _ => rfl⟩
  · exact (h1 (comul x) v).trans ((congrArg _ (coassoc_apply x)).trans (h2 (comul x) v).symm)
  · exact (h3 (comul x) v).trans (by simp)
  · induction u using TensorProduct.induction_on with
    | zero => simp
    | tmul x v =>
      have h5 := M.coact_act h x
      rw [hcoact] at h5
      nth_rewrite 1 [hact] at h5
      exact (congrArg (fun z => TensorProduct.rightComm k H H V (z ⊗ₜ v)) h5).trans (h4 _ _ _)
    | add a b ha hb => simp only [map_add, ha, hb]

/-- The fundamental theorem: a Hopf module over a finite-dimensional Hopf algebra `H` is a multiple
of `H`, through the map `h ⊗ v ↦ h • v` on its coinvariants. -/
theorem bijective_coinvariants [HopfAlgebra k H] [FiniteDimensional k H] (M : HopfModule k H V) :
    Function.Bijective (TensorProduct.lift M.act.toLinearMap ∘ₗ
      (LinearMap.eqLocus M.coact ((TensorProduct.mk k V H).flip 1)).subtype.lTensor H) :=
  bijective_hopfModule_coinvariants M

/-- A line is not a Hopf module over the group algebra of a group of order two. -/
theorem isEmpty_line : IsEmpty (HopfModule ℚ (MonoidAlgebra ℚ (Multiplicative (ZMod 2))) ℚ) := by
  refine ⟨fun M => ?_⟩
  have h := (LinearEquiv.ofBijective _ (bijective_hopfModule_coinvariants M)).finrank_eq
  rw [Module.finrank_tensorProduct, Module.finrank_self] at h
  rw [Module.finrank_eq_card_basis (MonoidAlgebra.basis (Multiplicative (ZMod 2)) ℚ),
    Fintype.card_multiplicative, ZMod.card] at h
  omega

/-- The linear forms on a Hopf algebra `H` act on a Hopf module, with the opposite convolution
product, and this action is compatible with that of `H` on the module and on the linear forms by
right translations. -/
theorem exists_dual_action [HopfAlgebra k H] (M : HopfModule k H V) :
    ∃ D : (H →ₗ[k] k) → Module.End k V, D counit = 1 ∧
      (∀ f g, D f * D g = D (toConv g * toConv f).ofConv) ∧
        ∀ (h : H) (f : H →ₗ[k] k) (v : V), M.act h (D f v) =
          ∑ i ∈ (ℛ k h).index, D (f ∘ₗ LinearMap.mulRight k ((ℛ k h).right i))
            (M.act ((ℛ k h).left i) v) :=
  ⟨hopfModuleDualAct M, hopfModuleDualAct_counit M, hopfModuleDualAct_mul M,
    fun h f v => act_hopfModuleDualAct M f h v⟩

end ComplementaryLemmas.HopfModuleTests
