import Canon.RingTheory.HopfAlgebra.Representation
import Mathlib.LinearAlgebra.Isomorphisms

universe u v

open Coalgebra TensorProduct WithConv

namespace HopfAlgebra

variable {k : Type u} [Field k]

section Legs
variable {H : Type v} [AddCommGroup H] [Module k H]

noncomputable def firstLegs : H ⊗[k] H →ₗ[k] Module.Dual k H →ₗ[k] H :=
  TensorProduct.lift (LinearMap.smulRightₗ (M := H) ∘ₗ Module.Dual.eval k H).flip

noncomputable def secondLegs : H ⊗[k] H →ₗ[k] Module.Dual k H →ₗ[k] H :=
  firstLegs ∘ₗ (TensorProduct.comm k H H).toLinearMap

noncomputable def hopfPairing (R : H ⊗[k] H) :
    LinearMap.range (secondLegs R) →ₗ[k] LinearMap.range (firstLegs R) →ₗ[k] k :=
  LinearMap.flip <|
    (LinearMap.ker (firstLegs R)).liftQ (LinearMap.range (secondLegs R)).subtype.dualMap (by
        intro f hf
        have key (t : H ⊗[k] H) (g : Module.Dual k H) :
            f (secondLegs t g) = g (firstLegs t f) := by
          induction t using TensorProduct.induction_on with
          | zero => simp only [map_zero, LinearMap.zero_apply]
          | tmul a b =>
            simp only [secondLegs, firstLegs, LinearMap.coe_comp, LinearEquiv.coe_coe,
              Function.comp_apply, comm_tmul, lift.tmul, LinearMap.flip_apply,
              LinearMap.smulRightₗ_apply, LinearMap.coe_smulRight, Module.Dual.eval_apply, map_smul,
              smul_eq_mul, mul_comm]
          | add s t hs ht => simp only [map_add, LinearMap.add_apply, hs, ht]
        rw [LinearMap.mem_ker] at hf ⊢
        refine LinearMap.ext ?_
        rintro ⟨_, g, rfl⟩
        simp only [LinearMap.dualMap_apply, Submodule.subtype_apply, key, hf, map_zero,
          LinearMap.zero_apply]) ∘ₗ
      (firstLegs R).quotKerEquivRange.symm.toLinearMap

end Legs

namespace PairingPlumbing

theorem dualDistrib_injective (M N : Type*) [AddCommGroup M] [Module k M] [AddCommGroup N]
    [Module k N] : Function.Injective (TensorProduct.dualDistrib k M N) := by
  refine (injective_iff_map_eq_zero _).2 fun t ht => ?_
  let c := Module.Free.chooseBasis k (Module.Dual k N)
  let e := TensorProduct.equivFinsuppOfBasisRight (M := Module.Dual k M) c
  obtain ⟨m, rfl⟩ := e.symm.surjective t
  have key (x : M) (y : N) : ∑ i ∈ m.support, (m i) x * (c i) y = 0 := by
    have h := LinearMap.congr_fun ht (x ⊗ₜ y)
    rw [← LinearEquiv.coe_toLinearMap, TensorProduct.equivFinsuppOfBasisRight_symm,
      Finsupp.lsum_apply, Finsupp.sum, map_sum] at h
    simpa only [LinearMap.coe_comp, Function.comp_apply, LinearMap.sum_apply,
      LinearMap.flip_apply, TensorProduct.mk_apply, TensorProduct.dualDistrib_apply,
      LinearMap.zero_apply] using h
  have hm (x : M) (i) : (m i) x = 0 := by
    have hz : ∑ i ∈ m.support, (m i) x • c i = 0 := by
      refine LinearMap.ext fun y => ?_
      simpa only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
        LinearMap.zero_apply] using key x y
    by_cases hi : i ∈ m.support
    · exact (linearIndependent_iff'.1 c.linearIndependent) m.support (fun i => (m i) x) hz i hi
    · rw [Finsupp.notMem_support_iff.1 hi, LinearMap.zero_apply]
  have hm0 : m = 0 := Finsupp.ext fun i => LinearMap.ext fun x => hm x i
  rw [hm0, map_zero]

end PairingPlumbing

section Bialgebra
variable {H : Type v} [Ring H] [Bialgebra k H]

noncomputable def FDRep.matrixCoefficient (X : FDRep k H) :
    X ⊗[k] Module.Dual k X →ₗ[k] Module.Dual k H :=
  TensorProduct.lift <| LinearMap.mk₂ k (fun (v : X) (φ : Module.Dual k X) =>
      φ ∘ₗ LinearMap.applyₗ v ∘ₗ X.ρ.toLinearMap)
    (fun (_ : X) (_ : X) (_ : Module.Dual k X) => LinearMap.ext fun (_ : H) => by
      simp only [map_add, LinearMap.coe_comp, AlgHom.coe_toLinearMap, Function.comp_apply,
        LinearMap.add_apply, LinearMap.applyₗ_apply_apply])
    (fun (_ : k) (_ : X) (_ : Module.Dual k X) => LinearMap.ext fun (_ : H) => by
      simp only [map_smul, LinearMap.coe_comp, LinearMap.coe_smul, AlgHom.coe_toLinearMap,
        Function.comp_apply, Pi.smul_apply, LinearMap.applyₗ_apply_apply, smul_eq_mul,
        LinearMap.smul_apply])
    (fun (_ : X) (_ : Module.Dual k X) (_ : Module.Dual k X) => LinearMap.ext fun (_ : H) => by
      simp only [LinearMap.coe_comp, AlgHom.coe_toLinearMap, Function.comp_apply,
        LinearMap.applyₗ_apply_apply, LinearMap.add_apply])
    (fun (_ : k) (_ : X) (_ : Module.Dual k X) => LinearMap.ext fun (_ : H) => by
      simp only [LinearMap.coe_comp, LinearMap.coe_smul, AlgHom.coe_toLinearMap,
        Function.comp_apply, LinearMap.applyₗ_apply_apply, Pi.smul_apply, smul_eq_mul,
        LinearMap.smul_apply])

variable (k H) in
noncomputable def finiteDual : Subalgebra k (WithConv (Module.Dual k H)) where
  carrier := {f : WithConv (Module.Dual k H) | ∃ (X : FDRep k H) (v : X) (φ : Module.Dual k X),
    toConv (φ ∘ₗ LinearMap.applyₗ v ∘ₗ X.ρ.toLinearMap) = f}
  add_mem' := by
    rintro _ _ ⟨X, v, φ, rfl⟩ ⟨Y, w, ψ, rfl⟩
    refine ⟨X.prod Y, (v, w), φ.coprod ψ, ofConv_injective (LinearMap.ext fun (u : H) => ?_)⟩
    show φ.coprod ψ ((X.prod Y).ρ u (v, w)) = φ (X.ρ u v) + ψ (Y.ρ u w)
    rfl
  mul_mem' := by
    rintro _ _ ⟨X, v, φ, rfl⟩ ⟨Y, w, ψ, rfl⟩
    refine ⟨X.tensor Y, v ⊗ₜ w, LinearMap.mul' k k ∘ₗ TensorProduct.map φ ψ,
      ofConv_injective (LinearMap.ext fun (u : H) => ?_)⟩
    have key (t : H ⊗[k] H) : LinearMap.mul' k k (TensorProduct.map φ ψ
        (Module.endTensorEndAlgHom (R := k) (S := k) (A := k)
          (Algebra.TensorProduct.map X.ρ Y.ρ t) (v ⊗ₜ w))) =
        LinearMap.mul' k k (TensorProduct.map (φ ∘ₗ LinearMap.applyₗ v ∘ₗ X.ρ.toLinearMap)
          (ψ ∘ₗ LinearMap.applyₗ w ∘ₗ Y.ρ.toLinearMap) t) := by
      induction t using TensorProduct.induction_on with
      | zero => simp only [map_zero, LinearMap.zero_apply]
      | tmul a b =>
        simp only [Algebra.TensorProduct.map_tmul, Module.endTensorEndAlgHom_apply,
          AlgebraTensorModule.map_tmul, TensorProduct.map_tmul, LinearMap.mul'_apply,
          LinearMap.coe_comp, AlgHom.coe_toLinearMap, Function.comp_apply,
          LinearMap.applyₗ_apply_apply]
      | add s t hs ht => simp only [map_add, LinearMap.add_apply, hs, ht]
    exact key (comul u)
  algebraMap_mem' c := ⟨FDRep.trivial k, c, LinearMap.id,
    ofConv_injective (LinearMap.ext fun (u : H) => by
      simp only [LinearMap.convAlgebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
        smul_eq_mul]
      exact mul_comm (counit (R := k) u) c)⟩

noncomputable def funComul : Module.Dual k H →ₗ[k] Module.Dual k (H ⊗[k] H) :=
  (LinearMap.mul' k H ∘ₗ (TensorProduct.comm k H H).toLinearMap).dualMap

theorem dualDistrib_map_finiteDual_injective :
    Function.Injective (TensorProduct.dualDistrib k H H ∘ₗ
      TensorProduct.map ((WithConv.linearEquiv k _).toLinearMap ∘ₗ (finiteDual k H).val.toLinearMap)
        ((WithConv.linearEquiv k _).toLinearMap ∘ₗ (finiteDual k H).val.toLinearMap)) := by
  have hi : Function.Injective ((WithConv.linearEquiv k (Module.Dual k H)).toLinearMap ∘ₗ
      (finiteDual k H).val.toLinearMap) :=
    (WithConv.linearEquiv k (Module.Dual k H)).injective.comp Subtype.val_injective
  have : Module.Free k (finiteDual k H) := Module.Free.of_divisionRing k (finiteDual k H)
  have : Module.Free k (Module.Dual k H) := Module.Free.of_divisionRing k (Module.Dual k H)
  have : Module.Flat k (finiteDual k H) := Module.Flat.of_free
  have : Module.Flat k (Module.Dual k H) := Module.Flat.of_free
  exact (PairingPlumbing.dualDistrib_injective H H).comp
    (TensorProduct.map_injective_of_flat_flat _ _ hi hi)

theorem funComul_mem_range_finiteDual (f : finiteDual k H) :
    funComul (ofConv f.1) ∈ LinearMap.range (TensorProduct.dualDistrib k H H ∘ₗ
      TensorProduct.map ((WithConv.linearEquiv k _).toLinearMap ∘ₗ (finiteDual k H).val.toLinearMap)
        ((WithConv.linearEquiv k _).toLinearMap ∘ₗ (finiteDual k H).val.toLinearMap)) := by
  obtain ⟨X, v, φ, hf⟩ := f.2
  let b := Module.finBasis k X
  refine ⟨∑ i, (⟨toConv (b.coord i ∘ₗ LinearMap.applyₗ v ∘ₗ X.ρ.toLinearMap), X, v, b.coord i,
      rfl⟩ : finiteDual k H) ⊗ₜ (⟨toConv (φ ∘ₗ LinearMap.applyₗ (b i) ∘ₗ X.ρ.toLinearMap), X,
      b i, φ, rfl⟩ : finiteDual k H), TensorProduct.ext' fun x y => ?_⟩
  have hx := b.sum_repr (X.ρ x v)
  simp only [← hf, map_sum, LinearMap.sum_apply, LinearMap.coe_comp, Function.comp_apply,
    TensorProduct.map_tmul, TensorProduct.dualDistrib_apply, LinearEquiv.coe_coe,
    Subalgebra.coe_val, WithConv.linearEquiv_apply, ofConv_toConv, funComul,
    LinearMap.dualMap_apply, comm_tmul, LinearMap.mul'_apply, AlgHom.coe_toLinearMap,
    LinearMap.applyₗ_apply_apply, map_mul, Module.End.mul_apply, Module.Basis.coord_apply]
  conv_rhs => rw [← hx]
  simp only [map_sum, map_smul, smul_eq_mul]

noncomputable def funComulLift : finiteDual k H →ₗ[k] finiteDual k H ⊗[k] finiteDual k H :=
  (LinearEquiv.ofInjective _ dualDistrib_map_finiteDual_injective).symm.toLinearMap ∘ₗ
    (funComul ∘ₗ (WithConv.linearEquiv k _).toLinearMap ∘ₗ
      (finiteDual k H).val.toLinearMap).codRestrict _
      fun f => by exact funComul_mem_range_finiteDual f

theorem dualDistrib_funComulLift (f : finiteDual k H) :
    TensorProduct.dualDistrib k H H (TensorProduct.map
      ((WithConv.linearEquiv k _).toLinearMap ∘ₗ (finiteDual k H).val.toLinearMap)
      ((WithConv.linearEquiv k _).toLinearMap ∘ₗ (finiteDual k H).val.toLinearMap)
      (funComulLift f)) = funComul (ofConv f.1) := by
  refine (LinearEquiv.ofInjective_apply _ (h := dualDistrib_map_finiteDual_injective)
    (funComulLift f)).symm.trans ?_
  rw [funComulLift, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
  rfl

variable (k H) in
def leftIntegrals : Submodule k (Module.Dual k H) where
  carrier := {l : Module.Dual k H | ∀ x : H, firstLegs (comul x) l = l x • (1 : H)}
  add_mem' ha hb x := by simp only [map_add, ha x, hb x, LinearMap.add_apply, add_smul]
  zero_mem' x := by simp only [map_zero, LinearMap.zero_apply, zero_smul]
  smul_mem' c l hl x := by
    simp only [map_smul, hl x, smul_smul, LinearMap.smul_apply, smul_eq_mul]

noncomputable def drinfeldReshetikhinMap (R : H ⊗[k] H) : Module.Dual k H →ₗ[k] H :=
  firstLegs (TensorProduct.comm k H H R * R)

def IsFactorizable (R : H ⊗[k] H) : Prop :=
  Function.Bijective (drinfeldReshetikhinMap R)

end Bialgebra

section Hopf
variable {H : Type v} [Ring H] [HopfAlgebra k H]

noncomputable def coadjointAction (hS : Function.Bijective (antipode k : H →ₗ[k] H)) :
    H →ₗ[k] Module.Dual k H →ₗ[k] Module.Dual k H :=
  Module.Dual.transpose ∘ₗ
    TensorProduct.lift
      ((LinearMap.llcomp k H H H ∘ₗ LinearMap.mul k H).compl₂ (LinearMap.mul k H).flip) ∘ₗ
    TensorProduct.map (LinearEquiv.ofBijective (antipode k) hS).symm.toLinearMap LinearMap.id ∘ₗ
    (TensorProduct.comm k H H).toLinearMap ∘ₗ comul

end Hopf

end HopfAlgebra
