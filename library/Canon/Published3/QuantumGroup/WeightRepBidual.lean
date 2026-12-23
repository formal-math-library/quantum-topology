/-
The isomorphisms of the weight representations of a quantum group with their double duals.
-/
import Canon.Lemmas.Links3.QuantumGroup.WeightRepBidual
import Canon.Lemmas.QuantumGroup.RepFd.InternalSum
import Canon.Published3.QuantumGroup.ProjectiveWeightRep
import Mathlib.Algebra.Group.AddChar

/-!
# Weight representations and their double duals

In a quantum group the square of the antipode multiplies `E_i` by `q_i ^ 2` and `F_i` by
`q_i ^ (-2)`, where `q_i = q ^ d_i`.  So a character `χ` of the weight lattice with
`χ (α i) = q_i ^ 2` gives an isomorphism from each finitely generated projective weight
representation to its double dual.  The standard choice is the character `x ↦ q ^ (2ρ, x)`, the
action of the group-like element `K_2ρ`.

## Main definition

* `Published3.QuantumGroup.ProjectiveWeightRep.bidualIso χ hχ M`: the isomorphism `M ≅ M**`.
-/

universe u

open CategoryTheory MonoidalCategory TensorProduct

noncomputable section

namespace Published3.QuantumGroup

open _root_.QuantumGroup

variable {I : Type*} {C : CartanDatum I} {X : Type*} [AddCommGroup X] {α : I → X} {h : I → X →+ ℤ}
  {D : ∀ i j, h i (α j) = C.cartan i j} {k : Type u} [CommRing k] {q : kˣ}

namespace WeightRep

variable (M : WeightRep D k q) (χ : AddChar X kˣ)

open Classical in
/-- The linear map on a weight representation that multiplies the vectors of weight `x` by `χ x`,
for a character `χ` of the group of weights. -/
def characterAction : Module.End k M.V :=
  M.isInternal.diag fun x => (χ x : k)

/-- The linear map of a character `χ` multiplies the vectors of weight `x` by `χ x`. -/
theorem characterAction_apply {x : X} {v : M.V} (hv : v ∈ M.weight x) :
    M.characterAction χ v = (χ x : k) • v := by
  classical exact M.isInternal.diag_apply_of_mem _ hv

/-- The linear maps of two characters compose to the linear map of their product. -/
theorem characterAction_mul (χ' : AddChar X kˣ) :
    M.characterAction χ ∘ₗ M.characterAction χ' = M.characterAction (χ * χ') :=
  M.linearMap_ext fun x v hv => by
    rw [LinearMap.comp_apply, M.characterAction_apply χ' hv, map_smul, M.characterAction_apply χ hv,
      M.characterAction_apply _ hv, smul_smul, ← Units.val_mul, mul_comm, AddChar.mul_apply]

/-- The linear map of the trivial character is the identity. -/
theorem characterAction_one : M.characterAction 1 = LinearMap.id :=
  M.linearMap_ext fun x v hv => by
    rw [M.characterAction_apply 1 hv, AddChar.one_apply, Units.val_one, one_smul,
      LinearMap.id_apply]

/-- The linear map of a character, as a linear equivalence. -/
def characterEquiv : M.V ≃ₗ[k] M.V :=
  LinearEquiv.ofLinearMap (M.characterAction χ) (M.characterAction χ⁻¹)
    (by rw [characterAction_mul, mul_inv_cancel, characterAction_one])
    (by rw [characterAction_mul, inv_mul_cancel, characterAction_one])

/-- The linear map of a character on a tensor product is the tensor product of the two linear
maps. -/
theorem characterAction_tmul (N : WeightRep D k q) (v : M.V) (w : N.V) :
    (M ⊗ N).characterAction χ (v ⊗ₜ[k] w) = M.characterAction χ v ⊗ₜ[k] N.characterAction χ w := by
  have e : (M ⊗ N).characterAction χ = TensorProduct.map (M.characterAction χ)
      (N.characterAction χ) :=
    TensorProduct.ext (M.linearMap_ext fun a v hv => N.linearMap_ext fun b w hw => by
      have h1 : v ⊗ₜ[k] w ∈ (M ⊗ N).weight (a + b) :=
        Submodule.tmul_mem_tensorGrading (P := M.weight) (Q := N.weight) hv hw
      refine ((M ⊗ N).characterAction_apply χ h1).trans ?_
      change _ = M.characterAction χ v ⊗ₜ[k] N.characterAction χ w
      rw [M.characterAction_apply χ hv, N.characterAction_apply χ hw, AddChar.map_add_eq_mul,
        Units.val_mul, TensorProduct.smul_tmul_smul]
      rfl)
  exact LinearMap.congr_fun e (v ⊗ₜ[k] w)

/-- The linear maps of a character commute with the morphisms of weight representations. -/
theorem hom_characterAction {N : WeightRep D k q} (f : M ⟶ N) (v : M.V) :
    f.1 (M.characterAction χ v) = N.characterAction χ (f.1 v) :=
  LinearMap.congr_fun (M.linearMap_ext (f := f.1 ∘ₗ M.characterAction χ)
    (g := N.characterAction χ ∘ₗ f.1) fun x v hv => by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, M.characterAction_apply χ hv, map_smul,
        N.characterAction_apply χ (f.2.2.2 x v hv)]) v

variable {χ} (hχ : ∀ i, χ (α i) = q ^ (2 * C.d i)) [Module.Finite k M.V]

include hχ in
/-- The linear map of a character with the values `q_i ^ 2` at the simple roots, followed by the
evaluation, commutes with the operators of `E_i`. -/
theorem eval_characterAction_E (i : I) :
    Module.Dual.eval k M.V ∘ₗ M.characterAction χ ∘ₗ M.E i =
      M.dual.dualE i ∘ₗ Module.Dual.eval k M.V ∘ₗ M.characterAction χ :=
  M.linearMap_ext fun x v hv => by
    refine Eq.trans ?_ (M.dual_dualE_eval i _).symm
    rw [LinearMap.comp_apply, LinearMap.comp_apply, M.characterAction_apply χ (M.E_mem i x v hv),
      M.characterAction_apply χ hv, map_smul (M.E i), smul_smul, ← Units.val_mul, ← hχ,
      ← AddChar.map_add_eq_mul, add_comm]

include hχ in
/-- The linear map of a character with the values `q_i ^ 2` at the simple roots, followed by the
evaluation, commutes with the operators of `F_i`. -/
theorem eval_characterAction_F (i : I) :
    Module.Dual.eval k M.V ∘ₗ M.characterAction χ ∘ₗ M.F i =
      M.dual.dualF i ∘ₗ Module.Dual.eval k M.V ∘ₗ M.characterAction χ :=
  M.linearMap_ext fun x v hv => by
    have h1 := M.dual_dualF_eval i ((χ (x - α i) : k) • v)
    rw [smul_smul, ← Units.val_mul, ← hχ, ← AddChar.map_add_eq_mul, add_sub_cancel] at h1
    rw [LinearMap.comp_apply, LinearMap.comp_apply, M.characterAction_apply χ (M.F_mem i x v hv),
      ← map_smul (M.F i), ← h1]
    exact congrArg (fun w => M.dual.dualF i (Module.Dual.eval k M.V w))
      (M.characterAction_apply χ hv).symm

/-- The linear map of a character, followed by the evaluation, preserves the weight. -/
theorem eval_characterAction_mem (χ : AddChar X kˣ) (x : X) {v : M.V} (hv : v ∈ M.weight x) :
    Module.Dual.eval k M.V (M.characterAction χ v) ∈ M.dual.dualWeight x :=
  mem_dualWeight.2 fun y hy (f : Module.Dual k M.V) hf => by
    change f (M.characterAction χ v) = 0
    rw [M.characterAction_apply χ hv, map_smul,
      mem_dualWeight.1 hf x (fun h => hy (by rw [h, neg_neg])) v hv, smul_zero]

end WeightRep

namespace ProjectiveWeightRep

variable (χ : AddChar X kˣ) (hχ : ∀ i, χ (α i) = q ^ (2 * C.d i))

/-- The isomorphism from a finitely generated projective weight representation `M` to its double
dual that is given by a character `χ` of the group of weights with `χ (α i) = q_i ^ 2` for all
simple roots, where `q_i = q ^ d_i`: it sends a vector `v` of weight `x` to the functional
`f ↦ χ(x) f(v)` on the dual of `M`.

See more: snyder-tingley-half-twist p.16
See more: sawin-roots-of-unity p.25
See more: sawin-roots-of-unity p.16
See more: dsps-dualizable-tensor-categories p.85
Convention: the second source takes the element `K_2ρ`, hence the character `x ↦ q ^ (2ρ, x)`; every character with the same values at the simple roots acts as a pivotal element. -/
def bidualIso (M : ProjectiveWeightRep D k q) : M ≅ M.dual.dual :=
  ObjectProperty.isoMk _ (WeightRep.isoOfLinearEquiv (M := M.obj) (N := M.dual.dual.obj)
    ((M.obj.characterEquiv χ).trans (Module.evalEquiv k M.obj.V))
    (M.obj.eval_characterAction_E hχ) (M.obj.eval_characterAction_F hχ)
    (fun x _ hv => M.obj.eval_characterAction_mem χ x hv)
    fun _ _ hw => symm_mem_of_forall_mem _ M.obj.iSup_weight M.dual.dual.obj.iSupIndep_weight
      (fun x _ hv => M.obj.eval_characterAction_mem χ x hv) hw)

end ProjectiveWeightRep

end Published3.QuantumGroup

end
