import Canon.Other.Proofs.HopfAlgebra.ModuleCategory
import Canon.Other.Proofs.Lemmas.QuantumGroup.Unrolled.EigenMap
import Canon.Other.Proofs.QuantumGroup.Unrolled.Hopf
import Mathlib.CategoryTheory.Monoidal.Subcategory

/-!
# Weight modules of the unrolled quantum group of `sl₂`

A weight module is a finite-dimensional module on which `H` is diagonalisable and `K` acts as
`q ^ H`. The weight modules form a linear right rigid monoidal category, graded by `ℂ / 2ℤ`.

## Main definitions

* `Canon.UnrolledQuantumGroup.weightSpace`, `Canon.UnrolledQuantumGroup.isWeightModule`
* `Canon.UnrolledWeightModule r`: the category of weight modules.
* `Canon.UnrolledWeightModule.weightDegree`: its components of given degree.
-/

noncomputable section

open CategoryTheory MonoidalCategory
open scoped TensorProduct

namespace Canon

namespace UnrolledQuantumGroup

variable {r : ℕ} [r.AtLeastTwo]

/-- The weight space of `μ` in a module: the eigenspace of the action of `H`.

-/
abbrev weightSpace (X : FinDimModule ℂ (UnrolledQuantumGroup r)) (μ : ℂ) : Submodule ℂ X :=
  Module.End.eigenspace (X.action H) μ

lemma mem_weightSpace {X : FinDimModule ℂ (UnrolledQuantumGroup.Carrier r)} {μ : ℂ} {x : X} :
    x ∈ weightSpace X μ ↔ X.action H x = μ • x := Module.End.mem_eigenspace_iff

variable (r) in
/-- The weight modules: the module is the direct sum of its weight spaces, and `K` acts as
`q ^ μ` on the weight space of `μ`, that is `K = q ^ H` as operators.


-/
def isWeightModule : ObjectProperty (FinDimModule ℂ (UnrolledQuantumGroup r)) := fun X =>
  (⨆ μ, weightSpace X μ = ⊤) ∧ ∀ μ, ∀ x ∈ weightSpace X μ, X.action K x = qPow r μ • x

/-- The vectors of weight `μ` on which `K` acts as `q ^ μ`. -/
def strictWeightSpace (X : FinDimModule ℂ (UnrolledQuantumGroup.Carrier r)) (μ : ℂ) : Submodule ℂ X :=
  weightSpace X μ ⊓ Module.End.eigenspace (X.action K) (qPow r μ)

lemma isWeightModule_of_span {X : FinDimModule ℂ (UnrolledQuantumGroup.Carrier r)}
    (h : ⨆ μ, strictWeightSpace X μ = ⊤) : isWeightModule r X := by
  have he : ∀ μ, weightSpace X μ = strictWeightSpace X μ :=
    eigenspace_eq_of_iSup_eq_top (fun μ => inf_le_left) h
  refine ⟨by simpa only [he] using h, fun μ x hx => ?_⟩
  rw [he] at hx
  exact Module.End.mem_eigenspace_iff.1 hx.2

lemma isWeightModule.action_Kinv {X : FinDimModule ℂ (UnrolledQuantumGroup.Carrier r)}
    (hX : isWeightModule r X) {μ : ℂ} {x : X} (hx : x ∈ weightSpace X μ) :
    X.action Kinv x = qPow r (-μ) • x := by
  have h := congrArg (X.action Kinv) (hX.2 μ x hx)
  rw [← Module.End.mul_apply, ← map_mul, Kinv_mul_K, map_one, Module.End.one_apply, map_smul] at h
  conv_rhs => rw [h, smul_smul, ← qPow_add, neg_add_cancel, qPow_zero, one_smul]

lemma isWeightModule_unit : isWeightModule r (𝟙_ _) := by
  refine isWeightModule_of_span (eq_top_iff.2 fun x _ => Submodule.mem_iSup_of_mem 0 ⟨?_, ?_⟩)
  · refine Module.End.mem_eigenspace_iff.2 ?_
    show algebraMap ℂ (Module.End ℂ ℂ) (Coalgebra.counit (H : UnrolledQuantumGroup.Carrier r)) x = _
    simp
  · refine Module.End.mem_eigenspace_iff.2 ?_
    show algebraMap ℂ (Module.End ℂ ℂ) (Coalgebra.counit (K : UnrolledQuantumGroup.Carrier r)) x = _
    simp

lemma tmul_mem_weightSpace {X Y : FinDimModule ℂ (UnrolledQuantumGroup.Carrier r)} {μ ν : ℂ} {x : X}
    {y : Y} (hx : x ∈ weightSpace X μ) (hy : y ∈ weightSpace Y ν) :
    x ⊗ₜ[ℂ] y ∈ weightSpace (X ⊗ Y) (μ + ν) := by
  refine Module.End.mem_eigenspace_iff.2 ?_
  show FinDimModule.tensorAction X Y H (x ⊗ₜ y) = _
  simp [FinDimModule.tensorAction, Module.endTensorEndAlgHom_apply, mem_weightSpace.1 hx,
    mem_weightSpace.1 hy, ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, add_smul]

lemma isWeightModule_tensor {X Y : FinDimModule ℂ (UnrolledQuantumGroup.Carrier r)}
    (hX : isWeightModule r X) (hY : isWeightModule r Y) : isWeightModule r (X ⊗ Y) := by
  refine isWeightModule_of_span (eq_top_iff.2 ?_)
  suffices h : ∀ (x : X) (y : Y), x ⊗ₜ[ℂ] y ∈ ⨆ μ, strictWeightSpace (X ⊗ Y) μ by
    intro t _
    induction t using TensorProduct.induction_on with
    | zero => exact zero_mem _
    | tmul x y => exact h x y
    | add s t hs ht => exact add_mem (hs trivial) (ht trivial)
  intro x y
  induction (hX.1 ▸ Submodule.mem_top : x ∈ ⨆ μ, weightSpace X μ) using
      Submodule.iSup_induction' with
  | zero => rw [TensorProduct.zero_tmul]; exact zero_mem _
  | add a b _ _ ha hb => rw [TensorProduct.add_tmul]; exact add_mem ha hb
  | mem μ x hx =>
    induction (hY.1 ▸ Submodule.mem_top : y ∈ ⨆ ν, weightSpace Y ν) using
        Submodule.iSup_induction' with
    | zero => rw [TensorProduct.tmul_zero]; exact zero_mem _
    | add a b _ _ ha hb => rw [TensorProduct.tmul_add]; exact add_mem ha hb
    | mem ν y hy =>
      refine Submodule.mem_iSup_of_mem (μ + ν) ⟨tmul_mem_weightSpace hx hy,
        Module.End.mem_eigenspace_iff.2 ?_⟩
      show FinDimModule.tensorAction X Y K (x ⊗ₜ y) = _
      simp [FinDimModule.tensorAction, Module.endTensorEndAlgHom_apply, hX.2 μ x hx, hY.2 ν y hy,
        ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_smul, qPow_add, mul_comm]

lemma isWeightModule_dual {X : FinDimModule ℂ (UnrolledQuantumGroup.Carrier r)}
    (hX : isWeightModule r X) : isWeightModule r (FinDimModule.dualModule X) := by
  classical
  refine isWeightModule_of_span (eq_top_iff.2 fun φ _ => ?_)
  obtain ⟨ψ, hφ⟩ : ∃ ψ : Module.Dual ℂ X, φ = ψ := ⟨φ, rfl⟩
  set P : ℂ → Module.End ℂ X := fun μ =>
    eigenMap (X.action H) fun ν => if ν = μ then 1 else 0
  have hψ : ψ = ∑ μ ∈ (Module.End.finite_hasEigenvalue (X.action H)).toFinset, ψ.comp (P μ) :=
    LinearMap.ext fun x => by
      rw [LinearMap.sum_apply]
      simp only [LinearMap.comp_apply]
      rw [← map_sum, ← LinearMap.sum_apply, sum_eigenMap_single hX.1, Module.End.one_apply]
  rw [hφ.trans hψ]
  refine Submodule.sum_mem _ fun μ _ => Submodule.mem_iSup_of_mem (-μ) ⟨?_, ?_⟩ <;>
    refine Module.End.mem_eigenspace_iff.2 (linearMap_ext_of_iSup hX.1 fun ν x hx => ?_)
  · change ψ (P μ (X.action (HopfAlgebra.antipode ℂ H) x)) = -μ * ψ (P μ x)
    simp only [antipode_H, map_neg, LinearMap.neg_apply, mem_weightSpace.1 hx, map_smul, P,
      eigenMap_apply (mem_weightSpace.1 hx)]
    split_ifs with h
    · subst h; simp
    · simp
  · change ψ (P μ (X.action (HopfAlgebra.antipode ℂ K) x)) = qPow r (-μ) * ψ (P μ x)
    simp only [antipode_K, hX.action_Kinv hx, map_smul, P,
      eigenMap_apply (mem_weightSpace.1 hx)]
    split_ifs with h
    · subst h; simp
    · simp

instance : (isWeightModule r).IsMonoidal where
  prop_unit := isWeightModule_unit
  prop_tensor _ _ := isWeightModule_tensor

end UnrolledQuantumGroup

open UnrolledQuantumGroup

/-- The category `C` of weight modules of the restricted unrolled quantum group of `sl₂`: the full
subcategory of the finite-dimensional modules formed by the weight modules. It is linear over `ℂ`
and monoidal, with the tensor product through the comultiplication.

-/
abbrev UnrolledWeightModule (r : ℕ) [r.AtLeastTwo] : Type 1 :=
  (isWeightModule r).FullSubcategory

namespace UnrolledWeightModule

variable {r : ℕ} [r.AtLeastTwo]

/-- The module underlying a weight module. -/
abbrev toModule (X : UnrolledWeightModule r) : FinDimModule ℂ (UnrolledQuantumGroup r) := X.obj

/-- The dual weight module. -/
def dual (X : UnrolledWeightModule r) : UnrolledWeightModule r :=
  ⟨FinDimModule.dualModule X.obj, isWeightModule_dual X.property⟩

/-- A weight module and its dual, with the evaluation and coevaluation of the spaces. -/
instance exactPairing (X : UnrolledWeightModule r) : ExactPairing X (dual X) where
  evaluation' := ObjectProperty.homMk (ε_ X.obj (FinDimModule.dualModule X.obj))
  coevaluation' := ObjectProperty.homMk (η_ X.obj (FinDimModule.dualModule X.obj))
  evaluation_coevaluation' := by
    apply ObjectProperty.hom_ext
    exact ExactPairing.evaluation_coevaluation X.obj (FinDimModule.dualModule X.obj)
  coevaluation_evaluation' := by
    apply ObjectProperty.hom_ext
    exact ExactPairing.coevaluation_evaluation X.obj (FinDimModule.dualModule X.obj)

/-- Every weight module has a right dual, its dual space with the action through the antipode.


-/
instance rightRigidCategory : RightRigidCategory (UnrolledWeightModule r) where
  rightDual X := ⟨dual X⟩

/-- The component of degree `g` in `ℂ / 2ℤ`: the weight modules whose weights all lie in the
class `g`.


-/
def weightDegree (g : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) :
    ObjectProperty (UnrolledWeightModule r) := fun X =>
  ∀ μ : ℂ, weightSpace (toModule X) μ ≠ ⊥ → QuotientAddGroup.mk μ = g

end UnrolledWeightModule

end Canon
