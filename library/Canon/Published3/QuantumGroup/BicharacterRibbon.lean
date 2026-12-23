/-
The ribbon category of graded modules of a bicharacter.
-/
import Canon.CategoryTheory.Monoidal.Ribbon.Balanced
import Canon.Lemmas.Links3.QuantumGroup.ProjectiveWeightRep
import Canon.Published3.QuantumGroup.BicharacterBraiding

/-!
# The twist of a bicharacter

A bicharacter `β` of an abelian group makes the category of the finitely generated projective graded
modules a ribbon category. The braiding multiplies the flip by `β x y` on vectors of the degrees `x`
and `y`, and the twist is multiplication by the value `β x x` of the quadratic form on vectors of
degree `x`.

## Main definition

* `Published3.QuantumGroup.ProjectiveWeightRep.bicharacterRibbon β`: this ribbon category.
-/

universe u

open CategoryTheory MonoidalCategory TensorProduct

noncomputable section

namespace Published3.QuantumGroup

open _root_.QuantumGroup

variable {I : Type*} {C : CartanDatum I} {X : Type*} [AddCommGroup X] {α : I → X} {h : I → X →+ ℤ}
  {D : ∀ i j, h i (α j) = C.cartan i j} {k : Type u} [CommRing k] {q : kˣ}

namespace WeightRep

open Classical in
/-- The operator on a weight representation that multiplies the vectors of weight `x` by `f x`. -/
def weightScalar (f : X → k) (M : WeightRep D k q) : Module.End k M.V :=
  DirectSum.toModule k X M.V (fun x => f x • (M.weight x).subtype) ∘ₗ
    (LinearEquiv.ofBijective (DirectSum.coeLinearMap M.weight) M.isInternal).symm.toLinearMap

/-- The value of the operator on a weight vector. -/
theorem weightScalar_apply (f : X → k) (M : WeightRep D k q) {x : X} {v : M.V} (hv : v ∈ M.weight x) :
    weightScalar f M v = f x • v := by
  classical
  have e : (LinearEquiv.ofBijective (DirectSum.coeLinearMap M.weight) M.isInternal).symm v =
      DirectSum.lof k X (fun x => M.weight x) x ⟨v, hv⟩ := by
    rw [LinearEquiv.symm_apply_eq]
    exact (DirectSum.coeLinearMap_of M.weight x ⟨v, hv⟩).symm
  rw [weightScalar, LinearMap.comp_apply, LinearEquiv.coe_coe, e, DirectSum.toModule_lof,
    LinearMap.smul_apply, Submodule.subtype_apply]

/-- The operators for inverse functions are inverse to each other. -/
theorem weightScalar_comp (f g : X → k) (hfg : ∀ x, g x * f x = 1) (M : WeightRep D k q) :
    weightScalar f M ∘ₗ weightScalar g M = LinearMap.id :=
  M.linearMap_ext fun x v hv => by
    rw [LinearMap.comp_apply, weightScalar_apply g M hv, map_smul, weightScalar_apply f M hv, smul_smul,
      hfg, one_smul, LinearMap.id_apply]

/-- The isomorphism of a graded module with itself that multiplies the vectors of weight `x` by the
unit `f x`. -/
def weightScalarIso [IsEmpty I] (f : X → kˣ) (M : WeightRep D k q) : M ≅ M :=
  isoOfLinearEquiv
    (LinearEquiv.ofLinearMap (weightScalar (fun x => (f x : k)) M)
      (weightScalar (fun x => (((f x)⁻¹ : kˣ) : k)) M)
      (weightScalar_comp _ _ (fun x => by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]) M)
      (weightScalar_comp _ _ (fun x => by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]) M))
    (fun i => isEmptyElim i) (fun i => isEmptyElim i)
    (fun x v hv => by
      change weightScalar _ M v ∈ _
      rw [weightScalar_apply _ M hv]
      exact Submodule.smul_mem _ _ hv)
    fun x v hv => by
      change weightScalar _ M v ∈ _
      rw [weightScalar_apply _ M hv]
      exact Submodule.smul_mem _ _ hv

end WeightRep

namespace ProjectiveWeightRep

open WeightRep

variable [IsEmpty I] (β : AddChar X (AddChar X kˣ))

/-- The braiding of a bicharacter on the finitely generated projective graded modules. -/
@[instance_reducible]
def bicharacterBraided : BraidedCategory (ProjectiveWeightRep D k q) :=
  letI := WeightRep.bicharacterBraided (D := D) (q := q) β
  ObjectProperty.fullBraidedSubcategory _

/-- The **ribbon category of graded modules** attached to a bicharacter `β` of the group `X`, with
values in the units of `k`. The objects are the finitely generated projective weight representations
of a root datum without simple roots, that is, the finitely generated projective `k`-modules graded
by `X`. The braiding takes `v ⊗ w` to `β x y • w ⊗ v` for `v` of weight `x` and `w` of weight `y`,
and the twist multiplies `v` by the value `β x x` of the quadratic form of `β`.

See more: dgno-braided-fusion-i p.18
See more: dgno-braided-fusion-i p.91
Convention: the pre-modular category of the quadratic form `q(x) = β x x`, with its twist (26), for any abelian group `X`, written additively, and any commutative ring `k`; the source has finite groups and vector spaces of finite dimension. -/
@[instance_reducible]
def bicharacterRibbon :
    letI := bicharacterBraided (D := D) (q := q) β
    RibbonCategory (ProjectiveWeightRep D k q) :=
  letI := bicharacterBraided (D := D) (q := q) β
  { twist := fun M => ObjectProperty.isoMk _ (weightScalarIso (fun x => β x x) M.obj)
    twist_naturality := fun {M N} f => ObjectProperty.hom_ext _ <| WeightRep.hom_ext <|
      M.obj.linearMap_ext fun x v hv => by
        change weightScalar _ N.obj (f.hom.1 v) = f.hom.1 (weightScalar _ M.obj v)
        rw [weightScalar_apply _ _ hv, weightScalar_apply _ _ (f.hom.2.2.2 x v hv), map_smul]
    twist_tensor := fun M N => ObjectProperty.hom_ext _ <| WeightRep.hom_ext <|
      tensor_ext_weight M.obj.iSup_weight N.obj.iSup_weight fun x y v hv w hw => by
        change weightScalar _ (M.obj.tensorObj N.obj) (v ⊗ₜ w) =
          TensorProduct.map (weightScalar _ M.obj) (weightScalar _ N.obj)
            (weightedFlip _ N.obj M.obj (weightedFlip _ M.obj N.obj (v ⊗ₜ w)))
        refine (weightScalar_apply _ (M.obj.tensorObj N.obj)
          (Submodule.tmul_mem_tensorGrading hv hw)).trans ?_
        rw [weightedFlip_tmul _ M.obj N.obj hv hw, map_smul, weightedFlip_tmul _ N.obj M.obj hw hv,
          map_smul, map_smul, TensorProduct.map_tmul, weightScalar_apply _ _ hv,
          weightScalar_apply _ _ hw, TensorProduct.smul_tmul_smul, smul_smul, smul_smul,
          ← Units.val_mul, ← Units.val_mul, ← Units.val_mul]
        refine congrArg (fun c : kˣ => (c : k) • v ⊗ₜ[k] w) ?_
        simp only [AddChar.map_add_eq_mul, AddChar.mul_apply]
        ac_rfl
    twist_rightDual := fun M => ObjectProperty.hom_ext _ <| WeightRep.hom_ext <|
      M.obj.dual.linearMap_ext fun x (f : Module.Dual k M.obj.V) hf => by
        refine (weightScalar_apply _ M.obj.dual hf).trans (M.obj.linearMap_ext fun y v hv => ?_)
        refine Eq.trans ?_ (dual_apply _ f v).symm
        change ((β x x : kˣ) : k) • f v = f (weightScalar _ M.obj v)
        rw [weightScalar_apply _ _ hv, map_smul]
        by_cases hy : y = -x
        · have hb : β x x = β (-x) (-x) := by
            rw [AddChar.map_neg_eq_inv (β (-x)), eq_inv_iff_mul_eq_one, ← AddChar.mul_apply,
              ← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one, AddChar.one_apply]
          rw [hy]
          exact congrArg (fun c : kˣ => (c : k) • f v) hb
        · rw [mem_dualWeight.1 hf y hy v hv, smul_zero, smul_zero] }

end ProjectiveWeightRep

end Published3.QuantumGroup

end
