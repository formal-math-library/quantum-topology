import Canon.Lemmas.Links2.GradedVect.MatAct
import Canon.Lemmas.TensorCat.LaxLineator
import Canon.Lemmas.TensorCat.Vec
import Canon.Published2.FiberAction
import Canon.TensorCat.ModuleEnd
import Mathlib.LinearAlgebra.TensorProduct.Pi

/-!
# Graded vector spaces and the dual category of the representations of a group

The representations of a group `G` act on vector spaces through the fibre functor
(`Published2.fiberAction`). A vector space graded by `G` gives an endofunctor of this module
category: an element `g` of `G` acts on the representations in degree `g`.

## Main definitions

* `Published2.GradedVect.fiberEndofunctor V`: the module endofunctor of a graded vector space `V`.
* `Published2.GradedVect.fiberDual k G`: the functor from `Vec_G` to the monoidal opposite of the
  dual category `Rep(G)*_Vec`.
-/

namespace Published2.GradedVect

open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalOpposite TensorCat

open scoped TensorProduct

universe u v

variable {k : Type u} [Field k] {G : Type v} [Group G]

attribute [local instance] fiberAction

/-- The functor `m ↦ V ⊗ m` of a graded vector space `V` with a homogeneous basis: a vector of
`V ⊗ m` is a family of vectors of `m`, its coefficients in the basis. -/
private noncomputable def tensorBasis (V : UntwistedVecG k G) :
    FGModuleCat.{u} k ⥤ FGModuleCat.{u} k where
  obj m := FGModuleCat.of k (V.1.ι → m)
  map f := FGModuleCat.ofHom (f.hom.hom.compLeft V.1.ι)

private instance (V : UntwistedVecG k G) : (tensorBasis V).Additive where
  map_add := rfl

private instance (V : UntwistedVecG k G) : (tensorBasis V).Linear k where
  map_smul _ _ := rfl

/-- The action of a group element on a representation, as an automorphism of the vector space. -/
private noncomputable def actionEquiv (X : FDRep k G) (g : G) : X.V ≃ₗ[k] X.V :=
  LinearEquiv.ofLinearMap (X.ρ g) (X.ρ g⁻¹) (by ext; simp) (by ext; simp)

/-- The isomorphism `X ⊗ (V ⊗ m) ≅ V ⊗ (X ⊗ m)` that sends `x ⊗ (v ⊗ w)`, for `v` of degree `g`, to
`v ⊗ (g x ⊗ w)`. -/
private noncomputable def lineator (V : UntwistedVecG k G) (X : FDRep k G) (m : FGModuleCat.{u} k) :
    X ⊙ₗ (tensorBasis V).obj m ≅ (tensorBasis V).obj (X ⊙ₗ m) :=
  (TensorProduct.piRight k k X.V (fun _ : V.1.ι => m) ≪≫ₗ LinearEquiv.piCongrRight fun i =>
    TensorProduct.congr (actionEquiv X (V.1.deg i)) (.refl k m)).toFGModuleCatIso

private theorem actionEquiv_comm {X Y : FDRep k G} (f : X ⟶ Y) (g : G) (x : X.V) :
    actionEquiv Y g (f.hom.hom.hom x) = f.hom.hom.hom (actionEquiv X g x) :=
  (congrArg (fun φ : X.V ⟶ Y.V => φ.hom.hom x) (f.comm _)).symm

/-- The endofunctor of the `Rep(G)`-module category `Vec` that belongs to a graded vector space `V`.
It sends a vector space `m` to `V ⊗ m`, and its module structure is the isomorphism from
`X ⊗ (V ⊗ m)` to `V ⊗ (X ⊗ m)` that sends `x ⊗ (v ⊗ w)` to `v ⊗ (g x ⊗ w)` when `v` has degree `g`.

Convention: `V` is given by a homogeneous basis, as in `TensorCat.UntwistedVecG`, so that a vector of `V ⊗ m` is the family of its coefficients, which are vectors of `m`.

See more: egno-tensor-categories p.177
See more: egno-tensor-categories p.178 -/
noncomputable def fiberEndofunctor (V : UntwistedVecG k G) :
    ModuleEnd k (FDRep k G) (FGModuleCat.{u} k) where
  toFunctor := tensorBasis V
  additive := inferInstance
  linear := inferInstance
  preservesFiniteColimits := preservesFiniteColimits_of_forall_projective _ fgModuleCat_projective
  leftLinear := leftLinearOfLaxLineator _ (lineator V)
    (fun f _ => FGModuleCat.hom_ext (TensorProduct.ext' fun x w => funext fun i =>
      congrArg (· ⊗ₜ[k] w i) (actionEquiv_comm f _ x)))
    (fun _ _ _ _ => FGModuleCat.hom_ext (TensorProduct.ext' fun _ _ => rfl))
    (fun _ _ _ => FGModuleCat.hom_ext (TensorProduct.ext_threefold fun _ _ _ => rfl))
    (fun _ => FGModuleCat.hom_ext (TensorProduct.ext' fun _ _ => rfl))

/-- The natural transformation from `V ⊗ m` to `W ⊗ m` of a morphism from `V` to `W`. -/
private noncomputable def tensorBasisMap {V W : UntwistedVecG k G} (f : V ⟶ W) :
    tensorBasis V ⟶ tensorBasis W where
  app m := FGModuleCat.ofHom (VecG.matAct m (VecG.mat f))
  naturality _ _ g := FGModuleCat.hom_ext (VecG.compLeft_comp_matAct _ g.hom.hom (VecG.mat f)).symm

private theorem lineator_naturality {V W : UntwistedVecG k G} (f : V ⟶ W) (X : FDRep k G)
    (m : FGModuleCat.{u} k) : X ⊴ₗ (tensorBasisMap f).app m ≫ (lineator W X m).hom =
      (lineator V X m).hom ≫ (tensorBasisMap f).app (X ⊙ₗ m) :=
  FGModuleCat.hom_ext (TensorProduct.ext' fun x w => funext fun j =>
    VecG.tmul_matAct (VecG.mat f) (fun i => actionEquiv X (V.1.deg i) x) _ w j fun _ hi =>
      congrArg (actionEquiv X · x) (not_not.1 (mt (VecG.mat_eq_zero f) hi)))

variable (k G)

/-- The functor from the category `Vec_G` of graded vector spaces to the dual category `Rep(G)*_Vec`
of `Rep(G)` with respect to the fibre functor, with the opposite tensor product. A graded vector
space `V` goes to the endofunctor `m ↦ V ⊗ m` of vector spaces, for which an element `g` of `G` acts
on the representations in degree `g`, and a morphism `f` to `f ⊗ m`.

Convention: the source goes from the dual category to the comodules of the Hopf algebra, for the group algebra of a finite group the graded vector spaces; this is the functor in the other direction.

See more: egno-tensor-categories p.177
See more: egno-tensor-categories p.178
See more: egno-tensor-categories p.175 -/
noncomputable def fiberDual :
    UntwistedVecG k G ⥤ (ModuleEnd k (FDRep k G) (FGModuleCat.{u} k))ᴹᵒᵖ where
  obj V := mop (fiberEndofunctor V)
  map {V W} f := Quiver.Hom.mop (X := fiberEndofunctor V) (Y := fiberEndofunctor W)
    ⟨tensorBasisMap f, fun X m => by
      change (lineator V X m).inv ≫ _ = _ ≫ (lineator W X m).inv
      exact (Iso.inv_comp_eq _).2 (((Iso.eq_comp_inv _).2 (lineator_naturality f X m)).trans
        (Category.assoc _ _ _))⟩
  map_id _ := Quiver.Hom.unmop_inj (ModuleEnd.hom_ext fun m =>
    FGModuleCat.hom_ext (VecG.matAct_one m))
  map_comp _ _ := Quiver.Hom.unmop_inj (ModuleEnd.hom_ext fun m =>
    FGModuleCat.hom_ext (VecG.matAct_mul m _ _))

end Published2.GradedVect
