/-
Tests of the adjunction of external tensor products and internal homs.
-/
import Canon.Published2.GroupFunctor.InternalHomAdjunction
import Canon.TensorCat.InternalHom

/-!
# Tests: the adjunction of external tensor products and internal homs

* A morphism `φ` from `a ⊗ b` to `X` corresponds to the map that sends `x` to `φ (x ⊗ -)`.
* The unit sends `x` to `x ⊗ -`, and the counit is the evaluation.
* The representations of `G₁` act on those of `G₁ × G₂` by tensor products with their restrictions.
  For this action the adjunction makes the internal hom from `b` to `X` an internal hom in the sense
  of module categories, from the restriction of `b` to `X`.
-/

namespace Published2.GroupFunctor.InternalHomAdjunctionTest

universe u

open CategoryTheory TensorProduct MonoidalCategory CartesianMonoidalCategory

noncomputable section

variable {k : Type u} [Field k] {G₁ G₂ : CommAlgCat.{u} k ⥤ GrpCat.{u}} (b : Rep G₂)
  [Module.Finite k b] (a : Rep G₁) (X : Rep (G₁ ⊗ G₂))

theorem homEquiv_apply (φ : ((Rep.externalProduct (fst G₁ G₂) (snd G₁ G₂)).obj a).obj b ⟶ X)
    (x : a) (y : b) :
    (((Rep.internalHomAdjunction b).homEquiv a X φ).1 x).1 y = Rep.Hom.toLinearMap φ (x ⊗ₜ y) := by
  rw [Rep.internalHomAdjunction, Adjunction.mkOfHomEquiv_homEquiv]
  rfl

/-- The counit is the evaluation. -/
theorem counit_tmul (f : b ⟶ (Rep.restrict (inr G₁ G₂)).obj X) (y : b) :
    ((Rep.internalHomAdjunction b).counit.app X).1 (f ⊗ₜ[k] y) = f.1 y := rfl

/-- The unit sends `x` to `x ⊗ -`. -/
theorem unit_apply (x : a) (y : b) :
    (((Rep.internalHomAdjunction (G₁ := G₁) b).unit.app a).1 x).1 y = x ⊗ₜ[k] y := rfl

theorem act_tensor (V W : Rep G₁) (R : CommAlgCat.{u} k) (g : G₁.obj R) :
    (V ⊗ W).act R g = endMul (V.act R g) (W.act R g) := rfl

/-- The associator of the action of the representations of `G₁` on those of `G₁ × G₂`. -/
def assocIso (V W : Rep G₁) : (Rep.restrict (fst G₁ G₂)).obj (V ⊗ W) ⊗ X ≅
    (Rep.restrict (fst G₁ G₂)).obj V ⊗ (Rep.restrict (fst G₁ G₂)).obj W ⊗ X :=
  Rep.isoOfLinearEquiv (TensorProduct.assoc k V W X) fun R g => by
    rw [act_tensor, act_tensor, act_tensor, Rep.restrict_act, Rep.restrict_act, Rep.restrict_act,
      act_tensor]
    exact endMul_comp_assoc _ _ _

/-- The unit isomorphism of this action. -/
def unitIso : (Rep.restrict (fst G₁ G₂)).obj (𝟙_ (Rep G₁)) ⊗ X ≅ X :=
  Rep.isoOfLinearEquiv (TensorProduct.lid k X) fun R g => comp_lid (X.act R g)

/-- A representation of `G₁` acts on those of `G₁ × G₂` by the tensor product with its
restriction. -/
instance action : MonoidalLeftAction (Rep G₁) (Rep (G₁ ⊗ G₂)) where
  actionObj V X := (Rep.restrict (fst G₁ G₂)).obj V ⊗ X
  actionHomLeft f X := (Rep.restrict (fst G₁ G₂)).map f ▷ X
  actionHomRight V _ _ g := (Rep.restrict (fst G₁ G₂)).obj V ◁ g
  actionAssocIso V W X := assocIso X V W
  actionUnitIso := unitIso
  actionHomRight_id _ _ := whiskerLeft_id _ _
  id_actionHomLeft _ _ := Rep.hom_ext (TensorProduct.ext' fun _ _ => rfl)
  actionHom_comp _ _ _ _ := Rep.hom_ext (TensorProduct.ext' fun _ _ => rfl)
  actionAssocIso_hom_naturality _ _ _ :=
    Rep.hom_ext (TensorProduct.ext_threefold fun _ _ _ => rfl)
  actionUnitIso_hom_naturality f := Rep.hom_ext (TensorProduct.ext' fun (c : k) x =>
    (map_smul (Rep.Hom.toLinearMap f) c x))
  whiskerLeft_actionHomLeft _ _ _ _ _ :=
    Rep.hom_ext (TensorProduct.ext_threefold fun _ _ _ => rfl)
  whiskerRight_actionHomLeft _ _ _ := Rep.hom_ext (TensorProduct.ext_threefold fun _ _ _ => rfl)
  associator_actionHom _ _ _ _ := Rep.hom_ext (TensorProduct.ext_fourfold fun _ _ _ _ => rfl)
  leftUnitor_actionHom _ _ := Rep.hom_ext (TensorProduct.ext_threefold fun _ _ _ => rfl)
  rightUnitor_actionHom V X := Rep.hom_ext (TensorProduct.ext_threefold fun (v : V) (c : k) x =>
    have h : (c • v) ⊗ₜ[k] x = v ⊗ₜ[k] (c • x) := TensorProduct.smul_tmul c v x
    h)

/-- For this action the adjunction makes the internal hom from `b` to `X` an internal hom in the
sense of module categories. -/
def internalHom : TensorCat.InternalHom (Rep G₁) ((Rep.restrict (snd G₁ G₂)).obj b) X where
  obj := (Rep.internalHom b).obj X
  homEquiv a := (Rep.internalHomAdjunction b).homEquiv a X
  homEquiv_naturality f g := (Rep.internalHomAdjunction b).homEquiv_naturality_left f g

end

end Published2.GroupFunctor.InternalHomAdjunctionTest
