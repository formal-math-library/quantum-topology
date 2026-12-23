import Canon.Other.Proofs.QuantumGroup.Unrolled.Ribbon
import Canon.Other.Proofs.QuantumGroup.Unrolled.Typical

/-!
# The one-dimensional weight modules

The modules of weights `k r` multiply as the integers add, and the twist acts on them by a sign.
-/

noncomputable section

open CategoryTheory MonoidalCategory
open scoped TensorProduct

namespace Canon.UnrolledWeightModule

open UnrolledQuantumGroup

variable {r : ℕ} [r.AtLeastTwo]

lemma lineModule_action (k : ℤ) (u : UnrolledQuantumGroup.Carrier r) (x : (lineModule r k).obj) :
    (lineModule r k).obj.action u x = lineCharacter r k u • x := rfl

lemma mem_weightSpace_lineModule (k : ℤ) (x : (lineModule r k).obj) :
    x ∈ weightSpace (lineModule r k).obj ((k : ℂ) * r) := by
  rw [mem_weightSpace, lineModule_action, lineCharacter, lift_H]

lemma lineModule_action_E (k : ℤ) (x : (lineModule r k).obj) :
    (lineModule r k).obj.action E x = 0 := by
  rw [lineModule_action, lineCharacter, lift_E, zero_smul]

lemma lineCharacter_add (j k : ℤ) :
    (Algebra.TensorProduct.lift (lineCharacter r j) (lineCharacter r k)
        fun _ _ => mul_comm _ _).comp (Bialgebra.comulAlgHom ℂ (UnrolledQuantumGroup.Carrier r)) =
      lineCharacter r (j + k) := by
  ext <;> simp [lineCharacter, ← qPow_add] <;> ring_nf

lemma lineCharacter_zero :
    lineCharacter r 0 = Bialgebra.counitAlgHom ℂ (UnrolledQuantumGroup.Carrier r) := by
  ext <;> simp [lineCharacter]

lemma tensor_lineModule_action (j k : ℤ) (u : UnrolledQuantumGroup.Carrier r) (x y : ℂ) :
    TensorProduct.lid ℂ ℂ
        (FinDimModule.tensorAction (lineModule r j).obj (lineModule r k).obj u (x ⊗ₜ y)) =
      lineCharacter r (j + k) u * (x * y) := by
  rw [← lineCharacter_add]
  show TensorProduct.lid ℂ ℂ (Module.endTensorEndAlgHom
      (Algebra.TensorProduct.map (lineModule r j).obj.action (lineModule r k).obj.action
        (Coalgebra.comul (R := ℂ) u)) (x ⊗ₜ y)) =
    Algebra.TensorProduct.lift (lineCharacter r j) (lineCharacter r k) (fun _ _ => mul_comm _ _)
      (Coalgebra.comul (R := ℂ) u) * (x * y)
  induction Coalgebra.comul (R := ℂ) u using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero, map_zero, LinearMap.zero_apply, zero_mul]; exact map_zero _
  | tmul a b =>
    show (lineCharacter r j a * x) * (lineCharacter r k b * y) =
      lineCharacter r j a * lineCharacter r k b * (x * y)
    ring
  | add a b ha hb =>
    rw [map_add, map_add, map_add, LinearMap.add_apply, add_mul]
    exact (map_add _ _ _).trans (congrArg₂ (· + ·) ha hb)

/-- The modules of weights `j r` and `k r` multiply to the module of weight `(j + k) r`. -/
def lineModuleTensorIso (j k : ℤ) :
    lineModule r j ⊗ lineModule r k ≅ lineModule r (j + k) :=
  ObjectProperty.isoMk _ <| FinDimModule.isoMk (TensorProduct.lid ℂ ℂ).toFGModuleCatIso fun u =>
    TensorProduct.ext' fun x y => tensor_lineModule_action j k u x y

/-- The module of weight zero is the unit. -/
def lineModuleZeroIso : lineModule r 0 ≅ 𝟙_ (UnrolledWeightModule r) :=
  ObjectProperty.isoMk _ <| FinDimModule.isoMk (LinearEquiv.refl ℂ ℂ).toFGModuleCatIso fun u =>
    LinearMap.ext fun x => congrArg (fun φ : UnrolledQuantumGroup.Carrier r →ₐ[ℂ] ℂ => φ u • x)
      lineCharacter_zero

lemma hom_ext_linearMap {X Y : UnrolledWeightModule r} {f g : X ⟶ Y}
    (h : linearMap f = linearMap g) : f = g :=
  ObjectProperty.hom_ext _ (FinDimModule.hom_ext (FGModuleCat.hom_ext h))

lemma linearMap_comp {X Y Z : UnrolledWeightModule r} (f : X ⟶ Y) (g : Y ⟶ Z) :
    linearMap (f ≫ g) = linearMap g ∘ₗ linearMap f := rfl

lemma linearMap_map {a b : Discrete ℤ} (f : a ⟶ b) :
    linearMap ((Discrete.functor (lineModule r)).map f) = (LinearMap.id : ℂ →ₗ[ℂ] ℂ) := by
  obtain ⟨a⟩ := a
  obtain ⟨b⟩ := b
  obtain rfl : a = b := Discrete.eq_of_hom f
  obtain rfl : f = 𝟙 _ := Subsingleton.elim _ _
  rw [CategoryTheory.Functor.map_id]
  rfl

lemma lineModule_natural_left {a b : Discrete ℤ} (f : a ⟶ b) (c : Discrete ℤ) :
    (Discrete.functor (lineModule r)).map f ▷ lineModule r c.as ≫
        (lineModuleTensorIso b.as c.as).hom =
      (lineModuleTensorIso a.as c.as).hom ≫ (Discrete.functor (lineModule r)).map (f ▷ c) := by
  obtain ⟨a⟩ := a
  obtain ⟨b⟩ := b
  obtain rfl : a = b := Discrete.eq_of_hom f
  obtain rfl : f = 𝟙 _ := Subsingleton.elim _ _
  rw [id_whiskerRight, CategoryTheory.Functor.map_id]
  exact (congrArg (· ≫ _) (id_whiskerRight _ _)).trans
    ((Category.id_comp _).trans (Category.comp_id _).symm)

lemma lineModule_natural_right {a b : Discrete ℤ} (c : Discrete ℤ) (f : a ⟶ b) :
    lineModule r c.as ◁ (Discrete.functor (lineModule r)).map f ≫
        (lineModuleTensorIso c.as b.as).hom =
      (lineModuleTensorIso c.as a.as).hom ≫ (Discrete.functor (lineModule r)).map (c ◁ f) := by
  obtain ⟨a⟩ := a
  obtain ⟨b⟩ := b
  obtain rfl : a = b := Discrete.eq_of_hom f
  obtain rfl : f = 𝟙 _ := Subsingleton.elim _ _
  rw [whiskerLeft_id, CategoryTheory.Functor.map_id]
  exact (congrArg (· ≫ _) (whiskerLeft_id _ _)).trans
    ((Category.id_comp _).trans (Category.comp_id _).symm)

lemma lid_assoc :
    (LinearMap.id : ℂ →ₗ[ℂ] ℂ) ∘ₗ (TensorProduct.lid ℂ ℂ).toLinearMap ∘ₗ
        (TensorProduct.lid ℂ ℂ).toLinearMap.rTensor ℂ =
      (TensorProduct.lid ℂ ℂ).toLinearMap ∘ₗ (TensorProduct.lid ℂ ℂ).toLinearMap.lTensor ℂ ∘ₗ
        (TensorProduct.assoc ℂ ℂ ℂ ℂ).toLinearMap :=
  TensorProduct.ext_threefold fun x y z => mul_assoc x y z

lemma rid_eq :
    (TensorProduct.rid ℂ ℂ).toLinearMap =
      LinearMap.id ∘ₗ (TensorProduct.lid ℂ ℂ).toLinearMap ∘ₗ (LinearMap.id : ℂ →ₗ[ℂ] ℂ).lTensor ℂ :=
  TensorProduct.ext' fun x y => mul_comm y x

lemma lid_eq :
    (TensorProduct.lid ℂ ℂ).toLinearMap =
      LinearMap.id ∘ₗ (TensorProduct.lid ℂ ℂ).toLinearMap ∘ₗ (LinearMap.id : ℂ →ₗ[ℂ] ℂ).rTensor ℂ :=
  TensorProduct.ext' fun _ _ => rfl

variable (r) in
/-- The integers act on the weight modules by the one-dimensional modules. -/
@[implicit_reducible]
def lineFunctorMonoidal : (Discrete.functor (lineModule r)).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := lineModuleZeroIso.symm
      μIso := fun a b => lineModuleTensorIso a.as b.as
      μIso_hom_natural_left := fun f c => lineModule_natural_left f c
      μIso_hom_natural_right := fun c f => lineModule_natural_right c f
      associativity := fun a b c => hom_ext_linearMap <| by
        rw [linearMap_comp, linearMap_comp, linearMap_comp, linearMap_comp, linearMap_map]
        exact lid_assoc
      left_unitality := fun a => hom_ext_linearMap <| by
        rw [linearMap_comp, linearMap_comp, linearMap_map]
        exact lid_eq
      right_unitality := fun a => hom_ext_linearMap <| by
        rw [linearMap_comp, linearMap_comp, linearMap_map]
        exact rid_eq }

variable (r) in
/-- An additive map into the integers followed by the one-dimensional modules is monoidal. -/
@[implicit_reducible]
def lineFunctorMonoidalComp (f : ℤ →+ ℤ) :
    (Discrete.functor fun n : ℤ => lineModule r (f n)).Monoidal :=
  letI := lineFunctorMonoidal r
  Functor.Monoidal.transport
    (Discrete.natIso fun _ => Iso.refl _ :
      Discrete.addMonoidalFunctor f ⋙ Discrete.functor (lineModule r) ≅
        Discrete.functor fun n : ℤ => lineModule r (f n))

lemma twist_lineModule (k : ℤ) :
    (RibbonCategory.twist (lineModule r k)).hom =
      qPow r (((k : ℂ) * r) ^ 2 / 2 - ((r - 1 : ℕ) : ℂ) * (k * r)) • 𝟙 (lineModule r k) := by
  refine ObjectProperty.hom_ext _ (FinDimModule.hom_ext (FGModuleCat.hom_ext
    (LinearMap.ext fun x => ?_)))
  show (LinearEquiv.ofBijective (twistOperator (lineModule r k).obj)
      (bijective_twistOperator (lineModule r k))).symm x =
        qPow r (((k : ℂ) * r) ^ 2 / 2 - ((r - 1 : ℕ) : ℂ) * (k * r)) • x
  rw [LinearEquiv.symm_apply_eq]
  show x = twistOperator (lineModule r k).obj _
  rw [map_smul, twistOperator_highest (lineModule r k).property (mem_weightSpace_lineModule k x)
    (lineModule_action_E k x), smul_smul, ← qPow_add]
  rw [sub_add_sub_cancel, sub_self, qPow_zero, one_smul]

end Canon.UnrolledWeightModule
