import Canon.Lemmas.TensorCat.TubeCenter
import Canon.Lemmas.TensorCat.TubeNetIso
import Canon.Published.TubeAlgebra.CenterAction
import Canon.Published.TubeAlgebra.CenterActionLaws
import Canon.Published.TubeAlgebra.PointedHalfBraiding

/-!
# Tests for the action of the tube algebra on a half-braided object

* Composition in the Drinfeld centre: for a category `C` with a finite split semisimple family of
  objects, the morphisms `W ⟶ Y` of `C` are the morphisms of the centre from the induction of `W` to
  `Y`, and a net acts on them by composition with the morphism of inductions that it gives
  (`centerHomEquiv_toCenter_comp`).
* The tube algebra of an object of a spherical fusion category is represented on the morphisms
  out of a half-braided object, and its opposite on the morphisms into it
  (`exists_representation`, `exists_representation_op`).
* Nets without a strand around the hole act by composition in `C` (`actionOnHomTo_ofHom`,
  `actionOnHomFrom_ofHom`), and the operators commute with the morphisms of the centre
  (`actionOnHomTo_comp_map`, `map_comp_actionOnHomFrom`).
* In a spherical category the two actions are adjoint for the trace pairing
  (`leftTrace_comp_actionOnHomTo`).
* Values: on the unit object with its trivial half-braiding a loop acts by its dimension
  (`actionOnHomTo_loop_unit`); in the pointed category of a group, on the line of a central element
  with the half-braiding of a character `χ`, a strand of label `a` acts by `χ a`, up to its dimension
  (`actionOnHomTo_val`, `actionOnHomFrom_val`); numbers are computed for the group of units of the
  field with five elements (`actionOnHomTo_units`, `actionOnHomFrom_units`).
-/

namespace Published.TubeAlgebra.Sanity

universe w v u

noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat

attribute [local instance] PivotalCategoryB.leftDualPairing

section General

variable (k : Type w) [CommRing k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C]

/-- A net without a strand around the hole acts on the morphisms into `X` by composition. -/
theorem actionOnHomTo_ofHom (X : DrinfeldCenter C) {V W : C} (g : V ⟶ W)
    (s : W ⟶ (DrinfeldCenter.forget C).obj X) :
    actionOnHomTo k X V W (Tube.ofHom k g) s = g ≫ s := by
  rw [Tube.ofHom, actionOnHomTo_mk, leftPartialTrace_unit, halfBraiding_unitObj]
  monoidal

/-- A net without a strand around the hole acts on the morphisms out of `X` by composition. -/
theorem actionOnHomFrom_ofHom (X : DrinfeldCenter C) {V W : C} (g : V ⟶ W)
    (s : (DrinfeldCenter.forget C).obj X ⟶ V) :
    actionOnHomFrom k X V W (Tube.ofHom k g) s = s ≫ g := by
  rw [Tube.ofHom, actionOnHomFrom_mk, rightPartialTrace_unit, halfBraiding_unitObj]
  monoidal

/-- The operators on the morphisms into objects of the centre commute with composition with
morphisms of the centre. -/
theorem actionOnHomTo_comp_map {X Y : DrinfeldCenter C} (φ : X ⟶ Y) {V W : C}
    (t : Tube.Hom k V W) (s : W ⟶ (DrinfeldCenter.forget C).obj X) :
    actionOnHomTo k Y V W t (s ≫ (DrinfeldCenter.forget C).map φ) =
      actionOnHomTo k X V W t s ≫ (DrinfeldCenter.forget C).map φ := by
  induction t using Tube.Hom.induction_on with
  | zero => simp
  | add a b ha hb =>
    rw [map_add, LinearMap.add_apply, ha, hb, map_add, LinearMap.add_apply, Preadditive.add_comp]
  | mk S f =>
    rw [actionOnHomTo_mk, actionOnHomTo_mk, ← Pivotal.leftPartialTrace_comp_right,
      comp_whiskerRight, Category.assoc, DrinfeldCenter.halfBraiding_comm]
    simp only [Category.assoc]

/-- The operators on the morphisms out of objects of the centre commute with composition with
morphisms of the centre. -/
theorem map_comp_actionOnHomFrom {X Y : DrinfeldCenter C} (φ : X ⟶ Y) {V W : C}
    (t : Tube.Hom k V W) (s : (DrinfeldCenter.forget C).obj Y ⟶ V) :
    actionOnHomFrom k X V W t ((DrinfeldCenter.forget C).map φ ≫ s) =
      (DrinfeldCenter.forget C).map φ ≫ actionOnHomFrom k Y V W t s := by
  induction t using Tube.Hom.induction_on with
  | zero => simp
  | add a b ha hb =>
    rw [map_add, LinearMap.add_apply, ha, hb, map_add, LinearMap.add_apply, Preadditive.comp_add]
  | mk S f =>
    rw [actionOnHomFrom_mk, actionOnHomFrom_mk, ← Pivotal.rightPartialTrace_comp_left,
      MonoidalCategory.whiskerLeft_comp, Category.assoc, DrinfeldCenter.halfBraiding_comm_assoc]

/-- In a spherical category the action on the morphisms into `X` and the action on the morphisms
out of `X` are adjoint for the trace pairing. -/
theorem leftTrace_comp_actionOnHomTo [IsSpherical C] (X : DrinfeldCenter C) {V W : C}
    (t : Tube.Hom k V W) (a : (DrinfeldCenter.forget C).obj X ⟶ V)
    (b : W ⟶ (DrinfeldCenter.forget C).obj X) :
    PivotalCategoryB.leftTrace (a ≫ actionOnHomTo k X V W t b) =
      PivotalCategoryB.leftTrace (actionOnHomFrom k X V W t a ≫ b) := by
  induction t using Tube.Hom.induction_on with
  | zero => simp
  | add t t' h h' =>
    rw [map_add, LinearMap.add_apply, map_add, LinearMap.add_apply, Preadditive.comp_add,
      Preadditive.add_comp, PivotalCategoryB.leftTrace_add, PivotalCategoryB.leftTrace_add, h, h']
  | mk S f =>
    rw [actionOnHomTo_mk, actionOnHomFrom_mk, ← PivotalCategoryB.leftTrace_whiskerLeft_comp,
      IsSpherical.leftTrace_eq_rightTrace, IsSpherical.leftTrace_eq_rightTrace,
      ← Pivotal.rightPartialTrace_comp_right, ← PivotalCategoryB.rightTrace_tensor]
    simp only [← Category.assoc]
    rw [PivotalCategoryB.rightTrace_comp_comm]
    simp only [Category.assoc]

/-- On the unit object with its trivial half-braiding, the loop around the hole of colour `S` sends
the identity to the dimension of `S`. -/
theorem actionOnHomTo_loop_unit (S : C) :
    actionOnHomTo k (𝟙_ (DrinfeldCenter C)) (𝟙_ C) (𝟙_ C)
      (Tube.mk k S ((ρ_ S).hom ≫ (λ_ S).inv)) (𝟙 (𝟙_ C)) = PivotalCategoryB.dim S := by
  have h : ((ρ_ S).hom ≫ (λ_ S).inv) ≫ 𝟙 (𝟙_ C) ▷ S ≫ (λ_ S ≪≫ (ρ_ S).symm).hom =
      𝟙 (S ⊗ 𝟙_ C) := by simp
  refine (actionOnHomTo_mk k (𝟙_ (DrinfeldCenter C)) S _ _).trans
    ((congrArg (Pivotal.leftPartialTrace S (Sᘁ : C)) h).trans
      ((Pivotal.leftPartialTrace_id S (Sᘁ : C) (𝟙_ C)).trans ?_))
  rw [PivotalCategoryB.dim, PivotalCategoryB.leftTrace_eq]
  simp [unitors_equal, unitors_inv_equal]

end General

section Fusion

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]

open Autonomous in
/-- In a spherical fusion category, the endomorphism algebra of a family of points in the tube
category acts on the morphisms from a half-braided object `X` to the tensor product of the
family. -/
theorem exists_representation (X : DrinfeldCenter C) (L : List C) :
    ∃ ρ : (TubeCat.obj k L ⟶ TubeCat.obj k L) →ₗ[k]
        Module.End k ((DrinfeldCenter.forget C).obj X ⟶ listObj (fun Y : C => Y) L),
      ρ (𝟙 _) = 1 ∧ (∀ s t, ρ (s ≫ t) = ρ t * ρ s) ∧
        ∀ s, ρ s = actionOnHomFrom k X (listObj (fun Y : C => Y) L) (listObj (fun Y : C => Y) L) s :=
  ⟨actionOnHomFrom k X _ _, actionOnHomFrom_id k X _, actionOnHomFrom_comp k X, fun _ => rfl⟩

open Autonomous in
/-- In a spherical fusion category, the opposite of the endomorphism algebra of a family of points in
the tube category acts on the morphisms from the tensor product of the family to a half-braided
object `X`. -/
theorem exists_representation_op (X : DrinfeldCenter C) (L : List C) :
    ∃ ρ : (TubeCat.obj k L ⟶ TubeCat.obj k L) →ₗ[k]
        Module.End k (listObj (fun Y : C => Y) L ⟶ (DrinfeldCenter.forget C).obj X),
      ρ (𝟙 _) = 1 ∧ (∀ s t, ρ (s ≫ t) = ρ s * ρ t) ∧
        ∀ s, ρ s = actionOnHomTo k X (listObj (fun Y : C => Y) L) (listObj (fun Y : C => Y) L) s :=
  ⟨actionOnHomTo k X _ _, actionOnHomTo_id k X _, actionOnHomTo_comp k X, fun _ => rfl⟩

end Fusion

section Centre

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [PivotalCategoryB C] [HasFiniteBiproducts C]
  {ι : Type*} [Fintype ι] {X : ι → C} (h : CenterInduction.IsSplitSemisimple k X)

/-- The morphism from `V` to the induction of `W` that a net gives, followed by the morphism of the
centre that extends `Φ : W ⟶ T`, is the morphism that the net makes of `Φ`. -/
theorem toUnit_adjHom (V W T : C) (b : HalfBraiding T) (t : Tube.Hom k V W) (Φ : W ⟶ T) :
    Tube.toUnit k h V W t ≫ CenterInduction.adjHom (X := X) (fun i => ((X i)ᘁ : C)) W b Φ =
      actionOnHomTo k (DrinfeldCenter.mk T b) V W t Φ := by
  induction t using Tube.Hom.induction_on with
  | zero => rw [map_zero, map_zero, zero_comp]; rfl
  | add a b ha hb => rw [map_add, Preadditive.add_comp, ha, hb, map_add]; rfl
  | mk S f =>
    refine Eq.trans ?_ (actionOnHomTo_mk k (DrinfeldCenter.mk T b) S f Φ).symm
    rw [Tube.toUnit_mk, CenterInduction.tubeUnit, Category.assoc,
      CenterInduction.iota_adjHom (fun i => ((X i)ᘁ : C)) h]
    dsimp only [CenterInduction.tubeBend, CenterInduction.adjComp, Pivotal.leftPartialTrace]
    simp only [Category.assoc, MonoidalCategory.whiskerLeft_comp]
    rfl

/-- The morphisms of `C` from `W` to an object `Y` of the Drinfeld centre are the morphisms of the
centre from the induction of `W` to `Y`. On these a net from `V` to `W` acts by composition with
the morphism of the centre from the induction of `V` to the induction of `W` that it gives. -/
theorem centerHomEquiv_toCenter_comp (V W : C) (Y : DrinfeldCenter C) (t : Tube.Hom k V W)
    (Ψ : DrinfeldCenter.induction h W ⟶ Y) :
    Tube.centerHomEquiv k h V Y (Tube.toCenter k h V W t ≫ Ψ) =
      actionOnHomTo k Y V W t (Tube.centerHomEquiv k h W Y Ψ) := by
  obtain ⟨Φ, rfl⟩ := (Tube.centerHomEquiv k h W Y).symm.surjective Ψ
  rw [LinearEquiv.apply_symm_apply]
  refine Eq.trans ?_ (toUnit_adjHom k h V W _ (Sigma.snd (show Center C from Y)) t Φ)
  rw [← Tube.centerHomEquiv_toCenter]
  exact (Category.assoc _ _ _).symm

end Centre

section Pointed

variable {k : Type w} [CommRing k] {A : Type u} [Group A] [PivotalCategoryB (PointedSkel k A)]

/-- In the pointed category of a group, a net with the strand `S` around the hole acts on the
morphisms into the line of a central element, with the half-braiding of a character `χ`, by the
value of `χ` at the label of `S`, up to the scalar of the pivotal structure. -/
theorem actionOnHomTo_val (z : A) (hz : ∀ a, z * a = a * z) (χ : A →* kˣ)
    (S V W : PointedSkel k A) (f : S ⊗ V ⟶ W ⊗ S) (s : W ⟶ ⟨z⟩) :
    (actionOnHomTo k (charLine z hz χ) V W (Tube.mk k S f) s).1 =
      χ S.as * (PivotalCategoryB.pivotalIso S).inv.1 * f.1 * s.1 := by
  refine (congrArg Subtype.val (actionOnHomTo_mk k (charLine z hz χ) S f s)).trans ?_
  simp only [Pivotal.leftPartialTrace, PivotalCategoryB.leftDualPairing_coevaluation, charLine,
    charHalfBraiding]
  simp
  ring

/-- In the pointed category of a group, a net with the strand `S` around the hole acts on the
morphisms out of the line of a central element, with the half-braiding of a character `χ`, by the
value of `χ` at the label of `S`, up to the scalar of the pivotal structure. -/
theorem actionOnHomFrom_val (z : A) (hz : ∀ a, z * a = a * z) (χ : A →* kˣ)
    (S V W : PointedSkel k A) (f : S ⊗ V ⟶ W ⊗ S) (s : ⟨z⟩ ⟶ V) :
    (actionOnHomFrom k (charLine z hz χ) V W (Tube.mk k S f) s).1 =
      χ S.as * (PivotalCategoryB.pivotalIso S).hom.1 * f.1 * s.1 := by
  refine (congrArg Subtype.val (actionOnHomFrom_mk k (charLine z hz χ) S f s)).trans ?_
  simp only [Pivotal.rightPartialTrace, PivotalCategoryB.leftDualPairing_evaluation, charLine,
    charHalfBraiding]
  simp
  ring

end Pointed

section Units

attribute [local instance] unitsPivotal

/-- Over the field with five elements, on the line of `b` with the half-braiding `a ↦ a ^ 2`, the net
with the strand of label `a` around the hole acts by `a ^ 2 * a⁻¹ = a`, since the strand has
dimension `a⁻¹`. -/
theorem actionOnHomTo_units (a b : (ZMod 5)ˣ) :
    (actionOnHomTo (ZMod 5) (charLine b (mul_comm b) (powMonoidHom 2)) ⟨b⟩ ⟨b⟩
      (Tube.mk (ZMod 5) ⟨a⟩ (PointedSkel.ofScalar (mul_comm a b) 1)) (𝟙 _)).1 = a := by
  refine (actionOnHomTo_val b (mul_comm b) (powMonoidHom 2) ⟨a⟩ ⟨b⟩ ⟨b⟩
    (PointedSkel.ofScalar (mul_comm a b) 1) (𝟙 _)).trans ?_
  rw [PointedSkel.charPivotal_inv_val]
  simp [pow_two]

/-- Over the field with five elements, on the line of `b` with the half-braiding `a ↦ a ^ 2`, the net
with the strand of label `a` around the hole acts by `a ^ 2 * a = a ^ 3` on the morphisms out of the
line, since the strand closes on the other side, where it has dimension `a`. -/
theorem actionOnHomFrom_units (a b : (ZMod 5)ˣ) :
    (actionOnHomFrom (ZMod 5) (charLine b (mul_comm b) (powMonoidHom 2)) ⟨b⟩ ⟨b⟩
      (Tube.mk (ZMod 5) ⟨a⟩ (PointedSkel.ofScalar (mul_comm a b) 1)) (𝟙 _)).1 = a ^ 3 := by
  refine (actionOnHomFrom_val b (mul_comm b) (powMonoidHom 2) ⟨a⟩ ⟨b⟩ ⟨b⟩
    (PointedSkel.ofScalar (mul_comm a b) 1) (𝟙 _)).trans ?_
  rw [PointedSkel.charPivotal_hom_val]
  simp [pow_succ]

end Units

end

end Published.TubeAlgebra.Sanity
