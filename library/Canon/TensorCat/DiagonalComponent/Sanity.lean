/-
Tests for the diagonal component categories.
-/
import Canon.TensorCat.DiagonalComponent
import Canon.TensorCat.ComponentCategory
import Canon.TensorCat.UnitComponent.Sanity
import Canon.Lemmas.TensorCat.ComponentFusion
import Canon.Lemmas.TensorCat.Equivalence.Tensor
import Canon.Lemmas.TensorCat.PairUnitComponent
import Canon.Lemmas.TensorCat.UnitComponentSimple

/-!
# Tests for the diagonal component categories

* The structure: the unit object of `C_ii` is `𝟙_i`, the tensor product, the associativity
  constraint and the sums and scalar multiples of morphisms are those of `C`, and the unit
  constraints are those of `C` composed with the inclusion of `𝟙_i`.
* The objects of `C_ii` are the objects on which the idempotent `p_i` acts as the identity
  from both sides: `C_ii` is the diagonal component subcategory of `p_i`.
* The unit object of `C` lies in `C_ii` only when `𝟙_i` is the whole unit object; the
  component `𝟙_j` lies in `C_ii` only for `j = i`; different diagonal components have only zero
  objects in common.
* Duals in `C` of objects of `C_ii` are duals in `C_ii`: if `C` is rigid, so is `C_ii`.
* The category `C_ii` is tensor equivalent, by the identity on objects and morphisms, to the
  diagonal component `TensorCat.componentMonoidalCategory` of the direct summand `𝟙_i` of the
  unit object. If `C` is a multifusion category, then `𝟙_i` is simple and `C_ii` is a
  multifusion category, a fusion category when the ground field is algebraically closed.
* In a multiring category over an algebraically closed field the endomorphisms of the unit
  object of `C_ii` are the scalars: `C_ii` is a ring category.
* Examples: for finite dimensional vector spaces `C_ii` is the whole category; for pairs of
  finite dimensional vector spaces the unit object `(k, k)` has the two components `(k, 0)` and
  `(0, k)`, the two diagonal component categories consist of the pairs `(V, 0)` and of the
  pairs `(0, W)`, and the unit object lies in no diagonal component; the monoidal category
  `C_11` has the pair `(k, 0)` as unit object and the tensor product of the first components,
  and the first component is an equivalence from `C_11` to the category of vector spaces.
-/

namespace TensorCat

namespace DiagonalComponentSanity

open CategoryTheory CategoryTheory.Limits MonoidalCategory UnitComponentSanity

universe w v u

section Structure

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  (c : UnitComponent C)

/-- The unit object of `C_ii` is the component `𝟙_i`. -/
theorem tensorUnit_obj : (𝟙_ c.diagonal.FullSubcategory).obj = c.obj :=
  rfl

/-- The tensor product of `C_ii` is the tensor product of `C`. -/
theorem tensorObj_obj (X Y : c.diagonal.FullSubcategory) : (X ⊗ Y).obj = X.obj ⊗ Y.obj :=
  rfl

/-- The tensor product of morphisms of `C_ii` is the tensor product of morphisms of `C`. -/
theorem tensorHom_hom {X₁ Y₁ X₂ Y₂ : c.diagonal.FullSubcategory} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    (f ⊗ₘ g).hom = f.hom ⊗ₘ g.hom :=
  rfl

/-- The associativity constraint of `C_ii` is the associativity constraint of `C`. -/
theorem associator_hom_hom (X Y Z : c.diagonal.FullSubcategory) :
    (α_ X Y Z).hom.hom = (α_ X.obj Y.obj Z.obj).hom :=
  rfl

/-- The left unit constraint of `C_ii` is the inclusion of `𝟙_i` into the unit object of `C`
followed by the left unit constraint of `C`. -/
theorem leftUnitor_hom_hom (X : c.diagonal.FullSubcategory) :
    (λ_ X).hom.hom = c.ι ▷ X.obj ≫ (λ_ X.obj).hom :=
  rfl

/-- The right unit constraint of `C_ii` is the inclusion of `𝟙_i` into the unit object of `C`
followed by the right unit constraint of `C`. -/
theorem rightUnitor_hom_hom (X : c.diagonal.FullSubcategory) :
    (ρ_ X).hom.hom = X.obj ◁ c.ι ≫ (ρ_ X.obj).hom :=
  rfl

/-- The inverse of the left unit constraint of `C_ii` uses the projection onto `𝟙_i`. -/
theorem leftUnitor_inv_hom (X : c.diagonal.FullSubcategory) :
    (λ_ X).inv.hom = (λ_ X.obj).inv ≫ c.π ▷ X.obj :=
  rfl

/-- The inverse of the right unit constraint of `C_ii` uses the projection onto `𝟙_i`. -/
theorem rightUnitor_inv_hom (X : c.diagonal.FullSubcategory) :
    (ρ_ X).inv.hom = (ρ_ X.obj).inv ≫ X.obj ◁ c.π :=
  rfl

/-- The canonical isomorphism `𝟙_i ⊗ 𝟙_i ≅ 𝟙_i`: the two unit constraints of `C_ii` at its
unit object agree, so the inclusion of the first factor followed by the left unit constraint
of `C` is the inclusion of the second factor followed by the right unit constraint. -/
theorem whiskerRight_ι_comp_leftUnitor :
    c.ι ▷ c.obj ≫ (λ_ c.obj).hom = c.obj ◁ c.ι ≫ (ρ_ c.obj).hom :=
  congrArg (fun f => f.hom) (unitors_equal (C := c.diagonal.FullSubcategory))

/-- Sums of morphisms of `C_ii` are sums of morphisms of `C`. -/
theorem add_hom {X Y : c.diagonal.FullSubcategory} (f g : X ⟶ Y) : (f + g).hom = f.hom + g.hom :=
  rfl

/-- Scalar multiples of morphisms of `C_ii` are scalar multiples of morphisms of `C`. -/
theorem smul_hom (k : Type w) [Semiring k] [Linear k C] {X Y : c.diagonal.FullSubcategory}
    (a : k) (f : X ⟶ Y) : (a • f).hom = a • f.hom :=
  rfl

end Structure

section Objects

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  (c : UnitComponent C)

/-- The objects of `C_ii` are the objects on which the idempotent `p_i` acts as the identity
from the left and from the right: `C_ii` is the diagonal component subcategory of `p_i`. -/
theorem diagonal_iff_componentSubcategory (X : C) :
    c.diagonal X ↔ componentSubcategory c.idem c.idem X := by
  have h := exists_iso_retract_tensor_iff c.retract X
  rwa [show c.retract.r ≫ c.retract.i = c.idem from c.π_comp_ι] at h

/-- The objects `𝟙_i ⊗ Y ⊗ 𝟙_i` lie in `C_ii`. -/
theorem diagonal_obj_tensor (Y : C) : c.diagonal (c.obj ⊗ Y ⊗ c.obj) :=
  ⟨Y, ⟨Iso.refl _⟩⟩

/-- The diagonal component `C_ii` is closed under isomorphisms. -/
theorem diagonal_of_iso {X X' : C} (e : X ≅ X') (h : c.diagonal X') : c.diagonal X := by
  obtain ⟨Y, ⟨e'⟩⟩ := h
  exact ⟨Y, ⟨e ≪≫ e'⟩⟩

/-- An object of `C_ii` is isomorphic to its tensor products with `𝟙_i` on both sides. -/
theorem nonempty_iso_obj_tensor {X : C} (h : c.diagonal X) :
    Nonempty (X ≅ c.obj ⊗ X ⊗ c.obj) := by
  have h1 : Nonempty (c.obj ⊗ X ≅ X) := ⟨(ObjectProperty.ι _).mapIso (λ_ (⟨X, h⟩ :
    c.diagonal.FullSubcategory))⟩
  have h2 : Nonempty (X ⊗ c.obj ≅ X) := ⟨(ObjectProperty.ι _).mapIso (ρ_ (⟨X, h⟩ :
    c.diagonal.FullSubcategory))⟩
  obtain ⟨e1⟩ := h1
  obtain ⟨e2⟩ := h2
  exact ⟨e1.symm ≪≫ whiskerLeftIso c.obj e2.symm⟩

/-- The unit object of `C` lies in `C_ii` only when the idempotent `p_i` is the identity,
that is when `𝟙_i` is the whole unit object. -/
theorem diagonal_unit_iff : c.diagonal (𝟙_ C) ↔ c.idem = 𝟙 (𝟙_ C) := by
  rw [diagonal_iff_componentSubcategory, ComponentSanity.unit_mem_iff]
  exact ⟨fun h => h.1, fun h => ⟨h, h⟩⟩

/-- The unit object of the diagonal component of `c` is the unit object of the diagonal
component of the retract `c.retract` of the unit object, a monoidal category on the same
objects. -/
theorem componentMonoidalCategory_unit_obj :
    (𝟙_ (componentSubcategory (c.retract.r ≫ c.retract.i)
      (c.retract.r ≫ c.retract.i)).FullSubcategory).obj =
      (𝟙_ c.diagonal.FullSubcategory).obj :=
  rfl

variable [MonoidalPreadditive C]

/-- Different diagonal components have only zero objects in common. -/
theorem isZero_of_diagonal_of_diagonal (d : UnitComponent C) (h : c.idem ≠ d.idem) {X : C}
    (hc : c.diagonal X) (hd : d.diagonal X) : IsZero X := by
  have h1 := ((diagonal_iff_componentSubcategory c X).1 hc).1
  have h2 := ((diagonal_iff_componentSubcategory d X).1 hd).1
  have h3 : (c.idem ≫ d.idem) ▷ X = 𝟙 _ := by rw [comp_whiskerRight, h1, h2, Category.comp_id]
  rw [idem_comp_idem_eq_zero_of_ne c d h, MonoidalPreadditive.zero_whiskerRight] at h3
  exact ((IsZero.iff_id_eq_zero _).2 h3.symm).of_iso (λ_ X).symm

/-- The component `𝟙_j` lies in `C_ii` only for `j = i`. -/
theorem diagonal_obj_iff (d : UnitComponent C) : c.diagonal d.obj ↔ d.idem = c.idem := by
  constructor
  · intro h
    by_contra hne
    exact not_isZero_obj d (isZero_of_diagonal_of_diagonal c d (fun h' => hne h'.symm) h
      ((diagonal_iff_componentSubcategory d _).2 (componentSubcategory_obj d)))
  · intro h
    rw [diagonal_iff_componentSubcategory, ← h]
    exact componentSubcategory_obj d

end Objects

section Duals

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  (c : UnitComponent C)

/-- Duals in `C` are duals in `C_ii`: if `(X, Y)` is an exact pairing in `C` of two objects
of `C_ii`, then it is an exact pairing in `C_ii`, with coevaluation `𝟙_i ⟶ 𝟙 ⟶ X ⊗ Y` and
evaluation `Y ⊗ X ⟶ 𝟙 ⟶ 𝟙_i`. -/
theorem nonempty_exactPairing (X Y : c.diagonal.FullSubcategory) [ExactPairing X.obj Y.obj] :
    Nonempty (ExactPairing X Y) := by
  refine ⟨{ coevaluation' := ObjectProperty.homMk (c.ι ≫ η_ X.obj Y.obj)
            evaluation' := ObjectProperty.homMk (ε_ X.obj Y.obj ≫ c.π)
            coevaluation_evaluation' := ?_
            evaluation_coevaluation' := ?_ }⟩
  · apply ObjectProperty.hom_ext
    change Y.obj ◁ (c.ι ≫ η_ X.obj Y.obj) ≫ (α_ Y.obj X.obj Y.obj).inv ≫
        (ε_ X.obj Y.obj ≫ c.π) ▷ Y.obj =
      (Y.obj ◁ c.ι ≫ (ρ_ Y.obj).hom) ≫ (λ_ Y.obj).inv ≫ c.π ▷ Y.obj
    rw [MonoidalCategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc, Category.assoc,
      ExactPairing.coevaluation_evaluation_assoc]
  · apply ObjectProperty.hom_ext
    change (c.ι ≫ η_ X.obj Y.obj) ▷ X.obj ≫ (α_ X.obj Y.obj X.obj).hom ≫
        X.obj ◁ (ε_ X.obj Y.obj ≫ c.π) =
      (c.ι ▷ X.obj ≫ (λ_ X.obj).hom) ≫ (ρ_ X.obj).inv ≫ X.obj ◁ c.π
    rw [comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc, Category.assoc,
      ExactPairing.evaluation_coevaluation_assoc]

/-- If `C` is rigid, so is `C_ii`: the duals of an object of `C_ii`, taken in `C`, lie in
`C_ii` and are its duals there. -/
theorem nonempty_rigidCategory [RigidCategory C] :
    Nonempty (RigidCategory c.diagonal.FullSubcategory) := by
  have hr : ∀ X : c.diagonal.FullSubcategory, c.diagonal (X.objᘁ) := fun X =>
    (diagonal_iff_componentSubcategory c _).2 (ComponentSanity.rightDual_mem X.obj
      ((diagonal_iff_componentSubcategory c _).1 X.property))
  have hl : ∀ X : c.diagonal.FullSubcategory, c.diagonal (ᘁX.obj) := fun X =>
    (diagonal_iff_componentSubcategory c _).2 (ComponentSanity.leftDual_mem X.obj
      ((diagonal_iff_componentSubcategory c _).1 X.property))
  refine ⟨{ rightDual := fun X => ?_, leftDual := fun X => ?_ }⟩
  · exact
      { rightDual := ⟨X.objᘁ, hr X⟩
        exact := (nonempty_exactPairing c X ⟨X.objᘁ, hr X⟩).some }
  · exact
      { leftDual := ⟨ᘁX.obj, hl X⟩
        exact := (nonempty_exactPairing c ⟨ᘁX.obj, hl X⟩ X).some }

end Duals

section Fusion

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  (c : UnitComponent C)

/-- The functor from `C_ii` to the diagonal component of the direct summand `𝟙_i` of the unit
object that is the identity on objects and on morphisms. -/
def toComponent : c.diagonal.FullSubcategory ⥤
    (componentSubcategory (c.retract.r ≫ c.retract.i)
      (c.retract.r ≫ c.retract.i)).FullSubcategory :=
  ObjectProperty.ιOfLE fun _ h => c.componentSubcategory_of_diagonal h

instance : (toComponent c).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun _ _ => Iso.refl _
      μIso_hom_natural_left := fun f X => by
        apply ObjectProperty.hom_ext
        simp [toComponent]
        rfl
      μIso_hom_natural_right := fun X f => by
        apply ObjectProperty.hom_ext
        simp [toComponent]
        rfl
      associativity := fun X Y Z => by
        apply ObjectProperty.hom_ext
        simp [toComponent]
        rfl
      left_unitality := fun X => by
        apply ObjectProperty.hom_ext
        simp [toComponent]
        rfl
      right_unitality := fun X => by
        apply ObjectProperty.hom_ext
        simp [toComponent]
        rfl }

instance : (toComponent c).Full := ObjectProperty.full_ιOfLE _

instance : (toComponent c).Faithful := ObjectProperty.faithful_ιOfLE _

instance : (toComponent c).EssSurj :=
  ⟨fun Y => ⟨⟨Y.obj, (exists_iso_retract_tensor_iff c.retract Y.obj).2 Y.property⟩,
    ⟨Iso.refl _⟩⟩⟩

instance : (toComponent c).IsEquivalence where

instance : (toComponent c).Additive where

instance (k : Type w) [Semiring k] [Linear k C] : (toComponent c).Linear k where

/-- The functor to the diagonal component of the direct summand `𝟙_i` is the identity on
objects. -/
theorem toComponent_obj_obj (X : c.diagonal.FullSubcategory) :
    ((toComponent c).obj X).obj = X.obj :=
  rfl

/-- The functor to the diagonal component of the direct summand `𝟙_i` is the identity on
morphisms. -/
theorem toComponent_map_hom {X Y : c.diagonal.FullSubcategory} (f : X ⟶ Y) :
    ((toComponent c).map f).hom = f.hom :=
  rfl

/-- The category `C_ii` is tensor equivalent to the diagonal component of the direct summand
`𝟙_i` of the unit object, the monoidal category `TensorCat.componentMonoidalCategory`, by a
functor that is the identity on objects and on morphisms. -/
theorem isTensorEquivalent_component (k : Type w) [Field k] [Linear k C] :
    IsTensorEquivalent k c.diagonal.FullSubcategory
      (componentSubcategory (c.retract.r ≫ c.retract.i)
        (c.retract.r ≫ c.retract.i)).FullSubcategory :=
  ⟨toComponent c, inferInstance,
    ⟨inferInstance, inferInstance, inferInstance, inferInstance, inferInstance⟩, inferInstance⟩

/-- The components `𝟙_i` of the unit object of a multifusion category are simple objects. -/
theorem simple_obj_of_isMultifusion (k : Type w) [Field k] [Linear k C] [IsMultifusion k C] :
    Simple c.obj :=
  c.simple_obj k

/-- The diagonal component `C_ii` of a multifusion category is a multifusion category. -/
theorem isMultifusion_diagonal (k : Type w) [Field k] [Linear k C] [IsMultifusion k C] :
    IsMultifusion k c.diagonal.FullSubcategory :=
  (isTensorEquivalent_component c k).isMultifusion_iff.2 (isMultifusion_component k c.retract)

/-- The diagonal component `C_ii` of a multifusion category over an algebraically closed
field is a fusion category. -/
theorem isFusion_diagonal (k : Type w) [Field k] [IsAlgClosed k] [Linear k C]
    [IsMultifusion k C] : IsFusion k c.diagonal.FullSubcategory :=
  (isTensorEquivalent_component c k).isFusion_iff.2
    (isFusion_component k c.retract (c.simple_obj k))

end Fusion

section Multiring

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C]
  [MonoidalCategory C] [Abelian C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]

/-- In a multiring category over an algebraically closed field the endomorphisms of the unit
object of `C_ii` are the scalars: `C_ii` is a ring category. -/
theorem bijective_smul_id_unit_of_isMultiringCategory [IsMultiringCategory k C]
    (c : UnitComponent C) :
    Function.Bijective fun a : k => a • 𝟙 (𝟙_ c.diagonal.FullSubcategory) := by
  constructor
  · intro a b hab
    have h1 : a • 𝟙 c.obj = b • 𝟙 c.obj := congrArg (fun f => f.hom) hab
    by_contra hne
    have h2 : (a - b) • 𝟙 c.obj = 0 := by rw [sub_smul, h1, sub_self]
    rcases smul_eq_zero.1 h2 with h3 | h3
    · exact hne (sub_eq_zero.1 h3)
    · exact not_isZero_obj c ((IsZero.iff_id_eq_zero _).2 h3)
  · intro f
    obtain ⟨a, ha⟩ := exists_eq_smul_id_obj_of_isMultiringCategory k c f.hom
    exact ⟨a, ObjectProperty.hom_ext _ ha.symm⟩

end Multiring

section Examples

variable (k : Type) [Field k]

/-- For the category of finite dimensional vector spaces the diagonal component of the only
component of the unit object is the whole category. -/
theorem diagonal_fgModuleCat (c : UnitComponent (FGModuleCat.{0} k)) (X : FGModuleCat.{0} k) :
    c.diagonal X := by
  rw [diagonal_iff_componentSubcategory, idem_eq_id_fgModuleCat k c]
  exact ComponentSanity.mem_id_id X

/-- For the category of finite dimensional vector spaces every vector space is an object of
the monoidal category `C_ii`. -/
theorem exists_obj_eq_fgModuleCat (c : UnitComponent (FGModuleCat.{0} k))
    (X : FGModuleCat.{0} k) : ∃ Y : c.diagonal.FullSubcategory, Y.obj = X :=
  ⟨⟨X, diagonal_fgModuleCat k c X⟩, rfl⟩

/-- For the category of finite dimensional vector spaces the unit object of the monoidal
category `C_ii` is isomorphic to the line, the unit object of the category. -/
theorem nonempty_tensorUnit_obj_iso_fgModuleCat (c : UnitComponent (FGModuleCat.{0} k)) :
    Nonempty ((𝟙_ c.diagonal.FullSubcategory).obj ≅ 𝟙_ (FGModuleCat.{0} k)) :=
  nonempty_obj_iso_unit_fgModuleCat k c

open ZeroObject in
/-- For the category of finite dimensional vector spaces the monoidal category `C_ii` has an
object that is not isomorphic to its unit object: the zero vector space. -/
theorem exists_isEmpty_iso_tensorUnit_fgModuleCat (c : UnitComponent (FGModuleCat.{0} k)) :
    ∃ X : c.diagonal.FullSubcategory, IsEmpty (X ≅ 𝟙_ c.diagonal.FullSubcategory) := by
  refine ⟨⟨0, diagonal_fgModuleCat k c 0⟩, ⟨fun e => ?_⟩⟩
  exact not_isZero_obj c ((isZero_zero _).of_iso ((ObjectProperty.ι _).mapIso e).symm)

/-- The unit object `(k, k)` of the category of pairs of finite dimensional vector spaces lies
in no diagonal component. -/
theorem not_diagonal_unit_pairs (c : UnitComponent (Discrete (Fin 2) ⥤ FGModuleCat.{0} k)) :
    ¬ c.diagonal (𝟙_ (Discrete (Fin 2) ⥤ FGModuleCat.{0} k)) := fun h =>
  not_exists_idem_eq_id_pairs k ⟨c, (diagonal_unit_iff c).1 h⟩

end Examples

section Pairs

open ZeroObject

variable (k : Type) [Field k]

/-- The unit object `(k, k)` of the category of pairs of finite dimensional vector spaces has
two components with different idempotents, `(1, 0)` and `(0, 1)`. -/
theorem pairUnitComponent_idem_ne :
    (pairUnitComponent k .left).idem ≠ (pairUnitComponent k .right).idem := fun h =>
  fgModuleCat_id_unit_ne_zero k
    (congrArg (fun α : 𝟙_ (Discrete WalkingPair ⥤ FGModuleCat.{0} k) ⟶ 𝟙_ _ =>
      α.app ⟨WalkingPair.left⟩) h)

/-- The diagonal component category of the component of the unit pair at the index `j`
consists of the pairs that are zero at the other index: for `C = Vec ⊕ Vec` the category
`C_11` consists of the pairs `(V, 0)` and `C_22` of the pairs `(0, W)`. -/
theorem diagonal_pairUnitComponent_iff (j : WalkingPair)
    (X : Discrete WalkingPair ⥤ FGModuleCat.{0} k) :
    (pairUnitComponent k j).diagonal X ↔ IsZero (X.obj ⟨WalkingPair.swap j⟩) := by
  rw [diagonal_iff_componentSubcategory]
  exact (componentSubcategory_pairUnitIdempotent_iff j j X).trans (and_self_iff)

/-- Every diagonal component category of the category of pairs of finite dimensional vector
spaces consists of the pairs that are zero at one of the two indices. -/
theorem exists_diagonal_iff_pairs (c : UnitComponent (Discrete WalkingPair ⥤ FGModuleCat.{0} k)) :
    ∃ j : WalkingPair, ∀ X : Discrete WalkingPair ⥤ FGModuleCat.{0} k,
      c.diagonal X ↔ IsZero (X.obj ⟨WalkingPair.swap j⟩) := by
  obtain ⟨j, hj⟩ := exists_idem_eq_pairUnitIdempotent k c
  refine ⟨j, fun X => ?_⟩
  rw [diagonal_iff_componentSubcategory, hj]
  exact (componentSubcategory_pairUnitIdempotent_iff j j X).trans (and_self_iff)

/-- The pair `(V, W)` lies in the diagonal component category of the first component of the
unit pair exactly when `W` is zero. -/
theorem diagonal_pairUnitComponent_left_pair (V W : FGModuleCat.{0} k) :
    (pairUnitComponent k .left).diagonal (pair V W) ↔ IsZero W :=
  diagonal_pairUnitComponent_iff k .left (pair V W)

/-- The pair `(k, 0)` is an object of the diagonal component category of the first component
of the unit pair that is not zero. -/
theorem diagonal_pair_unit_zero :
    (pairUnitComponent k .left).diagonal (pair (𝟙_ (FGModuleCat.{0} k)) 0) ∧
      ¬ IsZero (pair (𝟙_ (FGModuleCat.{0} k)) 0) :=
  ⟨(diagonal_pairUnitComponent_left_pair k _ _).2 (isZero_zero _), fun h =>
    fgModuleCat_id_unit_ne_zero k ((IsZero.iff_id_eq_zero _).1
      (show IsZero (𝟙_ (FGModuleCat.{0} k)) from (Functor.isZero_iff _).1 h ⟨WalkingPair.left⟩))⟩

/-- The pair `(0, k)` and the unit object `(k, k)` are not objects of the diagonal component
category of the first component of the unit pair. -/
theorem not_diagonal_pair_zero_unit :
    ¬ (pairUnitComponent k .left).diagonal (pair 0 (𝟙_ (FGModuleCat.{0} k))) ∧
      ¬ (pairUnitComponent k .left).diagonal (𝟙_ (Discrete WalkingPair ⥤ FGModuleCat.{0} k)) :=
  ⟨fun h => fgModuleCat_id_unit_ne_zero k ((IsZero.iff_id_eq_zero _).1
      ((diagonal_pairUnitComponent_left_pair k _ _).1 h)),
    fun h => fgModuleCat_id_unit_ne_zero k ((IsZero.iff_id_eq_zero _).1
      ((diagonal_pairUnitComponent_iff k .left _).1 h))⟩

/-- The unit object of the monoidal category `C_11` of the category of pairs of finite
dimensional vector spaces is the pair `(k, 0)`. -/
theorem tensorUnit_obj_pairs :
    (𝟙_ (pairUnitComponent k .left).diagonal.FullSubcategory).obj =
      pair (𝟙_ (FGModuleCat.{0} k)) 0 :=
  rfl

/-- The unit object of the monoidal category `C_11` of the category of pairs is not isomorphic
to the unit object `(k, k)` of the category of pairs. -/
theorem isEmpty_tensorUnit_obj_iso_unit_pairs :
    IsEmpty ((𝟙_ (pairUnitComponent k .left).diagonal.FullSubcategory).obj ≅
      𝟙_ (Discrete WalkingPair ⥤ FGModuleCat.{0} k)) :=
  ⟨fun e => by
    have e' : 𝟙_ (FGModuleCat.{0} k) ≅ (0 : FGModuleCat.{0} k) :=
      (e.app (Discrete.mk WalkingPair.right)).symm
    exact fgModuleCat_id_unit_ne_zero k
      ((IsZero.iff_id_eq_zero _).1 ((isZero_zero (FGModuleCat.{0} k)).of_iso e'))⟩

/-- The objects of the monoidal category `C_11` of the category of pairs are the pairs
`(V, 0)`: the pair `(V, W)` is an object of `C_11` exactly when `W` is zero. -/
theorem exists_obj_eq_pair_iff (V W : FGModuleCat.{0} k) :
    (∃ X : (pairUnitComponent k .left).diagonal.FullSubcategory, X.obj = pair V W) ↔
      IsZero W :=
  ⟨fun ⟨X, hX⟩ => (diagonal_pairUnitComponent_left_pair k V W).1 (hX ▸ X.property),
    fun h => ⟨⟨pair V W, (diagonal_pairUnitComponent_left_pair k V W).2 h⟩, rfl⟩⟩

/-- The tensor product of the monoidal category `C_11` of the category of pairs is the tensor
product of the first components: `(V, 0) ⊗ (V', 0)` has first component `V ⊗ V'`. -/
theorem tensorObj_obj_obj_left_pairs (X Y : (pairUnitComponent k .left).diagonal.FullSubcategory) :
    (X ⊗ Y).obj.obj ⟨WalkingPair.left⟩ =
      X.obj.obj ⟨WalkingPair.left⟩ ⊗ Y.obj.obj ⟨WalkingPair.left⟩ :=
  rfl

/-- The first component, as a functor from the monoidal category `C_11` of the category of
pairs to the category of vector spaces. -/
abbrev evalLeft : (pairUnitComponent k .left).diagonal.FullSubcategory ⥤ FGModuleCat.{0} k :=
  (pairUnitComponent k .left).diagonal.ι ⋙ (evaluation _ _).obj ⟨WalkingPair.left⟩

/-- The first component sends the unit object of `C_11` to the line, the unit object of the
category of vector spaces. -/
theorem evalLeft_obj_tensorUnit :
    (evalLeft k).obj (𝟙_ (pairUnitComponent k .left).diagonal.FullSubcategory) =
      𝟙_ (FGModuleCat.{0} k) :=
  rfl

/-- The first component sends the tensor product of `C_11` to the tensor product of vector
spaces. -/
theorem evalLeft_obj_tensorObj (X Y : (pairUnitComponent k .left).diagonal.FullSubcategory) :
    (evalLeft k).obj (X ⊗ Y) = (evalLeft k).obj X ⊗ (evalLeft k).obj Y :=
  rfl

/-- The first component is an equivalence from the category `C_11` of the category of pairs
to the category of vector spaces: for `C = Vec ⊕ Vec` the diagonal component category `C_11` is
a copy of `Vec`. -/
theorem isEquivalence_evalLeft : (evalLeft k).IsEquivalence := by
  have hz : ∀ X : (pairUnitComponent k .left).diagonal.FullSubcategory,
      IsZero (X.obj.obj ⟨WalkingPair.right⟩) := fun X =>
    (diagonal_pairUnitComponent_iff k .left X.obj).1 X.property
  have : (evalLeft k).Faithful :=
    ⟨fun {X Y} f g h => ObjectProperty.hom_ext _ (pair_hom_ext h ((hz Y).eq_of_tgt _ _))⟩
  have : (evalLeft k).Full :=
    ⟨fun {X Y} φ => ⟨ObjectProperty.homMk (mapPair φ 0), rfl⟩⟩
  have : (evalLeft k).EssSurj :=
    ⟨fun V => ⟨⟨pair V 0, (diagonal_pairUnitComponent_left_pair k V 0).2 (isZero_zero _)⟩,
      ⟨Iso.refl V⟩⟩⟩
  exact { }

end Pairs

end DiagonalComponentSanity

end TensorCat
