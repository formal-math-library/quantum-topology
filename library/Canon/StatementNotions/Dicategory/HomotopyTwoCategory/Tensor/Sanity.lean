/-
Tests for tensor products on the homotopy 2-category of a dicategory object.
-/
import Canon.Lemmas.StatementNotions.Dicategory.CellLabels
import Canon.StatementNotions.Dicategory.HomotopyTwoCategory.LevelwiseIso
import Canon.StatementNotions.Dicategory.HomotopyTwoCategory.Sanity
import Canon.StatementNotions.Dicategory.HomotopyTwoCategory.Tensor
import Canon.StatementNotions.Dicategory.TensorOne.Sanity

/-!
# Tests for tensor products on the homotopy 2-category

The tensor product is equivalent to every pseudofunctor whose values are tensor products of cells,
so it depends on no choice. On the homotopy category it is the monoidal structure, and for conformal
nets it is the spatial tensor product of nets, defects and sectors. Elements of a monoid multiply in
their order, weights of 1-cells and labels of 2-cells multiply, and the constraints have the label
`1`.
-/

noncomputable section

namespace StatementNotions.HomotopyTwoCategoryTensorSanity

open CategoryTheory MonoidalCategory Bicategory FieldTheoryResults FieldTheoryResults.ConcreteTwoCategory HomBicategory
  HomotopyTwoCategory HomotopyTwoCategorySanity Smc CellClasses
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

attribute [local instance] Smc.monoidal Smc.symmetric Smc.braided

/-! ### Tensor products of cells -/

section General

universe u v

variable {C : Dicategory smc.{u, v}} {a a' b b' : C.C₀.carrier}

/-- The tensor product of two 1-morphisms. -/
abbrev tensorMap {X X' Y Y' : HomotopyTwoCategory C} (f : X ⟶ X') (g : Y ⟶ Y') :
    (tensor C).obj (X, Y) ⟶ (tensor C).obj (X', Y') :=
  (tensor C).map (f ×ₘ g)

/-- **The tensor product of two 1-morphisms is isomorphic to every 1-morphism isomorphic to the
tensor product of the 1-cells**, over the comparisons of tensor products of sources and targets. -/
theorem nonempty_tensorMap_iso (D : HomBicategory C a a') (E : HomBicategory C b b')
    (F : HomBicategory C (a ⊗ b) (a' ⊗ b'))
    (h : HasSquare C (Smc.tensorator C.s₀ D.1 E.1).hom (Smc.tensorator C.t₀ D.1 E.1).hom F.1
      (D.1 ⊗ E.1)) :
    Nonempty (tensorMap (one D) (one E) ≅ one F) :=
  nonempty_iso_iff.2 (HoCatSanity.oneClass_eq_iff_equivalent.1
    (HoCatMonoidalSanity.tensorHom_oneClass D E F h))

/-- **The tensor product of the classes of two 2-cells is the class of each of their tensor
products.** -/
theorem map₂_two {D D' : HomBicategory C a a'} {E E' : HomBicategory C b b'} (h : D ⟶ D')
    (g : E ⟶ E') {x : tensorOne D E ⟶ tensorOne D' E'} (hx : IsTensorTwo h g x) :
    (tensor C).map₂ (two h ×ₘ two g : one D ×ₘ one E ⟶ one D' ×ₘ one E') = two x :=
  two_eq_iff.2 ((isTensorTwo_tensorTwo h g).unique hx)

/-- **Classes of 1-morphisms have the tensor product of the homotopy category.** -/
theorem map_tensorHom (D : HomBicategory C a a') (E : HomBicategory C b b') :
    (HoCatSanity.toHomotopyOneCategory C).map (HoCat.oneClass D ⊗ₘ HoCat.oneClass E) =
      HomotopyOneCategory.homMk (tensorMap (one D) (one E)) := rfl

/-- **Tensor products of adjoint 1-morphisms are adjoint.** -/
theorem nonempty_adjunction {X X' Y Y' : HomotopyTwoCategory C} {f : X ⟶ X'} {g : X' ⟶ X}
    {f' : Y ⟶ Y'} {g' : Y' ⟶ Y} (α : f ⊣ g) (β : f' ⊣ g') :
    Nonempty (tensorMap f f' ⊣ tensorMap g g') :=
  ⟨(tensor C).mapAdjunction (f := f ×ₘ f') (g := g ×ₘ g')
    { unit := α.unit ×ₘ β.unit
      counit := α.counit ×ₘ β.counit
      left_triangle := Prod.ext α.left_triangle β.left_triangle
      right_triangle := Prod.ext α.right_triangle β.right_triangle }⟩

/-- Comparisons of the values of a pseudofunctor on pairs with tensor products of cells, which also
give its constraints. -/
structure TensorComparison
    (T : HomotopyTwoCategory C × HomotopyTwoCategory C ⥤ᵖ HomotopyTwoCategory C) where
  /-- The comparisons of 0-cells. -/
  obj (X : HomotopyTwoCategory C × HomotopyTwoCategory C) : (T.obj X).cell ≅ X.1.cell ⊗ X.2.cell
  /-- The comparisons of 1-cells. -/
  map {X Y : HomotopyTwoCategory C × HomotopyTwoCategory C} (f : X ⟶ Y) :
    (T.map f).as.1 ≅ f.1.as.1 ⊗ f.2.as.1
  source {X Y : HomotopyTwoCategory C × HomotopyTwoCategory C} (f : X ⟶ Y) :
    IsEqUpTo (mapTensorIso C.s₀ (map f)).hom (obj X).hom
  target {X Y : HomotopyTwoCategory C × HomotopyTwoCategory C} (f : X ⟶ Y) :
    IsEqUpTo (mapTensorIso C.t₀ (map f)).hom (obj Y).hom
  map₂ {X Y : HomotopyTwoCategory C × HomotopyTwoCategory C} {f g : X ⟶ Y} (h : f.1.as ⟶ g.1.as)
    (k : f.2.as ⟶ g.2.as) : ∃ x : (T.map f).as ⟶ (T.map g).as,
      T.map₂ (two h ×ₘ two k : f ⟶ g) = two x ∧ IsTensorCell (map f) (map g) h.1 k.1 x.1
  mapId (X : HomotopyTwoCategory C × HomotopyTwoCategory C) :
    IsCompanionClass (map (𝟙 X) ≪≫ (mapTensorIso C.id₁ (obj X)).symm).hom (T.mapId X).hom
  mapComp {X Y Z : HomotopyTwoCategory C × HomotopyTwoCategory C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    IsCompanionClass (map (f ≫ g) ≪≫ (hcompTensorIso (map f) (map g)
      (composable (T.map f).as (T.map g).as) (composable f.1.as g.1.as) (composable f.2.as g.2.as)
        ((target f).trans (source g).symm)).symm).hom (T.mapComp f g).hom

/-- **The tensor product is equivalent to every pseudofunctor whose values are tensor products of
cells**, by the comparisons of 0-cells. -/
theorem exists_equivalence {T : HomotopyTwoCategory C × HomotopyTwoCategory C ⥤ᵖ
    HomotopyTwoCategory C} (t : TensorComparison T) :
    ∃ e : T ≌ tensor C, ∀ X, e.hom.app X = companionHom (t.obj X).hom := by
  have hf {X Y : HomotopyTwoCategory C × HomotopyTwoCategory C} (f : X ⟶ Y) :
      IsOver (D := T.map f) (E := (tensor C).map f) (t.obj X).hom (t.obj Y).hom
        (t.map f ≪≫ (tensorOneIso f.1.as f.2.as).symm).hom :=
    ⟨isEqUpTo_trans_symm _ (t.source f) (isEqToHom_tensorOneIso_source ..),
      isEqUpTo_trans_symm _ (t.target f) (isEqToHom_tensorOneIso_target ..)⟩
  refine ⟨equivalenceOfIso
    { app := fun X => companionHom (t.obj X).hom
      naturality := fun f => companionSquare (hf f)
      naturality_naturality := fun ⟨η, θ⟩ => companionSquare_naturality _ _ ?_
      naturality_id := fun X => companionSquare_unit _ ?_
      naturality_comp := fun f g => companionSquare_split _ _ _ ?_ } t.obj fun _ => rfl,
    fun _ => rfl⟩
  · obtain ⟨h, rfl⟩ := Quotient.exists_rep η
    obtain ⟨k, rfl⟩ := Quotient.exists_rep θ
    obtain ⟨x, hx, hx'⟩ := t.map₂ h k
    exact ⟨x, _, hx.symm, rfl, hx'.joins (isTensorTwo_tensorTwo h k).isTensorCell⟩
  · have h := isCompanionClass_companionIso (D := (tensor C).map (𝟙 X))
      (E := 𝟙 ((tensor C).obj X)) (tensorIdOneIso X.1.cell X.2.cell)
        (isEqToHom_tensorIdOneIso_source ..) (isEqToHom_tensorIdOneIso_target ..)
    exact (t.mapId X).corresponds h (by
      rw [tensorIdOneIso_eq]
      exact trans_symm_hom_comp_eq (map_comp_mapTensorIso_refl C.id₁ (t.obj X)))
  · have h := isCompanionClass_companionIso (D := (tensor C).map (f ≫ g))
      (E := (tensor C).map f ≫ (tensor C).map g) (interchangeOne f.1.as g.1.as f.2.as g.2.as)
        (isEqToHom_interchangeOne_source ..) (isEqToHom_interchangeOne_target ..)
    exact (t.mapComp f g).corresponds h (by
      rw [interchangeOne_eq]
      exact trans_symm_hom_comp_eq (mapH_comp_hcompTensorIso_self (trans_symm_hom_comp _ _)
        (trans_symm_hom_comp _ _) _ _ _ _ _))

variable (C) in
/-- The values of the tensor product are tensor products of cells. -/
def tensorComparison : TensorComparison (tensor C) where
  obj X := .refl (X.1.cell ⊗ X.2.cell)
  map f := tensorOneIso f.1.as f.2.as
  source f := (isEqToHom_tensorOneIso_source ..).isEqUpTo (tensorOne f.1.as f.2.as).2.1
  target f := (isEqToHom_tensorOneIso_target ..).isEqUpTo (tensorOne f.1.as f.2.as).2.2
  map₂ h k := ⟨_, rfl, (isTensorTwo_tensorTwo h k).isTensorCell⟩
  mapId X := tensorIdOneIso_eq X.1.cell X.2.cell ▸ isCompanionClass_companionIso ..
  mapComp f g := interchangeOne_eq f.1.as g.1.as f.2.as g.2.as ▸ isCompanionClass_companionIso ..

end General

/-! ### Conformal nets -/

section Nets

open ConformalNets

/-- **The tensor product of nets is their spatial tensor product.** -/
theorem tensor_obj_net {T : SpatialTensor} {C : Dicategory smc.{1, 0}}
    (h : HasNetTensorCells T C.toCells) {A B : FiniteNet} {a b : C.C₀.carrier} (ha : HEq a A)
    (hb : HEq b B) : HEq ((tensor C).obj (⟨a⟩, ⟨b⟩)).cell (T.monoidalNet.tensorObj A B) :=
  HoCatMonoidalSanity.tensorObj_net h ha hb

/-- **The tensor product of defects is their spatial tensor product**, up to isomorphism. -/
theorem exists_iso_defect {T : SpatialTensor} {C : Dicategory smc.{1, 0}}
    (h : HasNetTensorCells T C.toCells) {a a' b b' : C.C₀.carrier} (D : HomBicategory C a a')
    (E : HomBicategory C b b') {X Y : DefectObj} (hX : HEq D.1 X) (hY : HEq E.1 Y) :
    ∃ F : C.C₁.carrier, HEq F (T.monoidalDefect.tensorObj X Y) ∧
      Nonempty ((tensorMap (one D) (one E)).as.1 ≅ F) :=
  TensorOneSanity.exists_iso_defect h D E hX hY

/-- **The tensor product of sectors is their spatial tensor product**, up to isomorphism. -/
theorem exists_iso_sector {T : SpatialTensor} {C : Dicategory smc.{1, 0}}
    (h : HasNetTensorCells T C.toCells) {X X' Y Y' : HomotopyTwoCategory C} {D D' : X ⟶ X'}
    {E E' : Y ⟶ Y'} (x : D.as ⟶ D'.as) (y : E.as ⟶ E'.as) {H K : SectorObj} (hH : HEq x.1 H)
    (hK : HEq y.1 K) : ∃ z : (tensorMap D E).as ⟶ (tensorMap D' E').as,
      (tensor C).map₂ (two x ×ₘ two y : D ×ₘ E ⟶ D' ×ₘ E') = two z ∧
        ∃ F, HEq F (T.monoidalSector.tensorObj H K) ∧ Nonempty (z.1 ≅ F) :=
  have ⟨e, _⟩ := isTensorTwo_tensorTwo x y
  ⟨_, rfl, _, HoCatMonoidalSanity.heq_tensorObj (Y := T.sectorObj) h.eq.1.2.2 hH hK, ⟨e⟩⟩

end Nets

/-! ### Elements with a degree and weights -/

section Graded

open Graded HoCatSanity

variable {N Q M : Type} [Monoid N] [CommMonoid Q] [CommMonoid M] (d : N →* Q) (r : Con M)

/-- **The tensor product of two elements is their product**, in this order. -/
theorem tensor_obj_graded (a b : N) : (tensor (Graded.dicategory d r)).obj
    (⟨(⟨a⟩ : DegreeCategory d)⟩, ⟨(⟨b⟩ : DegreeCategory d)⟩) = ⟨(⟨a * b⟩ : DegreeCategory d)⟩ :=
  rfl

variable {d} in
/-- **The weights of a tensor product multiply.** -/
theorem nonempty_iso_arrow {a a' b b' : N} (h : d a = d a') (h' : d b = d b') (m n : M) :
    Nonempty (tensorMap (one (arrow r h m)) (one (arrow r h' n)) ≅
      one (arrow r (by rw [map_mul, map_mul, h, h'] : d (a * b) = d (a' * b')) (m * n))) :=
  nonempty_tensorMap_iso _ _ _ ⟨Iso.refl _, DegreeCategory.isEqUpTo d rfl rfl,
    DegreeCategory.isEqUpTo d rfl rfl⟩

end Graded

/-! ### Labelled 2-cells -/

section Labelled

variable {N A : Type} [CommMonoid N] [CommMonoid A]
  {X Y Z X' Y' Z' : HomotopyTwoCategory (LabelledCells.dicategory N A)}

/-- **Tensor products multiply the labels of 2-morphisms.** -/
theorem label_map₂ {f g : X ⟶ Y} {f' g' : X' ⟶ Y'} (η : f ⟶ g) (θ : f' ⟶ g') :
    label ((tensor (LabelledCells.dicategory N A)).map₂ (η ×ₘ θ : f ×ₘ f' ⟶ g ×ₘ g')) =
      label η * label θ := by
  refine Quotient.inductionOn₂ η θ fun h k => ?_
  obtain ⟨e, -, -⟩ := isTensorTwo_tensorTwo h k
  exact congrArg Prod.snd (PLift.down e.hom)

/-- **The constraints have the label `1`.** -/
theorem label_constraints (f : X ⟶ Y) (g : Y ⟶ Z) (f' : X' ⟶ Y') (g' : Y' ⟶ Z') :
    label ((tensor (LabelledCells.dicategory N A)).mapComp (f ×ₘ f') (g ×ₘ g')).hom = 1 ∧
      label ((tensor (LabelledCells.dicategory N A)).mapId (X, X')).hom = 1 := by
  constructor
  · obtain ⟨e, -, -⟩ := isCompanion_companion (interchangeOne f.as g.as f'.as g'.as)
      (isEqToHom_interchangeOne_source ..) (isEqToHom_interchangeOne_target ..)
    exact (congrArg Prod.snd (PLift.down e.hom)).symm
  · obtain ⟨e, -, -⟩ := isCompanion_companion (tensorIdOneIso X.cell X'.cell)
      (isEqToHom_tensorIdOneIso_source ..) (isEqToHom_tensorIdOneIso_target ..)
    exact (congrArg Prod.snd (PLift.down e.hom)).symm

end Labelled

end StatementNotions.HomotopyTwoCategoryTensorSanity

end
