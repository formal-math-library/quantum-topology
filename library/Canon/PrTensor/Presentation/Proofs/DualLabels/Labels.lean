import Canon.BraidedDualizability.BrFusDuals.Proofs.Objects.Labels
import Canon.BraidedDualizability.BrFusDuals.Proofs.Objects.EvaluationRestrict

/-!
# Labels of a monoidal category by braided tensor categories

A sub-4-category `R` of `BrTens` labels a monoidal category when its objects give objects, its
central algebras morphisms, regular algebras identities, composites composites, the vector spaces
the unit and products tensor products. A presented space is labelled in this way, on points, by
every sub-4-category whose 1-morphisms it presents.

* `BraidedDualizability.DualLabels.Labels`: such labels.
* `BraidedDualizability.DualLabels.HasBopCells`: `R` contains the braiding reverse of its objects
  and each central algebra between them on the tensor category of one of them.
* `BraidedDualizability.DualLabels.hasBopCells_top`, `hasBopCells_of_isBrFus`
* `BraidedDualizability.DualLabels.Labels.ofPresentation`: the labels of a presented space.
-/

universe w' w v u

open CategoryTheory MonoidalCategory HigherCat PrTensor
open Canon.Bridge.PrTensorCells

namespace BraidedDualizability.DualLabels

variable {k : Type u} [Field k] (R : SubBrTens k)

/-- A sub-4-category has the cells needed for braiding reverses to be duals: the reverses
themselves and the central algebras between its objects on their tensor categories. -/
structure HasBopCells : Prop where
  /-- The reverse of an object is an object. -/
  obj_bop : ∀ {A : BrTensCat k}, R.obj A → R.obj A.bop
  /-- A central algebra on the tensor category of an object is a 1-morphism. -/
  one_of_toTensCat_eq : ∀ {A X Y : BrTensCat k}, R.obj A → R.obj X → R.obj Y →
    ∀ {C : CentralAlg X Y}, C.toTensCat = A.toTensCat → R.one C

/-- Labels of the objects and morphisms of a monoidal category by the objects and 1-morphisms of
a sub-4-category of `BrTens`, compatible with identities, composites, the unit and products. -/
structure Labels (C : Type w) [Category.{w'} C] [MonoidalCategory C] where
  /-- The object labelled by a braided tensor category. -/
  obj : R.Obj → C
  /-- The morphism labelled by a central algebra. -/
  arr : ∀ {X Y : R.Obj}, R.One X Y → (obj X ⟶ obj Y)
  /-- The regular algebra labels the identity. -/
  arr_regular : ∀ X : R.Obj, arr ⟨CentralAlg.regular X.1, R.one_regular X.2⟩ = 𝟙 (obj X)
  /-- A composite labels the composite. -/
  arr_composite : ∀ {X Y Z : R.Obj} {D : R.One X Y} {E : R.One Y Z} {F : R.One X Z},
    CentralAlg.Composite D.1 E.1 F.1 → arr D ≫ arr E = arr F
  /-- The vector spaces label the unit. -/
  vectIso : 𝟙_ C ≅ obj ⟨BrTensCat.vect k, R.obj_vect⟩
  /-- Products label tensor products. -/
  productIso : ∀ {X Y Z : R.Obj}, BrTensCat.Product X.1 Y.1 Z.1 → (obj X ⊗ obj Y ≅ obj Z)
  /-- Products are natural in products of central algebras. -/
  productIso_naturality : ∀ {X₁ X₂ X Y₁ Y₂ Y : R.Obj}
    {PX : BrTensCat.Product X₁.1 X₂.1 X.1} {PY : BrTensCat.Product Y₁.1 Y₂.1 Y.1}
    {D : R.One X₁ Y₁} {E : R.One X₂ Y₂} {F : R.One X Y},
      CentralAlg.Product D.1 E.1 PX PY F.1 →
        (arr D ⊗ₘ arr E) ≫ (productIso PY).hom = (productIso PX).hom ≫ arr F

variable {R}

/-- All braided tensor categories have the cells for reverses to be duals. -/
theorem hasBopCells_top : HasBopCells (⊤ : SubBrTens k) :=
  ⟨fun _ => trivial, fun _ _ _ _ _ => trivial⟩

/-- `BrFus` has the cells for reverses to be duals. -/
theorem hasBopCells_of_isBrFus (hR : R.IsBrFus) : HasBopCells R :=
  ⟨fun hA => obj_bop_of_isBrFus hR hA, fun hA hX hY _ => one_of_toTensCat_eq hR hA hX hY⟩

/-- The braiding reverse of an object. -/
abbrev bopObj (hR : HasBopCells R) (X : R.Obj) : R.Obj :=
  ⟨X.1.bop, hR.obj_bop X.2⟩

namespace Labels

section Points

variable {C : Type w} [Category.{w'} C] [MonoidalCategory C] (L : Labels R C) (hR : HasBopCells R)
  (X : R.Obj)

/-- The labelled point of an object. -/
noncomputable abbrev point : L.obj ⟨BrTensCat.vect k, R.obj_vect⟩ ⟶ L.obj X :=
  L.arr ⟨algBack (Objects.point X.1), hR.one_of_toTensCat_eq X.2 R.obj_vect X.2 rfl⟩

/-- The labelled copoint of an object. -/
noncomputable abbrev copoint : L.obj X ⟶ L.obj ⟨BrTensCat.vect k, R.obj_vect⟩ :=
  L.arr ⟨algBack (Objects.copoint X.1), hR.one_of_toTensCat_eq X.2 X.2 R.obj_vect rfl⟩

variable {X} {W : R.Obj}

/-- The unit given by the labelled coevaluation over a product. -/
noncomputable abbrev unit (ρ : BrTensCat.Product (bopObj hR X).1 X.1 W.1) :
    𝟙_ C ⟶ L.obj (bopObj hR X) ⊗ L.obj X :=
  L.vectIso.hom ≫
    L.arr ⟨coevaluation ρ, hR.one_of_toTensCat_eq X.2 R.obj_vect W.2 rfl⟩ ≫
      (L.productIso ρ).inv

/-- The counit given by the labelled evaluation over a product. -/
noncomputable abbrev counit (π : BrTensCat.Product X.1 (bopObj hR X).1 W.1) :
    L.obj X ⊗ L.obj (bopObj hR X) ⟶ 𝟙_ C :=
  (L.productIso π).hom ≫
    L.arr ⟨evaluation π, hR.one_of_toTensCat_eq X.2 W.2 R.obj_vect rfl⟩ ≫ L.vectIso.inv

end Points

variable {A : SegalGamma ⥤ NUpleSimplicialSpace.{v} 4} {S : SubBrTens k}
  (P : BrTensPresentation S A)
  (h : ∀ {X Y : BrTensCat k} {D : CentralAlg X Y}, R.one D → S.one D)

include h

/-- An object of a sub-4-category whose 1-morphisms are presented is presented. -/
theorem obj_of_one {X : BrTensCat k} (hX : R.obj X) : S.obj X :=
  S.obj_source (h (R.one_regular hX))

/-- A presented space is labelled by every sub-4-category whose 1-morphisms it presents. -/
noncomputable def ofPresentation :
    letI := (segalDiagram_hoPointsDiagram P.monoidal.1).monoidalCategory
    Labels R (gammaLevel (hoPointsDiagram P.monoidal.1) 1) :=
  letI := (segalDiagram_hoPointsDiagram P.monoidal.1).monoidalCategory
  { obj := fun X => Objects.objLabel P ⟨X.1, obj_of_one h X.2⟩
    arr := fun D => Objects.arrLabel P ⟨D.1, h D.2⟩
    arr_regular := fun X => Objects.arrLabel_regular P ⟨X.1, obj_of_one h X.2⟩
    arr_composite := fun c => Objects.arrLabel_composite P c
    vectIso := (Objects.nonempty_vectIso P).some
    productIso := fun {X Y Z} T => (Objects.exists_productIso P).choose
      (X := ⟨X.1, obj_of_one h X.2⟩) (Y := ⟨Y.1, obj_of_one h Y.2⟩) (Z := ⟨Z.1, obj_of_one h Z.2⟩) T
    productIso_naturality := fun p => (Objects.exists_productIso P).choose_spec p }

end Labels

end BraidedDualizability.DualLabels
