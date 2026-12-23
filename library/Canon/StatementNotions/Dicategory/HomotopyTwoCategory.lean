/-
The homotopy 2-category of a dicategory object.
-/
import Canon.CategoryTheory.Bicategory.Transformation
import Canon.Lemmas.StatementNotions.Dicategory.HomotopyTwoCategory

/-!
# The homotopy 2-category of a dicategory object

The 0-cells, the 1-cells and the isomorphism classes of 2-cells of a dicategory object form a
bicategory under horizontal composition.

## Main definitions

* `StatementNotions.HomotopyTwoCategory C`: the homotopy 2-category of a dicategory object `C`, whose
  objects are the `StatementNotions.HomotopyTwoCategory.Object C`.
-/

universe u v

noncomputable section

open CategoryTheory FieldTheoryResults

namespace StatementNotions

variable {K : ConcreteTwoCategory.{u, v}}

namespace HomotopyTwoCategory

/-- An *object of the homotopy 2-category* of a dicategory object `C`: a 0-cell of `C`.

See more: lurie-classification-tft-cobordism-hypothesis p.41
Convention: a type of its own for the 0-cells, as these already form a category in `C`. -/
structure Object (C : Dicategory K) where
  /-- The 0-cell. -/
  cell : C.C₀.carrier

open HomBicategory HomotopyOneCategory

variable {C : Dicategory K} {a b c : C.C₀.carrier}

/-- An isomorphism of 1-cells over identities, as an isomorphism of 1-morphisms: the class of the
2-morphism that it gives. -/
def companionIso {D E : HomBicategory C a b} (φ : D.1 ≅ E.1)
    (hs : IsEqToHom (C.s₀.toFunctor.map φ.hom)) (ht : IsEqToHom (C.t₀.toFunctor.map φ.hom)) :
    (⟨D⟩ : HomotopyOneCategory (HomBicategory C a b)) ≅ ⟨E⟩ where
  hom := homMk (companion φ hs ht)
  inv := homMk (companion φ.symm (IsEqToHom.mapIsoInv φ _) (IsEqToHom.mapIsoInv φ _))
  hom_inv_id := homMk_companion_comp_symm ..
  inv_hom_id := homMk_companion_comp_symm φ.symm _ _ hs ht

/-- The class of a 2-morphism with a 1-morphism on its left. -/
def whiskerLeftClass (D : HomBicategory C a b) {F F' : HomotopyOneCategory (HomBicategory C b c)} :
    (F ⟶ F') →
      ((⟨hcomp D F.as⟩ : HomotopyOneCategory (HomBicategory C a c)) ⟶ ⟨hcomp D F'.as⟩) :=
  Quotient.map (whiskerL D) fun _ _ w => nonempty_iso_iff.2
    ((nonempty_iso_iff.1 w).whL (composableL D _) (composableL D _))

/-- The class of a 2-morphism with a 1-morphism on its right. -/
def whiskerRightClass {D D' : HomotopyOneCategory (HomBicategory C a b)} (h : D ⟶ D')
    (F : HomBicategory C b c) :
    (⟨hcomp D.as F⟩ : HomotopyOneCategory (HomBicategory C a c)) ⟶ ⟨hcomp D'.as F⟩ :=
  Quotient.map (whiskerR · F) (fun _ _ w => nonempty_iso_iff.2
    ((nonempty_iso_iff.1 w).whR (composableR _ F) (composableR _ F))) h

/-- The homotopy 2-category of a dicategory object is a bicategory. From one 0-cell to another its
1- and 2-morphisms form the homotopy category of the bicategory of 1-cells, 2-cells and 3-cells;
composition, identities and their constraints are the horizontal ones of the dicategory object. The
associator is the class of the 2-cell that the horizontal associator gives.

See more: lurie-classification-tft-cobordism-hypothesis p.41
See more: bdh-conformal-nets-iv p.5
Convention: `D ≫ F` is `D` followed by `F`, the source's composite of `F` and `D`. -/
instance bicategory : Bicategory.{u, u} (Object C) where
  Hom a b := HomotopyOneCategory (HomBicategory C a.cell b.cell)
  id a := ⟨idOne C a.cell⟩
  comp D F := ⟨hcomp D.as F.as⟩
  homCategory _ _ := HomotopyOneCategory.category
  whiskerLeft D _ _ h := whiskerLeftClass D.as h
  whiskerRight h F := whiskerRightClass h F.as
  associator D F G := companionIso (C.hassoc D.as.1 F.as.1 G.as.1 (composable ..) (composable ..))
    (C.hassoc_source ..) (C.hassoc_target ..)
  leftUnitor D := asIso (homMk (leftOne D.as))
  rightUnitor D := asIso (homMk (rightOne D.as))
  whiskerLeft_id D F := Quotient.sound ⟨expandL D.as F.as⟩
  whiskerLeft_comp D _ _ _ := Quotient.ind fun h => Quotient.ind fun k =>
    Quotient.sound ⟨dewhiskerL D.as h k⟩
  id_whiskerLeft := Quotient.ind fun h => by
    rw [← Category.assoc, Iso.eq_comp_inv]
    exact homMk_whiskerL_leftOne h
  comp_whiskerLeft D F _ _ := Quotient.ind fun h => by
    rw [← Category.assoc, Iso.eq_comp_inv]
    exact homMk_whiskerL_assocOne D.as F.as h
  id_whiskerRight D F := Quotient.sound ⟨expandR D.as F.as⟩
  comp_whiskerRight := Quotient.ind fun h => Quotient.ind fun k F =>
    Quotient.sound ⟨dewhiskerR h k F.as⟩
  whiskerRight_id := Quotient.ind fun h => by
    rw [← Category.assoc, Iso.eq_comp_inv]
    exact homMk_whiskerR_rightOne h
  whiskerRight_comp := Quotient.ind fun h F G => by
    rw [Iso.eq_inv_comp]
    exact (homMk_whiskerR_assocOne h F.as G.as).symm
  whisker_assoc D _ _ := Quotient.ind fun h G => by
    rw [← Category.assoc, Iso.eq_comp_inv]
    exact homMk_whiskerM_assocOne D.as h G.as
  whisker_exchange := Quotient.ind fun h => Quotient.ind fun k =>
    Quotient.sound ⟨(switch h k).symm⟩
  pentagon D E F G := homMk_pentagon D.as E.as F.as G.as
  triangle D E := homMk_triangle D.as E.as

end HomotopyTwoCategory

/-- The **homotopy 2-category** of a dicategory object `C`: the bicategory whose objects are the
0-cells of `C`, whose 1-morphisms are the 1-cells and whose 2-morphisms are the isomorphism classes
of 2-cells. Two 2-cells are isomorphic when an isomorphism over identities joins them.

See more: lurie-classification-tft-cobordism-hypothesis p.41
See more: bdh-conformal-nets-iv p.5
Convention: the higher category is a dicategory object, a tricategory as in the second source; the first has an (∞, n)-category. -/
abbrev HomotopyTwoCategory (C : Dicategory K) : Bicat.{u, u, u} :=
  ⟨HomotopyTwoCategory.Object C, HomotopyTwoCategory.bicategory⟩

end StatementNotions
