import Canon.Topology.Category.CompactlyGenerated.PointedSmash
import Canon.Topology.Category.CompactlyGenerated.Based
import Canon.Topology.Category.CompactlyGenerated.Equivariant


universe u

open CategoryTheory Limits KTop Topology

namespace KTopStar.Bridge


abbrev kSmashOf (A B : Obj.{u}) : Under (CompactlyGenerated.of.{u} PUnit.{u + 1}) :=
  TopCat.kSmash.{u} (X := TopCat.of A.right) (Y := TopCat.of B.right) (base A) (base B)

abbrev kSet (A B : Obj.{u}) : Setoid (A.right × B.right) :=
  TopCat.kSmashSetoid (X := TopCat.of A.right) (Y := TopCat.of B.right) (base A) (base B)

def toKSmashFun (A B : Obj.{u}) : smashK A B → Quotient (kSet A B) :=
  Quot.lift (fun z ↦ Quotient.mk (kSet A B) (fromP z)) fun _ _ h ↦
    Quotient.sound (Or.inr ⟨h.1, h.2⟩)

def ofKSmashFun (A B : Obj.{u}) : Quotient (kSet A B) → smashK A B :=
  Quotient.lift (fun p ↦ smk p.1 p.2) fun p q h ↦ by
    rcases h with h | h
    · exact congrArg (fun r : A.right × B.right ↦ smk r.1 r.2) h
    · exact Quot.sound h

theorem continuous_fromP_kProd (A B : Obj.{u}) :
    @Continuous (Pr A.right B.right) (A.right × B.right) _
      (TopCat.kProd.{u} (TopCat.of A.right) (TopCat.of B.right)).toTop.str fromP :=
  continuous_id_of_le (generatedBy_eq_compactlyGenerated (A.right × B.right)).le

theorem continuous_ofP_kProd (A B : Obj.{u}) :
    @Continuous (A.right × B.right) (Pr A.right B.right)
      (TopCat.kProd.{u} (TopCat.of A.right) (TopCat.of B.right)).toTop.str _
      (fun p ↦ ofP (A := A.right) (B := B.right) p.1 p.2) :=
  continuous_id_of_le (generatedBy_eq_compactlyGenerated (A.right × B.right)).ge

def smashHomeo (A B : Obj.{u}) : smashK A B ≃ₜ (kSmashOf A B).right where
  toFun := toKSmashFun A B
  invFun := ofKSmashFun A B
  left_inv q := by
    induction q using Quot.ind with
    | mk z => rfl
  right_inv q := by
    induction q using Quotient.ind with
    | _ p => rfl
  continuous_toFun :=
    continuous_quot_lift _ ((TopCat.kSmash.mk.{u} (base A) (base B)).continuous.comp
      (continuous_fromP_kProd A B))
  continuous_invFun := by
    let _ : TopologicalSpace (A.right × B.right) :=
      (TopCat.kProd.{u} (TopCat.of A.right) (TopCat.of B.right)).toTop.str
    exact continuous_coinduced_dom.2 (continuous_quot_mk.comp (continuous_ofP_kProd A B))

abbrev toCG : Obj.{u} ⥤ Under (CompactlyGenerated.of.{u} PUnit.{u + 1}) :=
  Under.post KTop.toCompactlyGenerated.{u}

def smashIso (A B : Obj.{u}) : toCG.obj (smash A B) ≅ kSmashOf A B :=
  Under.isoMk (CompactlyGenerated.isoOfHomeo (smashHomeo A B)) (by ext; rfl)

theorem smashIso_hom_apply (A B : Obj.{u}) (a : A.right) (b : B.right) :
    (smashIso A B).hom.right (smk a b) = Quotient.mk (kSet A B) (a, b) := rfl

theorem smashIso_inv_apply (A B : Obj.{u}) (a : A.right) (b : B.right) :
    (smashIso A B).inv.right (Quotient.mk (kSet A B) (a, b)) = smk a b := rfl


noncomputable def terminalIsoPt : (⊤_ KTop.{u}) ≅ Pt.{u} :=
  terminalIsTerminal.uniqueUpToIso ptIsTerminal

theorem terminalIsoPt_hom : terminalIsoPt.{u}.hom = ptIsTerminal.from (⊤_ KTop.{u}) := rfl

theorem terminalIsoPt_inv : terminalIsoPt.{u}.inv = terminal.from Pt.{u} := rfl

noncomputable def basedEquiv : Obj.{u} ≌ BasedObject KTop.{u} :=
  Under.mapIso terminalIsoPt

theorem basedEquiv_functor_obj_hom (A : Obj.{u}) :
    (basedEquiv.functor.obj A).hom = ptIsTerminal.from (⊤_ KTop.{u}) ≫ A.hom := rfl

theorem basedEquiv_inverse_obj_hom (X : BasedObject KTop.{u}) :
    (basedEquiv.inverse.obj X).hom = terminal.from Pt.{u} ≫ X.hom := rfl

theorem basedEquiv_obj_right (A : Obj.{u}) : (basedEquiv.functor.obj A).right = A.right := rfl

theorem basedEquiv_obj_base (A : Obj.{u}) (t : (⊤_ KTop.{u} : KTop.{u})) :
    ap (basedEquiv.functor.obj A).hom t = base A := rfl


abbrev ptT : CGWHTop.{u, u} :=
  ⟨CompactlyGenerated.of.{u} PUnit.{u + 1}, by constructor; intros; exact isClosed_discrete _⟩

def toPCGObj (A : TObj.{u}) : PointedCGWHTop.{u, u} :=
  Under.mk (X := ptT) (Y := ⟨KTop.toCompactlyGenerated.obj A.obj.right, A.property⟩)
    (ObjectProperty.homMk (ConcreteCategory.ofHom (C := CompactlyGenerated.{u, u})
      ⟨fun _ ↦ base A.obj, continuous_const⟩))

def ofPCGObj (X : PointedCGWHTop.{u, u}) : TObj.{u} :=
  ⟨ofPt (KTop.ofCompactlyGenerated.obj X.right.obj) (X.hom.hom.hom.hom PUnit.unit),
    X.right.property⟩

def toPCG : TObj.{u} ⥤ PointedCGWHTop.{u, u} where
  obj := toPCGObj
  map f := Under.homMk (ObjectProperty.homMk (KTop.toCompactlyGenerated.map f.hom.right))
    (by ext; exact ap_base f.hom)

def ofPCG : PointedCGWHTop.{u, u} ⥤ TObj.{u} where
  obj := ofPCGObj
  map f := ObjectProperty.homMk (Under.homMk (KTop.ofCompactlyGenerated.map f.right.hom)
    (by ext; exact congrArg (fun g ↦ g.hom.hom.hom PUnit.unit) (Under.w f)))

def pointedEquiv : TObj.{u} ≌ PointedCGWHTop.{u, u} where
  functor := toPCG
  inverse := ofPCG
  unitIso := NatIso.ofComponents (fun _ ↦ Iso.refl _) fun _ ↦ rfl
  counitIso := NatIso.ofComponents (fun _ ↦ Iso.refl _) fun _ ↦ rfl
  functor_unitIso_comp _ := rfl

theorem pointedEquiv_obj_right (A : TObj.{u}) :
    (pointedEquiv.functor.obj A).right.obj = KTop.toCompactlyGenerated.obj A.obj.right := rfl

theorem pointedEquiv_obj_base (A : TObj.{u}) :
    (pointedEquiv.functor.obj A).hom.hom.hom.hom PUnit.unit = base A.obj := rfl

end KTopStar.Bridge
