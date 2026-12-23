import Canon.PrTensor.Presentation.Proofs.Model.CopowerMap

/-!
# Exchanges of copowers with a bilinear bifunctor

A bifunctor that is linear and cocontinuous in each variable takes a copower in either variable
to a copower of its value: copowers pass out of the first variable, into the second, and from
the first to the second. The exchanges are characterised on the families of the copowers and
commute with the comparisons of copowers.

## Main definitions

* `BraidedDualizability.TensModel.UnitVect.Copower.pushLeft`:
  a copower passes out of the first variable;
* `BraidedDualizability.TensModel.UnitVect.Copower.pushRight`:
  a copower passes into the second variable;
* `BraidedDualizability.TensModel.UnitVect.Copower.pushMiddle`:
  a copower passes from the first to the second variable.
-/

noncomputable section

open CategoryTheory MonoidalCategory

namespace BraidedDualizability.TensModel.UnitVect.Copower

open Canon

universe u

variable {k : Type u} [Field k]
  {C : Type (u + 1)} [Category.{u} C] [Preadditive C] [Linear k C]
  {D : Type (u + 1)} [Category.{u} D] [Preadditive D] [Linear k D]
  {E : Type (u + 1)} [Category.{u} E] [Preadditive E] [Linear k E]
  (F : C ⥤ D ⥤ E) (hl : ∀ X, IsCocontinuousLinear k (F.obj X))
  (hr : ∀ Y, IsCocontinuousLinear k (F.flip.obj Y))
  (c : Copower k C) (d : Copower k D) (e : Copower k E)

/-- A copower in the first variable is the copower of the value. -/
def pushLeft (V : (code k).Obj) (X : C) (Y : D) :
    (F.obj (c.obj V X)).obj Y ≅ e.obj V ((F.obj X).obj Y) :=
  (mapIso (F.flip.obj Y) (hr Y) c e V X).symm

/-- A copower of the value is the copower in the second variable. -/
def pushRight (V : (code k).Obj) (X : C) (Y : D) :
    e.obj V ((F.obj X).obj Y) ≅ (F.obj X).obj (d.obj V Y) :=
  mapIso (F.obj X) (hl X) d e V Y

/-- A copower in the first variable is the one in the second. -/
def pushMiddle (V : (code k).Obj) (X : C) (Y : D) :
    (F.obj (c.obj V X)).obj Y ≅ (F.obj X).obj (d.obj V Y) :=
  pushLeft F hr c e V X Y ≪≫ pushRight F hl d e V X Y

variable {V V' : (code k).Obj} {X X' X₀ : C} {Y Y' Y₀ : D}

omit [Preadditive D] [Linear k D] in
/-- The exchange out of the first variable on the family. -/
@[reassoc (attr := simp)]
theorem ι_pushLeft (g : Y₀ ⟶ Y) (v : Elem V) :
    bimap F (c.ι V X v) g ≫ (pushLeft F hr c e V X Y).hom =
      bimap F (𝟙 X) g ≫ e.ι V ((F.obj X).obj Y) v := by
  have h : bimap F (c.ι V X v) g = bimap F (𝟙 X) g ≫ (F.map (c.ι V X v)).app Y := by
    simp [bimap]
  rw [h, Category.assoc, ← cancel_mono (mapIso (F.flip.obj Y) (hr Y) c e V X).hom]
  simp only [pushLeft, Iso.symm_hom, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  exact congrArg (_ ≫ ·) (ι_mapIso_hom (F.flip.obj Y) (hr Y) c e V X v).symm

omit [Preadditive D] [Linear k D] in
/-- The exchange out of the first variable after a morphism into that variable. -/
@[reassoc (attr := simp)]
theorem comp_ι_pushLeft (f : X₀ ⟶ X) (g : Y₀ ⟶ Y) (v : Elem V) :
    bimap F (f ≫ c.ι V X v) g ≫ (pushLeft F hr c e V X Y).hom =
      bimap F f g ≫ e.ι V ((F.obj X).obj Y) v := by
  rw [show bimap F (f ≫ c.ι V X v) g = bimap F f g ≫ bimap F (c.ι V X v) (𝟙 Y) by
    simp [bimap_comp], Category.assoc, ι_pushLeft]
  simp

omit [Preadditive C] [Linear k C] in
/-- The exchange into the second variable on the family. -/
@[reassoc (attr := simp)]
theorem ι_pushRight (v : Elem V) :
    e.ι V ((F.obj X).obj Y) v ≫ (pushRight F hl d e V X Y).hom =
      bimap F (𝟙 X) (d.ι V Y v) := by
  simp [pushRight, bimap]

/-- The exchange from the first to the second variable on the family. -/
@[reassoc (attr := simp)]
theorem ι_pushMiddle (g : Y₀ ⟶ Y) (v : Elem V) :
    bimap F (c.ι V X v) g ≫ (pushMiddle F hl hr c d e V X Y).hom =
      bimap F (𝟙 X) (g ≫ d.ι V Y v) := by
  simp [pushMiddle, bimap_comp]

/-- The exchange from the first to the second variable after a morphism into the first. -/
@[reassoc (attr := simp)]
theorem comp_ι_pushMiddle (f : X₀ ⟶ X) (g : Y₀ ⟶ Y) (v : Elem V) :
    bimap F (f ≫ c.ι V X v) g ≫ (pushMiddle F hl hr c d e V X Y).hom =
      bimap F f (g ≫ d.ι V Y v) := by
  simp [pushMiddle, bimap_comp]

variable [IsLocallyPresentable.{u} C] [IsLocallyPresentable.{u} D]

include hl hr in
/-- The values on two spanning families span. -/
theorem isSpanning_bimap {I J : Type*} [Small.{u} I] [Small.{u} J] {j : I → (X₀ ⟶ X)}
    (hj : IsSpanningFamily j)
    {l : J → (Y₀ ⟶ Y)} (hl' : IsSpanningFamily l) :
    IsSpanningFamily fun i : I × J ↦ bimap F (j i.1) (l i.2) :=
  hj.bimap F hl hr hl'

include hl hr in
/-- Morphisms out of the value on a spanned first variable are known on the family. -/
theorem hom_ext_fst {I : Type*} [Small.{u} I] {j : I → (X₀ ⟶ X)}
    (hj : IsSpanningFamily j) {Z : E}
    {g g' : (F.obj X).obj Y ⟶ Z}
    (h : ∀ i, bimap F (j i) (𝟙 Y) ≫ g = bimap F (j i) (𝟙 Y) ≫ g') : g = g' :=
  (isSpanning_bimap F hl hr hj (IsSpanningFamily.id Y)).hom_ext fun i ↦ h i.1

include hl in
/-- The exchange out of the first variable is natural. -/
theorem pushLeft_naturality (a : V ⟶ V') (f : X ⟶ X') (g : Y ⟶ Y') :
    bimap F (bimap c.act a f) g ≫ (pushLeft F hr c e V' X' Y').hom =
      (pushLeft F hr c e V X Y).hom ≫ bimap e.act a (bimap F f g) :=
  hom_ext_fst F hl hr (c.isSpanning V X) fun v ↦ by simp [bimap_comp_assoc]

omit [Preadditive C] [Linear k C]
  [IsLocallyPresentable.{u} C] [IsLocallyPresentable.{u} D] in
/-- The exchange into the second variable is natural. -/
theorem pushRight_naturality (a : V ⟶ V') (f : X ⟶ X') (g : Y ⟶ Y') :
    bimap e.act a (bimap F f g) ≫ (pushRight F hl d e V' X' Y').hom =
      (pushRight F hl d e V X Y).hom ≫ bimap F f (bimap d.act a g) :=
  e.hom_ext fun v ↦ by simp [bimap_comp]

/-- The exchange from the first to the second variable is natural. -/
theorem pushMiddle_naturality (a : V ⟶ V') (f : X ⟶ X') (g : Y ⟶ Y') :
    bimap F (bimap c.act a f) g ≫ (pushMiddle F hl hr c d e V' X' Y').hom =
      (pushMiddle F hl hr c d e V X Y).hom ≫ bimap F f (bimap d.act a g) := by
  simp only [pushMiddle, Iso.trans_hom, Category.assoc, ← pushRight_naturality]
  rw [reassoc_of% (pushLeft_naturality F hl hr c e a f g)]

variable (c' : Copower k C) (d' : Copower k D) (e' : Copower k E)

omit [Preadditive C] [Linear k C]
  [IsLocallyPresentable.{u} C] [IsLocallyPresentable.{u} D] in
/-- Reversed associativity commutes with two exchanges into the second variable. -/
theorem pushRight_revAssocIso (V O : (code k).Obj) (X : C) (Y : D) :
    bimap e.act (𝟙 O) (pushRight F hl d e V X Y).hom ≫
        (pushRight F hl d e O X (d.obj V Y)).hom ≫
          bimap F (𝟙 X) (revAssocIso d d d V O Y).hom =
      (revAssocIso e e e V O ((F.obj X).obj Y)).hom ≫ (pushRight F hl d e (V ⊗ O) X Y).hom :=
  e.hom_ext fun o ↦ e.hom_ext fun v ↦ by simp [bimap_comp]

/-- Commutation commutes with exchanges from the first to the second variable and into the
second. -/
theorem pushMiddle_commIso (V O : (code k).Obj) (X : C) (Y : D) :
    bimap e'.act (𝟙 O) (pushMiddle F hl hr c d e V X Y).hom ≫
        (pushRight F hl d' e' O X (d.obj V Y)).hom ≫
          bimap F (𝟙 X) (commIso d d' d d' V O Y).hom =
      (pushRight F hl d' e' O (c.obj V X) Y).hom ≫
        (pushMiddle F hl hr c d e V X (d'.obj O Y)).hom :=
  e'.hom_ext fun o ↦ hom_ext_fst F hl hr (c.isSpanning V X) fun v ↦ by
    simp [bimap_comp, bimap_comp_assoc]

/-- Associativity commutes with two exchanges from the first to the second variable. -/
theorem pushMiddle_assocIso (V O : (code k).Obj) (X : C) (Y : D) :
    bimap F (revAssocIso c c c V O X).hom (𝟙 Y) ≫
        (pushMiddle F hl hr c d e (V ⊗ O) X Y).hom ≫ bimap F (𝟙 X) (assocIso d d d V O Y).hom =
      (pushMiddle F hl hr c d e O (c.obj V X) Y).hom ≫
        (pushMiddle F hl hr c d e V X (d.obj O Y)).hom :=
  hom_ext_fst F hl hr ((c.isSpanning V X).comp (c.isSpanning O _)) fun ⟨v, o⟩ ↦ by
    simp [bimap_comp, bimap_comp_assoc]

/-- Commutation commutes with exchanges out of the first variable and into the second. -/
theorem pushLeft_commIso (V O : (code k).Obj) (X : C) (Y : D) :
    bimap e'.act (𝟙 O) (pushLeft F hr c e V X Y).hom ≫
        (commIso e e' e e' V O ((F.obj X).obj Y)).hom ≫
          bimap e.act (𝟙 V) (pushRight F hl d' e' O X Y).hom =
      (pushRight F hl d' e' O (c.obj V X) Y).hom ≫
        (pushLeft F hr c e V X (d'.obj O Y)).hom :=
  e'.hom_ext fun o ↦ hom_ext_fst F hl hr (c.isSpanning V X) fun v ↦ by
    simp [bimap_comp_assoc]

/-- Commutation in the first variable commutes with exchanges out of it and to the second. -/
theorem pushLeft_pushMiddle (V O : (code k).Obj) (X : C) (Y : D) :
    bimap F (commIso c c' c c' V O X).hom (𝟙 Y) ≫
        (pushLeft F hr c e V (c'.obj O X) Y).hom ≫
          bimap e.act (𝟙 V) (pushMiddle F hl hr c' d e O X Y).hom =
      (pushMiddle F hl hr c' d e O (c.obj V X) Y).hom ≫
        (pushLeft F hr c e V X (d.obj O Y)).hom :=
  hom_ext_fst F hl hr ((c.isSpanning V X).comp (c'.isSpanning O _)) fun ⟨v, o⟩ ↦ by
    simp [bimap_comp_assoc]

include hl in
/-- Associativity commutes with two exchanges out of the first variable. -/
theorem pushLeft_assocIso (V O : (code k).Obj) (X : C) (Y : D) :
    bimap F (assocIso c c c V O X).hom (𝟙 Y) ≫ (pushLeft F hr c e V (c.obj O X) Y).hom ≫
        bimap e.act (𝟙 V) (pushLeft F hr c e O X Y).hom =
      (pushLeft F hr c e (V ⊗ O) X Y).hom ≫ (assocIso e e e V O ((F.obj X).obj Y)).hom :=
  hom_ext_fst F hl hr (c.isSpanning_pair V O X) fun ⟨o, v⟩ ↦ by
    simp [bimap_comp_assoc]

/-- The comparisons of copowers commute with the exchanges through both variables. -/
theorem pushLeft_compareIso (V : (code k).Obj) (X : C) (Y : D) :
    (pushLeft F hr c e V X Y).hom ≫ (compareIso e e' V ((F.obj X).obj Y)).hom ≫
        (pushRight F hl d' e' V X Y).hom =
      bimap F (compareIso c c' V X).hom (𝟙 Y) ≫ (pushMiddle F hl hr c' d e V X Y).hom ≫
        bimap F (𝟙 X) (compareIso d d' V Y).hom :=
  hom_ext_fst F hl hr (c.isSpanning V X) fun v ↦ by simp [bimap_comp, bimap_comp_assoc]

/-- Passing to the second variable and back out of it is comparing in the first. -/
theorem pushMiddle_pushRight_inv (V : (code k).Obj) (X : C) (Y : D) :
    (pushMiddle F hl hr c d e V X Y).hom ≫ (pushRight F hl d e' V X Y).inv =
      bimap F (compareIso c c' V X).hom (𝟙 Y) ≫ (pushLeft F hr c' e' V X Y).hom := by
  rw [Iso.comp_inv_eq]
  exact hom_ext_fst F hl hr (c.isSpanning V X) fun v ↦ by simp [bimap_comp_assoc]

omit [IsLocallyPresentable.{u} C] [IsLocallyPresentable.{u} D] in
/-- Passing in and then to the other variable is passing in and comparing there. -/
theorem pushRight_pushMiddle_flip (V : (code k).Obj) (X : C) (Y : D) :
    (pushRight F hl d e' V X Y).hom ≫ (pushMiddle F.flip hr hl d c e V Y X).hom =
      (pushRight F.flip hr c' e' V Y X).hom ≫ bimap F (compareIso c' c V X).hom (𝟙 Y) :=
  e'.hom_ext fun v ↦ by
    rw [ι_pushRight_assoc, ← bimap_flip F, ι_pushMiddle,
      show e'.ι V ((F.obj X).obj Y) v ≫ (pushRight F.flip hr c' e' V Y X).hom ≫ _ = _ from
        ι_pushRight_assoc F.flip hr c' e' v _, bimap_flip, bimap_flip, bimap_comp]
    simp

include hl in
/-- The unit comparisons commute with the exchange out of the first variable. -/
theorem pushLeft_unitIso (X : C) (Y : D) :
    (pushLeft F hr c e (𝟙_ (code k).Obj) X Y).hom ≫ (e.unitIso ((F.obj X).obj Y)).hom =
      bimap F (c.unitIso X).hom (𝟙 Y) :=
  hom_ext_fst F hl hr (c.isSpanning_one X) fun _ ↦ by simp [bimap_comp]

omit [Preadditive D] [Linear k D]
  [IsLocallyPresentable.{u} C] [IsLocallyPresentable.{u} D] in
/-- The exchange out of the first variable at units. -/
theorem unit_pushLeft {Z : E} (u : Z ⟶ (F.obj X).obj Y) :
    u ≫ bimap F (c.ι (𝟙_ (code k).Obj) X (𝟙 _)) (𝟙 Y) ≫ (pushLeft F hr c e _ X Y).hom =
      e.ι (𝟙_ (code k).Obj) Z (𝟙 _) ≫ bimap e.act (𝟙 (𝟙_ (code k).Obj)) u := by
  simp

omit [IsLocallyPresentable.{u} C] [IsLocallyPresentable.{u} D] in
/-- The exchange from the first to the second variable at units. -/
theorem unit_pushMiddle {Z : E} (u : Z ⟶ (F.obj X).obj Y) :
    u ≫ bimap F (c.ι (𝟙_ (code k).Obj) X (𝟙 _)) (𝟙 Y) ≫
        (pushMiddle F hl hr c d e _ X Y).hom =
      u ≫ bimap F (𝟙 X) (d.ι (𝟙_ (code k).Obj) Y (𝟙 _)) := by
  simp

omit [Preadditive C] [Linear k C]
  [IsLocallyPresentable.{u} C] [IsLocallyPresentable.{u} D] in
/-- The exchange into the second variable at units. -/
theorem unit_pushRight {Z : E} (u : Z ⟶ (F.obj X).obj Y) :
    e.ι (𝟙_ (code k).Obj) Z (𝟙 _) ≫ bimap e.act (𝟙 (𝟙_ (code k).Obj)) u ≫
        (pushRight F hl d e _ X Y).hom =
      u ≫ bimap F (𝟙 X) (d.ι (𝟙_ (code k).Obj) Y (𝟙 _)) := by
  simp

end BraidedDualizability.TensModel.UnitVect.Copower

end
