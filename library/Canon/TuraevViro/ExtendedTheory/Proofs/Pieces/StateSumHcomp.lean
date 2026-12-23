/-
Horizontal composites of paragraphs act on glued vectors factor by factor.
-/
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.GluedValue
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.SeamAssociator
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.StateSumAction

/-!
# The action of horizontal composites

The absorption of a cylinder at a seam is natural in isomorphisms of the two bordisms.  So the
value of a horizontal composite of paragraphs carries a glued vector of a choice of pieces to the
glued vector of the values.

## Main results

* `ofDiffeo_seam_natural`: the absorption of a cylinder at a seam is natural.
* `PieceChoice.act_hcomp`: horizontal composites act on glued vectors factor by factor.
-/

universe w v u

open Function CategoryTheory Bicategory BordismB DefectTQFT TuraevViro
open TuraevViro.Excision
open BordismPresentation.Surfaces (circles)
open BordismPresentation.Generation (valueBordism)
open scoped CategoryTheory.Bicategory

noncomputable section

namespace ShortProofs.TuraevViroExtended.Pieces

open TwoBordism (Class)

attribute [local instance] TensorCat.centerPreadditive TensorCat.centerLinear

section Seam

variable {X Y Z : (BordismBicat 1).carrier} {f f' : X ⟶ Y} {g g' : Y ⟶ Z}

/-- Composites of isomorphisms are composites of classes. -/
theorem ofDiffeo_trans {h h' h'' : X ⟶ Y} (p : CollarDiffeo (M := X.as) (N := Y.as) h h')
    (q : CollarDiffeo (M := X.as) (N := Y.as) h' h'') :
    @Eq (h ⟶ h'') (Class.ofDiffeo (p.trans q))
      ((Class.ofDiffeo p : h ⟶ h') ≫ (Class.ofDiffeo q : h' ⟶ h'')) :=
  (Class.vcomp_ofDiffeo p q).symm

/-- The absorption of a cylinder at a seam is natural. -/
theorem ofDiffeo_seam_natural
    (u : CollarDiffeo (BordismB.glue (M := X.as) (N := Y.as) f (BordismB.cylinder Y.as)) f)
    (hu : @Eq (f ≫ 𝟙 Y ⟶ f) (Class.ofDiffeo u) (ρ_ f).hom)
    (u' : CollarDiffeo (BordismB.glue (M := X.as) (N := Y.as) f' (BordismB.cylinder Y.as)) f')
    (hu' : @Eq (f' ≫ 𝟙 Y ⟶ f') (Class.ofDiffeo u') (ρ_ f').hom)
    (p : CollarDiffeo (M := X.as) (N := Y.as) f f')
    (q : CollarDiffeo (M := Y.as) (N := Z.as) g g') :
    Class.ofDiffeo ((glueDiffeo u (CollarDiffeo.refl g)).trans (glueDiffeo p q)) =
      Class.ofDiffeo ((glueDiffeo (glueDiffeo p (CollarDiffeo.refl (BordismB.cylinder Y.as))) q).trans
        (glueDiffeo u' (CollarDiffeo.refl g'))) := by
  have hid : ∀ {A B : (BordismBicat 1).carrier} (h : A ⟶ B),
      @Eq (h ⟶ h) (Class.ofDiffeo (CollarDiffeo.refl (M := A.as) (N := B.as) h)) (𝟙 h) :=
    fun _ => Class.ofDiffeo_refl _
  set P : f ⟶ f' := Class.ofDiffeo p with hP
  set Q : g ⟶ g' := Class.ofDiffeo q with hQ
  have e₁ := (ofDiffeo_glueDiffeo (f := f ≫ 𝟙 Y) (f' := f) (g := g) (g' := g) u
    (CollarDiffeo.refl g)).trans (congrArg₂ (fun a b => CategoryStruct.comp (obj := X ⟶ Z) a b)
      (congrArg (fun c : f ≫ 𝟙 Y ⟶ f => c ▷ g) hu) (congrArg (fun c : g ⟶ g => f ◁ c) (hid g)))
  have e₂ := ofDiffeo_glueDiffeo (f := f) (f' := f') (g := g) (g' := g') p q
  have hp : @Eq (f ≫ 𝟙 Y ⟶ f' ≫ 𝟙 Y)
      (Class.ofDiffeo (glueDiffeo p (CollarDiffeo.refl (BordismB.cylinder Y.as)))) (P ▷ 𝟙 Y) :=
    (ofDiffeo_glueDiffeo (Y := Y) (g := 𝟙 Y) (g' := 𝟙 Y) p _).trans
      ((congrArg (fun c : 𝟙 Y ⟶ 𝟙 Y => CategoryStruct.comp (obj := X ⟶ Y) (P ▷ 𝟙 Y) (f' ◁ c))
        (hid (𝟙 Y))).trans (by simp))
  have e₃ := (ofDiffeo_glueDiffeo (f := f ≫ 𝟙 Y) (f' := f' ≫ 𝟙 Y) (g := g) (g' := g')
    (glueDiffeo p (CollarDiffeo.refl (BordismB.cylinder Y.as))) q).trans
      (congrArg (fun c : f ≫ 𝟙 Y ⟶ f' ≫ 𝟙 Y =>
        CategoryStruct.comp (obj := X ⟶ Z) (c ▷ g) ((f' ≫ 𝟙 Y) ◁ Q)) hp)
  have e₄ := (ofDiffeo_glueDiffeo (f := f' ≫ 𝟙 Y) (f' := f') (g := g') (g' := g') u'
    (CollarDiffeo.refl g')).trans (congrArg₂ (fun a b => CategoryStruct.comp (obj := X ⟶ Z) a b)
      (congrArg (fun c : f' ≫ 𝟙 Y ⟶ f' => c ▷ g') hu') (congrArg (fun c : g' ⟶ g' => f' ◁ c) (hid g')))
  refine (ofDiffeo_trans (X := X) (Y := Z) (h := (f ≫ 𝟙 Y) ≫ g) (h' := f ≫ g) (h'' := f' ≫ g')
    _ _).trans (Eq.trans ?_ (ofDiffeo_trans (X := X) (Y := Z) (h := (f ≫ 𝟙 Y) ≫ g)
      (h' := (f' ≫ 𝟙 Y) ≫ g') (h'' := f' ≫ g') _ _).symm)
  refine (congrArg₂ (fun a b => CategoryStruct.comp (obj := X ⟶ Z) a b) e₁ e₂).trans (Eq.trans ?_
    (congrArg₂ (fun a b => CategoryStruct.comp (obj := X ⟶ Z) a b) e₃ e₄).symm)
  show ((ρ_ f).hom ▷ g ≫ f ◁ 𝟙 g) ≫ P ▷ g ≫ f' ◁ Q =
    ((P ▷ 𝟙 Y) ▷ g ≫ (f' ≫ 𝟙 Y) ◁ Q) ≫ (ρ_ f').hom ▷ g' ≫ f' ◁ 𝟙 g'
  simp only [whiskerLeft_id, Category.comp_id, Category.assoc]
  rw [whisker_exchange, ← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc, rightUnitor_naturality]

end Seam

open MonoidalCategory TensorCat

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  {r : {r : TensorCat.SimpleClass C → k //
    (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
    (∀ i, r (TensorCat.SimpleClass.dual k i) = r i) ∧ r (TensorCat.SimpleClass.unit k C) = 1}}
  (D : {D : k // TensorCat.IsGlobalDimension k C D})
  {G₁ : FreeMonoidalCategory PUnit.{1} → FreeMonoidalCategory PUnit.{1} → Type}
  {m : ∀ {a b : FreeMonoidalCategory PUnit.{1}}, G₁ a b →
    ((BordismBicat 1).evalWord (fun _ : PUnit.{1} => circle) a ⟶
      (BordismBicat 1).evalWord (fun _ : PUnit.{1} => circle) b)}
  {G₂ : ∀ {a b : FreeMonoidalCategory PUnit.{1}}, BinarySentence G₁ a b →
    BinarySentence G₁ a b → Type}
  (t₂ : ∀ {a b : FreeMonoidalCategory PUnit.{1}} {f g : BinarySentence G₁ a b}, G₂ f g →
    ((BordismBicat 1).evalSentence (fun _ : PUnit.{1} => circle) m f ⟶
      (BordismBicat 1).evalSentence (fun _ : PUnit.{1} => circle) m g))
  (ht : ∀ {a b : FreeMonoidalCategory PUnit.{1}} {f g : BinarySentence G₁ a b} (e : G₂ f g),
    IsDiffeoClass (t₂ e))
  {A₀ : MarkedCurve circle} [Unique A₀.Letter] {κ : CircleColours k C}
  (P : PieceChoice A₀ m r κ) (hD₀ : D.1 ≠ 0)

include ht in
set_option maxHeartbeats 1600000 in
-- the spaces of the composites are compared with those of the glued pieces
/-- **Horizontal composites act on glued vectors factor by factor.** -/
theorem PieceChoice.act_hcomp
    {a b c : FreeMonoidalCategory PUnit.{1}} {f g : BinarySentence G₁ b c}
    {f' g' : BinarySentence G₁ a b} (p : Paragraph G₂ f g) (p' : Paragraph G₂ f' g')
    (X : WordColour κ.Colour a) (z : WordColour κ.Colour b) (Y : WordColour κ.Colour c)
    (v : (P.system D hD₀ t₂).space f' X z) (w : (P.system D hD₀ t₂).space f z Y) :
    (P.system D hD₀ t₂).act (p.hcomp p') X Y ((P.system D hD₀ t₂).glue f f' X z Y v w) =
      (P.system D hD₀ t₂).glue g g' X z Y ((P.system D hD₀ t₂).act p' X z v)
        ((P.system D hD₀ t₂).act p z Y w) := by
  obtain ⟨q, hq⟩ := isDiffeoClass_evalParagraph t₂ ht p
  obtain ⟨q', hq'⟩ := isDiffeoClass_evalParagraph t₂ ht p'
  have hc : (BordismBicat 1).evalParagraph (fun _ : PUnit.{1} => circle) m t₂ (p.hcomp p') =
      Class.ofDiffeo (glueDiffeo q' q) :=
    (congrArg₂ (fun u u' => CategoryStruct.comp (Bicategory.whiskerRight u' _) (Bicategory.whiskerLeft _ u)) hq hq').trans
      (ofDiffeo_glueDiffeo q' q).symm
  obtain ⟨gA, gR, hR, e⟩ := P.exists_glued_eq f f'
  obtain ⟨gA', gR', hR', e'⟩ := P.exists_glued_eq g g'
  have key := Piece.IsPrismPiece.value_glue.{0} k r D hR (isGluing_glueL_glueR _ _)
    (isGluing_glueL_glueR _ _) rfl hR' (isGluing_glueL_glueR _ _) (isGluing_glueL_glueR _ _) rfl rfl
    q' q
    (glueDiffeo (glueDiffeo q' (CollarDiffeo.refl _)) q)
    (fun x => (glueDiffeo_glueL _ _ _).trans (congrArg _ (glueDiffeo_glueL _ _ _)))
    (glueDiffeo_glueR _ _) (fun x => (glueDiffeo_glueL _ _ _).trans
      (congrArg _ (glueDiffeo_glueR _ _ _))) hD₀
    (κ.obj ∘ letterColour c Y) (κ.dual ∘ letterColour b z) (κ.obj ∘ letterColour b z)
    (κ.dual ∘ letterColour a X) (fun j => κ.pairing (letterColour b z j)) v w
  have hn := ofDiffeo_seam_natural (exists_rightUnitorDiffeo _).choose
    (exists_rightUnitorDiffeo _).choose_spec (exists_rightUnitorDiffeo _).choose
    (exists_rightUnitorDiffeo _).choose_spec q' q
  show (P.piece (f.comp f')).value k r D (P.piece (g.comp g')) _ _
      ((BordismBicat 1).evalParagraph (fun _ : PUnit.{1} => circle) m t₂ (p.hcomp p'))
      ((P.joined f f').value k r D (P.piece (f.comp f')) _ _ (Class.ofDiffeo (seamDiffeo _ _))
        (P.joinedGlue f f' X z Y v w)) =
    (P.joined g g').value k r D (P.piece (g.comp g')) _ _ (Class.ofDiffeo (seamDiffeo _ _))
      (P.joinedGlue g g' X z Y
        ((P.piece f').value k r D (P.piece g') _ _
          ((BordismBicat 1).evalParagraph (fun _ : PUnit.{1} => circle) m t₂ p') v)
        ((P.piece f).value k r D (P.piece g) _ _
          ((BordismBicat 1).evalParagraph (fun _ : PUnit.{1} => circle) m t₂ p) w))
  rw [hc, hq, hq']
  refine (Piece.value_comp k r D (P.joined f f') (P.piece (f.comp f')) (P.piece (g.comp g'))
    _ _ hD₀ (seamDiffeo _ _) (glueDiffeo q' q) _).trans ?_
  refine (LinearMap.congr_fun (congrArg ((P.joined f f').value k r D (P.piece (g.comp g')) _ _) hn)
    _).trans ?_
  refine (Piece.value_comp k r D (P.joined f f') (P.joined g g') (P.piece (g.comp g'))
    _ _ hD₀ _ (seamDiffeo _ _) _).symm.trans ?_
  refine congrArg ((P.joined g g').value k r D (P.piece (g.comp g')) _ _
    (Class.ofDiffeo (seamDiffeo _ _))) ?_
  exact ((congrArg (fun G : Glued.{0} k ⟨r.1, r.2.1⟩ (P.piece f') (P.piece f) (P.joined f f') =>
    (P.joined f f').value k r D (P.joined g g') _ _ _
      (G.glue (κ.obj ∘ letterColour c Y) (κ.dual ∘ letterColour b z) (κ.obj ∘ letterColour b z)
        (κ.dual ∘ letterColour a X) (fun j => κ.pairing (letterColour b z j)) v w)) e).trans key).trans
    (congrArg (fun G : Glued.{0} k ⟨r.1, r.2.1⟩ (P.piece g') (P.piece g) (P.joined g g') =>
      G.glue (κ.obj ∘ letterColour c Y) (κ.dual ∘ letterColour b z) (κ.obj ∘ letterColour b z)
        (κ.dual ∘ letterColour a X) (fun j => κ.pairing (letterColour b z j)) _ _) e').symm

end ShortProofs.TuraevViroExtended.Pieces

end
