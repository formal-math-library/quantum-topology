/-
The moved units are closed under gluing.
-/
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.UnitClosureSeam
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.UnitNatural

/-!
# Glued moved units

The vectors of moved units on two sentences of structure symbols glue to the vector of their
composite.

## Main results

* `PieceChoice.glue_structuralVec`: **moved units are closed under gluing.**
-/

universe w v u

open Function CategoryTheory Bicategory MonoidalCategory TensorCat BordismB DefectTQFT TuraevViro
open TuraevViro.Excision
open Oriented.CobBicat
open BordismPresentation.Surfaces (circles)
open BordismPresentation.Generation (valueBordism)

noncomputable section

namespace ShortProofs.TuraevViroExtended.Pieces

open TwoBordism (Class)

attribute [local instance] TensorCat.centerPreadditive TensorCat.centerLinear

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  {r : {r : TensorCat.SimpleClass C → k //
    (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
    (∀ i, r (TensorCat.SimpleClass.dual k i) = r i) ∧ r (TensorCat.SimpleClass.unit k C) = 1}}
  (D : {D : k // TensorCat.IsGlobalDimension k C D}) (hD₀ : D.1 ≠ 0)
  {A₀ : MarkedCurve circle} {κ : CircleColours k C}

include hD₀ in
/-- The glued state of two values, read through an isomorphism of the composite, is the glued
state of a seam piece read there. -/
theorem Piece.value_glued_values {a b c : FreeMonoidalCategory PUnit.{1}}
    {f f' : BordismB (circles a) (circles b)} {g g' : BordismB (circles b) (circles c)}
    {h h' : BordismB (circles a) (circles c)} (P : Piece (wordCurve A₀ a) (wordCurve A₀ b) f)
    (Q : Piece (wordCurve A₀ b) (wordCurve A₀ c) g)
    (P' : Piece (wordCurve A₀ a) (wordCurve A₀ b) f')
    (Q' : Piece (wordCurve A₀ b) (wordCurve A₀ c) g')
    {R : Piece (wordCurve A₀ a) (wordCurve A₀ c)
      (BordismB.glue (BordismB.glue f' (BordismB.cylinder (circles b))) g')}
    {gA : Fin P'.T.numVertices → Fin R.T.numVertices}
    {gR : Fin Q'.T.numVertices → Fin R.T.numVertices}
    (hR : Piece.IsPrismPiece R P' Q' (glueL _ _ ∘ glueL _ _) (glueR _ _)
      (glueL _ _ ∘ glueR f' (BordismB.cylinder (circles b))) gA gR)
    (H : Piece (wordCurve A₀ a) (wordCurve A₀ c) h)
    (S : Piece (wordCurve A₀ a) (wordCurve A₀ c) h') (q₁ : CollarDiffeo f f')
    (q₂ : CollarDiffeo g g')
    (s : CollarDiffeo (BordismB.glue (BordismB.glue f' (BordismB.cylinder (circles b))) g') h')
    (t : CollarDiffeo (BordismB.glue (BordismB.glue f (BordismB.cylinder (circles b))) g) h)
    (e : CollarDiffeo h h')
    (hte : Class.ofDiffeo ((glueDiffeo (glueDiffeo q₁
        (CollarDiffeo.refl (BordismB.cylinder (circles b)))) q₂).trans s) =
      Class.ofDiffeo (t.trans e))
    (X : WordColour κ.Colour a) (z : WordColour κ.Colour b) (Y : WordColour κ.Colour c)
    (x : colourSpace r κ P X z) (y : colourSpace r κ Q z Y) :
    R.value k r D S (κ.obj ∘ letterColour c Y) (κ.dual ∘ letterColour a X) (Class.ofDiffeo s)
        ((hR.glued.{0} (isGluing_glueL_glueR _ _) (isGluing_glueL_glueR _ _) rfl k
          ⟨r.1, r.2.1⟩ r.2.2.1).glue (κ.obj ∘ letterColour c Y) (κ.dual ∘ letterColour b z)
          (κ.obj ∘ letterColour b z) (κ.dual ∘ letterColour a X)
          (fun l => κ.pairing (letterColour b z l))
          (P.value k r D P' (κ.obj ∘ letterColour b z) (κ.dual ∘ letterColour a X)
            (Class.ofDiffeo q₁) x)
          (Q.value k r D Q' (κ.obj ∘ letterColour c Y) (κ.dual ∘ letterColour b z)
            (Class.ofDiffeo q₂) y)) =
      H.value k r D S (κ.obj ∘ letterColour c Y) (κ.dual ∘ letterColour a X) (Class.ofDiffeo e)
        ((Piece.seamPiece P Q).value k r D H (κ.obj ∘ letterColour c Y)
          (κ.dual ∘ letterColour a X) (Class.ofDiffeo t) (Piece.seamGlue P Q X z Y x y)) := by
  have key := Piece.IsPrismPiece.value_glue.{0} k r D
    (Piece.exists_isPrismPiece_seamPiece P Q).choose_spec.choose_spec
    (isGluing_glueL_glueR _ _) (isGluing_glueL_glueR _ _) rfl hR (isGluing_glueL_glueR _ _)
    (isGluing_glueL_glueR _ _) rfl rfl q₁ q₂
    (glueDiffeo (glueDiffeo q₁ (CollarDiffeo.refl (BordismB.cylinder (circles b)))) q₂)
    (fun x => (glueDiffeo_glueL _ _ _).trans (congrArg _ (glueDiffeo_glueL _ _ _)))
    (glueDiffeo_glueR _ _) (fun x => (glueDiffeo_glueL _ _ _).trans
      (congrArg _ (glueDiffeo_glueR _ _ _))) hD₀
    (κ.obj ∘ letterColour c Y) (κ.dual ∘ letterColour b z) (κ.obj ∘ letterColour b z)
    (κ.dual ∘ letterColour a X) (fun l => κ.pairing (letterColour b z l)) x y
  refine (congrArg (R.value k r D S _ _ (Class.ofDiffeo s)) (key.symm.trans (congrArg _
    (Piece.seamGlue_apply P Q X z Y x y).symm))).trans ?_
  refine (Piece.value_comp k r D _ _ _ _ _ hD₀ _ s _).trans ?_
  refine (LinearMap.congr_fun (congrArg ((Piece.seamPiece P Q).value k r D S _ _) hte) _).trans ?_
  exact (Piece.value_comp k r D _ _ _ _ _ hD₀ t e _).symm

namespace UnitVectors

variable [Unique A₀.Letter]
  (hdim : PivotalCategoryB.categoryDim k (fun i : TensorCat.SimpleClass C => i.out) ≠ 0)
  (σ₀ : κ.Colour ≃ TensorCat.SimpleClass (DrinfeldCenter C))
  (hobj : ∀ i, κ.obj i = ((σ₀ i).out : DrinfeldCenter C))
  (hdual : ∀ i, κ.dual i = (HasRightDual.rightDual (σ₀ i).out : DrinfeldCenter C))
  {U : UnitVectors A₀ r κ}

include hdim hobj hdual in
/-- The values of two moved units glue to the value of the moved unit of the composite. -/
theorem IsUnit.value_glued_moved (hU : U.IsUnit D hD₀)
    {a b c : FreeMonoidalCategory PUnit.{1}}
    {φ : Tight (m := 1) ((BordismBicat 1).evalWord (fun _ : PUnit.{1} => circle) a)
      ((BordismBicat 1).evalWord (fun _ : PUnit.{1} => circle) b)}
    {ψ : Tight (m := 1) ((BordismBicat 1).evalWord (fun _ : PUnit.{1} => circle) b)
      ((BordismBicat 1).evalWord (fun _ : PUnit.{1} => circle) c)}
    {hφ : Nonempty (MarkedCurve.Correspondence (wordCurve A₀ a) (wordCurve A₀ b) φ.1)}
    {hψ : Nonempty (MarkedCurve.Correspondence (wordCurve A₀ b) (wordCurve A₀ c) ψ.1)}
    (hχ : Nonempty (MarkedCurve.Correspondence (wordCurve A₀ a) (wordCurve A₀ c) (φ.trans ψ).1))
    (kφ : MarkedCurve.Correspondence.KeepsOrder hφ.some)
    (kψ : MarkedCurve.Correspondence.KeepsOrder hψ.some)
    (kχ : MarkedCurve.Correspondence.KeepsOrder hχ.some)
    {X : WordColour κ.Colour a} {Y : WordColour κ.Colour b} {Z : WordColour κ.Colour c}
    {hY : letterColour b Y ∘ hφ.some.letters = letterColour (A₀ := A₀) a X}
    {hZ : letterColour c Z ∘ hψ.some.letters = letterColour (A₀ := A₀) b Y}
    (hZX : letterColour c Z ∘ hχ.some.letters = letterColour (A₀ := A₀) a X)
    {f' : BordismB (circles a) (circles b)} {g' : BordismB (circles b) (circles c)}
    {h' : BordismB (circles a) (circles c)}
    (P' : Piece (wordCurve A₀ a) (wordCurve A₀ b) f')
    (Q' : Piece (wordCurve A₀ b) (wordCurve A₀ c) g')
    {R : Piece (wordCurve A₀ a) (wordCurve A₀ c)
      (BordismB.glue (BordismB.glue f' (BordismB.cylinder (circles b))) g')}
    {gA : Fin P'.T.numVertices → Fin R.T.numVertices}
    {gR : Fin Q'.T.numVertices → Fin R.T.numVertices}
    (hR : Piece.IsPrismPiece R P' Q' (glueL _ _ ∘ glueL _ _) (glueR _ _)
      (glueL _ _ ∘ glueR f' (BordismB.cylinder (circles b))) gA gR)
    (S : Piece (wordCurve A₀ a) (wordCurve A₀ c) h')
    (q₁ : CollarDiffeo (BordismB.ofDiffeo φ.1 φ.2) f')
    (q₂ : CollarDiffeo (BordismB.ofDiffeo ψ.1 ψ.2) g')
    (s : CollarDiffeo (BordismB.glue (BordismB.glue f' (BordismB.cylinder (circles b))) g') h')
    (e : CollarDiffeo (BordismB.ofDiffeo (φ.trans ψ).1 (φ.trans ψ).2) h')
    (hte : Class.ofDiffeo ((glueDiffeo (glueDiffeo q₁
        (CollarDiffeo.refl (BordismB.cylinder (circles b)))) q₂).trans s) =
      Class.ofDiffeo ((companionSeam φ ψ).trans e)) :
    R.value k r D S (κ.obj ∘ letterColour c Z) (κ.dual ∘ letterColour a X) (Class.ofDiffeo s)
        ((hR.glued.{0} (isGluing_glueL_glueR _ _) (isGluing_glueL_glueR _ _) rfl k
          ⟨r.1, r.2.1⟩ r.2.2.1).glue (κ.obj ∘ letterColour c Z) (κ.dual ∘ letterColour b Y)
          (κ.obj ∘ letterColour b Y) (κ.dual ∘ letterColour a X)
          (fun l => κ.pairing (letterColour b Y l))
          ((U.movedPiece φ hφ).value k r D P' (κ.obj ∘ letterColour b Y)
            (κ.dual ∘ letterColour a X) (Class.ofDiffeo q₁) (U.moved φ hφ hY))
          ((U.movedPiece ψ hψ).value k r D Q' (κ.obj ∘ letterColour c Z)
            (κ.dual ∘ letterColour b Y) (Class.ofDiffeo q₂) (U.moved ψ hψ hZ))) =
      (U.movedPiece (φ.trans ψ) hχ).value k r D S (κ.obj ∘ letterColour c Z)
        (κ.dual ∘ letterColour a X) (Class.ofDiffeo e) (U.moved (φ.trans ψ) hχ hZX) := by
  refine Eq.trans (b := ?rhs) ?mid ?tail
  case mid =>
    exact Piece.value_glued_values
      (f := (BordismB.ofDiffeo φ.1 φ.2 : BordismB (circles a) (circles b)))
      (g := (BordismB.ofDiffeo ψ.1 ψ.2 : BordismB (circles b) (circles c)))
      (h := (BordismB.ofDiffeo (φ.trans ψ).1 (φ.trans ψ).2 : BordismB (circles a) (circles c)))
      D hD₀ _ _ P' Q' hR (U.movedPiece (φ.trans ψ) hχ) S q₁ q₂ s
      (companionSeam φ ψ) e hte X Y Z _ _
  exact congrArg ((U.movedPiece (φ.trans ψ) hχ).value k r D S _ _ _)
    (hU.value_seamGlue_movedPiece D hD₀ hdim σ₀ hobj hdual φ ψ hφ hψ hχ kφ kψ kχ hY hZ hZX)

end UnitVectors

namespace PieceChoice

variable [Unique A₀.Letter]
  {G₁ : FreeMonoidalCategory PUnit.{1} → FreeMonoidalCategory PUnit.{1} → Type}
  {m : ∀ {a b : FreeMonoidalCategory PUnit.{1}}, G₁ a b →
    ((BordismBicat 1).evalWord (fun _ : PUnit.{1} => circle) a ⟶
      (BordismBicat 1).evalWord (fun _ : PUnit.{1} => circle) b)}
  (P : PieceChoice A₀ m r κ) {U : UnitVectors A₀ r κ}
  (hdim : PivotalCategoryB.categoryDim k (fun i : TensorCat.SimpleClass C => i.out) ≠ 0)
  (σ₀ : κ.Colour ≃ TensorCat.SimpleClass (DrinfeldCenter C))
  (hobj : ∀ i, κ.obj i = ((σ₀ i).out : DrinfeldCenter C))
  (hdual : ∀ i, κ.dual i = (HasRightDual.rightDual (σ₀ i).out : DrinfeldCenter C))

include hdim hobj hdual in
/-- **Moved units are closed under gluing.** -/
theorem glue_structuralVec (hU : U.IsUnit D hD₀) {a b c : FreeMonoidalCategory PUnit.{1}}
    (f : BinarySentence G₁ b c) (g : BinarySentence G₁ a b) (hf : IsStructural f)
    (hg : IsStructural g) (X : WordColour κ.Colour a) :
    P.glue D hD₀ f g X _ _ (P.structuralVec U D g hg X)
        (P.structuralVec U D f hf (structuralPerm g hg X)) =
      P.structuralVec U D (f.comp g) ⟨hf, hg⟩ X := by
  refine (P.exists_glued_eq f g).elim fun gA h => h.elim fun gR h => h.elim fun hR hG => ?_
  have hclass := ofDiffeo_seam_markComp (i := structuralMark _ m g hg)
    (j := structuralMark _ m f hf) (structuralMark_hom _ m g hg) (structuralMark_hom _ m f hf)
    (exists_rightUnitorDiffeo _).choose (exists_rightUnitorDiffeo _).choose_spec
    (structuralDiffeo _ m (f.comp g) ⟨hf, hg⟩) (structuralMark_hom _ m (f.comp g) ⟨hf, hg⟩)
  delta PieceChoice.glue PieceChoice.joinedGlue
  rw [hG, LinearMap.compr₂_apply, LinearEquiv.coe_coe]
  refine (Piece.coe_valueEquiv k r D _ _ _ _ hD₀ _ _).trans ?_
  delta PieceChoice.structuralVec
  refine Eq.trans (b := ?rhs) ?mid ?tail
  case mid =>
    exact hU.value_glued_moved D hD₀ hdim σ₀ hobj hdual
      (f' := valueBordism (fun _ : PUnit.{1} => circle) m g)
      (g' := valueBordism (fun _ : PUnit.{1} => circle) m f)
      (h' := valueBordism (fun _ : PUnit.{1} => circle) m (f.comp g))
      (φ := structuralTight _ g hg) (ψ := structuralTight _ f hf)
      ⟨structuralCorrespondence (f.comp g) ⟨hf, hg⟩⟩
      (keepsOrder_of_structuralTight g hg _) (keepsOrder_of_structuralTight f hf _)
      (keepsOrder_of_structuralTight (f.comp g) ⟨hf, hg⟩ _)
      (letterColour_some (f.comp g) ⟨hf, hg⟩ X) (P.piece g) (P.piece f) hR (P.piece (f.comp g))
      _ _ (seamDiffeo _ _) (structuralDiffeo _ m (f.comp g) ⟨hf, hg⟩).symm hclass
  case tail => rfl

end PieceChoice

end ShortProofs.TuraevViroExtended.Pieces

end
