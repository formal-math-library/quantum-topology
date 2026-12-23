/-
The unit of two circles at the pair of pants with exchanged legs.
-/
import Canon.Lemmas.Bordism.CircleBalance
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.StateSumHcomp
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.UnitAbsorbed
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.UnitNatural

/-!
# The absorption at the exchange

A unit that is absorbed on a piece of a bordism is absorbed on the pieces of every isomorphic
bordism.  So, in a system with the right unit law, the unit of two circles is absorbed on the pair
of pants with exchanged legs, which is isomorphic to the value of the exchange followed by the
pair of pants.

## Main results

* `Piece.value_unitIn_of_diffeo`: absorption is carried along isomorphisms.
* `PieceChoice.value_unitIn_braid`: **the unit is absorbed at the exchanged legs.**
-/

universe w v u

open CategoryTheory hiding SimpleClass
open MonoidalCategory TensorCat
open Function Bicategory BordismB DefectTQFT TuraevViro TuraevViro.Excision
open BordismPresentation BordismPresentation.Model
open BordismPresentation.Surfaces (circles)
open BordismPresentation.Generation (valueBordism)
open scoped Manifold ContDiff

noncomputable section

namespace ShortProofs.TuraevViroExtended.Pieces

open TwoBordism (Class)
open Oriented Oriented.CobBicat

attribute [local instance] TensorCat.centerPreadditive TensorCat.centerLinear

/-- The absorption of a cylinder at the incoming end is natural. -/
theorem ofDiffeo_unitIn_natural {a b : FreeMonoidalCategory PUnit.{1}}
    {f f' : BordismB (circles a) (circles b)} (p : CollarDiffeo f f') :
    Class.ofDiffeo ((glueDiffeo (glueDiffeo (CollarDiffeo.refl (BordismB.cylinder (circles a)))
        (CollarDiffeo.refl (BordismB.cylinder (circles a)))) p).trans
        ((seamedDiffeo (BordismB.cylinder (circles a)) f').trans (leftUnitDiffeo f' 1 one_pos))) =
      Class.ofDiffeo (((seamedDiffeo (BordismB.cylinder (circles a)) f).trans
        (leftUnitDiffeo f 1 one_pos)).trans p) := by
  let cyl := BordismB.cylinder (circles a)
  let Φ := glueDiffeo (glueDiffeo (CollarDiffeo.refl cyl) (CollarDiffeo.refl cyl)) p
  have hn : Class.ofDiffeo ((seamedDiffeo cyl f).trans (glueDiffeo (CollarDiffeo.refl cyl) p)) =
      Class.ofDiffeo (Φ.trans (seamedDiffeo cyl f')) :=
    ofDiffeo_seam_natural (X := (BordismBicat 1).evalWord (fun _ : PUnit.{1} => circle) a)
      (Y := (BordismBicat 1).evalWord (fun _ : PUnit.{1} => circle) a)
      (Z := (BordismBicat 1).evalWord (fun _ : PUnit.{1} => circle) b) (g := f) (g' := f')
      (rightUnitDiffeo cyl 1 one_pos) (rightUnitor_hom_eq _).symm
      (rightUnitDiffeo cyl 1 one_pos) (rightUnitor_hom_eq _).symm (CollarDiffeo.refl cyl) p
  have hl : Class.ofDiffeo ((glueDiffeo (CollarDiffeo.refl cyl) p).trans
      (leftUnitDiffeo f' 1 one_pos)) = Class.ofDiffeo ((leftUnitDiffeo f 1 one_pos).trans p) := by
    let X : (BordismBicat 1).carrier := (BordismBicat 1).evalWord (fun _ : PUnit.{1} => circle) a
    let Y : (BordismBicat 1).carrier := (BordismBicat 1).evalWord (fun _ : PUnit.{1} => circle) b
    let F : X ⟶ Y := f
    let F' : X ⟶ Y := f'
    let η : F ⟶ F' := Class.ofDiffeo p
    have hid : @Eq (𝟙 X ⟶ 𝟙 X) (Class.ofDiffeo (CollarDiffeo.refl cyl)) (𝟙 (𝟙 X)) :=
      Class.ofDiffeo_refl _
    have e₁ := (ofDiffeo_glueDiffeo (f := 𝟙 X) (f' := 𝟙 X) (g := F) (g' := F')
      (CollarDiffeo.refl cyl) p).trans
        (congrArg (fun c : 𝟙 X ⟶ 𝟙 X => CategoryStruct.comp (obj := X ⟶ Y)
          (Bicategory.whiskerRight c F) (Bicategory.whiskerLeft (𝟙 X) η)) hid)
    refine ((ofDiffeo_trans (X := X) (Y := Y) (h := 𝟙 X ≫ F) (h' := 𝟙 X ≫ F') (h'' := F') _ _).trans
      (Eq.trans ?_ (ofDiffeo_trans (X := X) (Y := Y) (h := 𝟙 X ≫ F) (h' := F) (h'' := F') _ _).symm))
    refine (congrArg (fun c : 𝟙 X ≫ F ⟶ 𝟙 X ≫ F' => CategoryStruct.comp (obj := X ⟶ Y) c
      (Class.ofDiffeo (leftUnitDiffeo f' 1 one_pos) : 𝟙 X ≫ F' ⟶ F')) e₁).trans ?_
    show (Bicategory.whiskerRight (𝟙 (𝟙 X)) F ≫ Bicategory.whiskerLeft (𝟙 X) η) ≫
        (Bicategory.leftUnitor F').hom =
      (Bicategory.leftUnitor F).hom ≫ η
    rw [Bicategory.id_whiskerRight, Category.id_comp, Bicategory.leftUnitor_naturality]
  calc Class.ofDiffeo (Φ.trans ((seamedDiffeo cyl f').trans (leftUnitDiffeo f' 1 one_pos)))
      = Class.ofDiffeo ((Φ.trans (seamedDiffeo cyl f')).trans (leftUnitDiffeo f' 1 one_pos)) :=
        congrArg Class.ofDiffeo (CollarDiffeo.ext fun _ => rfl)
    _ = Class.vcomp (Class.ofDiffeo ((seamedDiffeo cyl f).trans
          (glueDiffeo (CollarDiffeo.refl cyl) p))) (Class.ofDiffeo (leftUnitDiffeo f' 1 one_pos)) :=
        (Class.vcomp_ofDiffeo _ _).symm.trans (congrArg (fun c => Class.vcomp c _) hn.symm)
    _ = Class.ofDiffeo (((seamedDiffeo cyl f).trans (glueDiffeo (CollarDiffeo.refl cyl) p)).trans
          (leftUnitDiffeo f' 1 one_pos)) := Class.vcomp_ofDiffeo _ _
    _ = Class.ofDiffeo ((seamedDiffeo cyl f).trans ((glueDiffeo (CollarDiffeo.refl cyl) p).trans
          (leftUnitDiffeo f' 1 one_pos))) := congrArg Class.ofDiffeo (CollarDiffeo.ext fun _ => rfl)
    _ = Class.vcomp (Class.ofDiffeo (seamedDiffeo cyl f))
          (Class.ofDiffeo ((leftUnitDiffeo f 1 one_pos).trans p)) :=
        (Class.vcomp_ofDiffeo _ _).symm.trans (congrArg (Class.vcomp _) hl)
    _ = Class.ofDiffeo ((seamedDiffeo cyl f).trans ((leftUnitDiffeo f 1 one_pos).trans p)) :=
        Class.vcomp_ofDiffeo _ _
    _ = _ := congrArg Class.ofDiffeo (CollarDiffeo.ext fun _ => rfl)

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  {r : {r : TensorCat.SimpleClass C → k //
    (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
    (∀ i, r (TensorCat.SimpleClass.dual k i) = r i) ∧ r (TensorCat.SimpleClass.unit k C) = 1}}
  (D : {D : k // TensorCat.IsGlobalDimension k C D}) {A₀ : MarkedCurve circle}
  {κ : CircleColours k C}

/-- **Absorption is carried along isomorphisms.** -/
theorem Piece.value_unitIn_of_diffeo (hD₀ : D.1 ≠ 0) {a b : FreeMonoidalCategory PUnit.{1}}
    {f f' : BordismB (circles a) (circles b)} (p : CollarDiffeo f f')
    (UA : Piece (wordCurve A₀ a) (wordCurve A₀ a) (BordismB.cylinder (circles a)))
    (PF : Piece (wordCurve A₀ a) (wordCurve A₀ b) f)
    (PF' : Piece (wordCurve A₀ a) (wordCurve A₀ b) f')
    {J : Piece (wordCurve A₀ a) (wordCurve A₀ b) (BordismB.glue (BordismB.glue
      (BordismB.cylinder (circles a)) (BordismB.cylinder (circles a))) f)}
    {gA : Fin UA.T.numVertices → Fin J.T.numVertices}
    {gR : Fin PF.T.numVertices → Fin J.T.numVertices}
    (hJ : Piece.IsPrismPiece J UA PF (glueL _ _ ∘ glueL _ _) (glueR _ _)
      (glueL _ _ ∘ glueR _ (BordismB.cylinder (circles a))) gA gR)
    {J' : Piece (wordCurve A₀ a) (wordCurve A₀ b) (BordismB.glue (BordismB.glue
      (BordismB.cylinder (circles a)) (BordismB.cylinder (circles a))) f')}
    {gA' : Fin UA.T.numVertices → Fin J'.T.numVertices}
    {gR' : Fin PF'.T.numVertices → Fin J'.T.numVertices}
    (hJ' : Piece.IsPrismPiece J' UA PF' (glueL _ _ ∘ glueL _ _) (glueR _ _)
      (glueL _ _ ∘ glueR _ (BordismB.cylinder (circles a))) gA' gR')
    (X : WordColour κ.Colour a) (Y : WordColour κ.Colour b) (u : colourSpace r κ UA X X)
    (hunit : ∀ x : colourSpace r κ PF X Y,
      J.value k r D PF (κ.obj ∘ letterColour b Y) (κ.dual ∘ letterColour a X)
        (Class.ofDiffeo ((seamedDiffeo (BordismB.cylinder (circles a)) f).trans
          (leftUnitDiffeo f 1 one_pos)))
        ((hJ.glued.{0} (isGluing_glueL_glueR _ _) (isGluing_glueL_glueR _ _) rfl k ⟨r.1, r.2.1⟩
          r.2.2.1).glue (κ.obj ∘ letterColour b Y) (κ.dual ∘ letterColour a X)
            (κ.obj ∘ letterColour a X) (κ.dual ∘ letterColour a X)
            (fun j => κ.pairing (letterColour a X j)) u x) = x)
    (x : colourSpace r κ PF' X Y) :
    J'.value k r D PF' (κ.obj ∘ letterColour b Y) (κ.dual ∘ letterColour a X)
        (Class.ofDiffeo ((seamedDiffeo (BordismB.cylinder (circles a)) f').trans
          (leftUnitDiffeo f' 1 one_pos)))
        ((hJ'.glued.{0} (isGluing_glueL_glueR _ _) (isGluing_glueL_glueR _ _) rfl k ⟨r.1, r.2.1⟩
          r.2.2.1).glue (κ.obj ∘ letterColour b Y) (κ.dual ∘ letterColour a X)
            (κ.obj ∘ letterColour a X) (κ.dual ∘ letterColour a X)
            (fun j => κ.pairing (letterColour a X j)) u x) = x := by
  obtain ⟨x₀, rfl⟩ : ∃ x₀, PF.value k r D PF' (κ.obj ∘ letterColour b Y)
      (κ.dual ∘ letterColour a X) (Class.ofDiffeo p) x₀ = x :=
    (PF.valueEquiv k r D PF' (κ.obj ∘ letterColour b Y)
      (κ.dual ∘ letterColour a X) hD₀ p).surjective x
  have key := Piece.IsPrismPiece.value_glue.{0} k r D hJ (isGluing_glueL_glueR _ _)
    (isGluing_glueL_glueR _ _) rfl hJ' (isGluing_glueL_glueR _ _) (isGluing_glueL_glueR _ _) rfl rfl
    (CollarDiffeo.refl (BordismB.cylinder (circles a))) p
    (glueDiffeo (glueDiffeo (CollarDiffeo.refl (BordismB.cylinder (circles a)))
      (CollarDiffeo.refl (BordismB.cylinder (circles a)))) p)
    (fun _ => (glueDiffeo_glueL _ _ _).trans (congrArg _ (glueDiffeo_glueL _ _ _)))
    (glueDiffeo_glueR _ _)
    (fun _ => (glueDiffeo_glueL _ _ _).trans (congrArg _ (glueDiffeo_glueR _ _ _))) hD₀
    (κ.obj ∘ letterColour b Y) (κ.dual ∘ letterColour a X) (κ.obj ∘ letterColour a X)
    (κ.dual ∘ letterColour a X) (fun j => κ.pairing (letterColour a X j)) u x₀
  rw [Piece.value_ofDiffeo_refl D hD₀ UA X X u] at key
  refine (congrArg (J'.value k r D PF' (κ.obj ∘ letterColour b Y) (κ.dual ∘ letterColour a X)
    (Class.ofDiffeo ((seamedDiffeo (BordismB.cylinder (circles a)) f').trans
      (leftUnitDiffeo f' 1 one_pos)))) key.symm).trans ((Piece.value_comp k r D J J' PF' _ _ hD₀ _ _ _).trans ?_)
  refine (LinearMap.congr_fun (congrArg (J.value k r D PF' (κ.obj ∘ letterColour b Y)
    (κ.dual ∘ letterColour a X)) (ofDiffeo_unitIn_natural p)) _).trans ?_
  refine (Piece.value_comp k r D J PF PF' _ _ hD₀ _ p _).symm.trans ?_
  exact congrArg (PF.value k r D PF' (κ.obj ∘ letterColour b Y) (κ.dual ∘ letterColour a X)
    (Class.ofDiffeo p)) (hunit x₀)

variable {I : BuildInput} (U : UnitVectors A₀ r κ) [Unique A₀.Letter]
  {G₂ : ∀ {a b : FreeMonoidalCategory PUnit.{1}}, BinarySentence RibbonGen₁ a b →
    BinarySentence RibbonGen₁ a b → Type}
  (t₂ : ∀ {a b : FreeMonoidalCategory PUnit.{1}} {f g : BinarySentence RibbonGen₁ a b}, G₂ f g →
    ((BordismBicat 1).evalSentence (fun _ : PUnit.{1} => circle)
        (fun x => dataHom.{1, 1, 1, 0} I.data x) f ⟶
      (BordismBicat 1).evalSentence (fun _ : PUnit.{1} => circle)
        (fun x => dataHom.{1, 1, 1, 0} I.data x) g))

open RibbonGen₁ (A) in
/-- **The unit of two circles is absorbed on the pair of pants with exchanged legs**, when the
system has the right unit law at the exchange followed by the pair of pants. -/
theorem PieceChoice.value_unitIn_braid (hD₀ : D.1 ≠ 0)
    (P : PieceChoice A₀ (fun x => dataHom.{1, 1, 1, 0} I.data x) r κ)
    (hsym : ∀ {a b : FreeMonoidalCategory PUnit.{1}} (x : BinaryWord₁.Symbol PUnit.{1} a b)
      (X : WordColour κ.Colour a),
      P.symVec x X = P.structuralVec U D (.word (.sym x)) trivial X)
    (hright : ∀ (X : WordColour κ.Colour (A.tensor A)) (Y : WordColour κ.Colour A)
      (v : (P.system D hD₀ t₂).space (RibbonGen₁.m.comp RibbonGen₁.σ) X Y),
      (P.system D hD₀ t₂).act (.ofSym (.rightUnitComp (RibbonGen₁.m.comp RibbonGen₁.σ))) X Y
        ((P.system D hD₀ t₂).glue (RibbonGen₁.m.comp RibbonGen₁.σ)
          (BinarySentence.id (A.tensor A)) X X Y
          ((P.system D hD₀ t₂).symVec (.id (A.tensor A)) X) v) = v)
    (Q : Piece (wordCurve A₀ (A.tensor A)) (wordCurve A₀ A)
      (BordismB.readIn (M' := circles (A.tensor A)) (M := circles (A.tensor A)) (N := circles A)
        I.mul legSwap))
    (i j y : κ.Colour) (x : colourSpace r κ (a := A.tensor A) (b := A) Q (i, j) y) :
    (Piece.seamPiece (a := A.tensor A) (b := A.tensor A) (c := A)
        (U.piece (A.tensor A)) Q).value k r D Q (κ.obj ∘ letterColour A y)
      (κ.dual ∘ letterColour (A.tensor A) (i, j))
      (Class.ofDiffeo ((seamedDiffeo (BordismB.cylinder (circles (A.tensor A)))
          (BordismB.readIn (M' := circles (A.tensor A)) (M := circles (A.tensor A))
            (N := circles A) I.mul legSwap)).trans
        (leftUnitDiffeo (BordismB.readIn (M' := circles (A.tensor A))
          (M := circles (A.tensor A)) (N := circles A) I.mul legSwap) 1 one_pos)))
      (Piece.seamGlue (a := A.tensor A) (b := A.tensor A) (c := A) (U.piece (A.tensor A)) Q
        (i, j) (i, j) y (U.vec (A.tensor A) (i, j)) x) = x := by
  obtain ⟨gA, gR, hJ⟩ := Piece.exists_isPrismPiece_seamPiece (U.piece (A.tensor A))
    (P.piece (RibbonGen₁.m.comp RibbonGen₁.σ))
  have h₀ := fun v => P.value_unitIn D t₂ U hD₀ hsym (a := A.tensor A) (b := A)
    (RibbonGen₁.m.comp RibbonGen₁.σ) (i, j) y (hright (i, j) y)
    (P.piece (RibbonGen₁.m.comp RibbonGen₁.σ)) hJ v
  have p : CollarDiffeo (valueBordism (fun _ : PUnit.{1} => circle)
      (fun x => dataHom.{1, 1, 1, 0} I.data x) (RibbonGen₁.m.comp RibbonGen₁.σ))
      (BordismB.readIn (M' := circles (A.tensor A)) (M := circles (A.tensor A)) (N := circles A)
        I.mul legSwap) :=
    absorbDiffeo (X' := ((BordismBicat 1).evalWord (fun _ : PUnit.{1} => circle) (A.tensor A)))
      (X := ((BordismBicat 1).evalWord (fun _ : PUnit.{1} => circle) (A.tensor A)))
      (Y := ((BordismBicat 1).evalWord (fun _ : PUnit.{1} => circle) A)) legSwap I.mul
  delta Piece.seamGlue Piece.seamGlued
  have key := Piece.value_unitIn_of_diffeo D hD₀ (a := A.tensor A) (b := A) p
    (U.piece (A.tensor A)) (P.piece (RibbonGen₁.m.comp RibbonGen₁.σ)) Q hJ
    (Piece.exists_isPrismPiece_seamPiece (U.piece (A.tensor A)) Q).choose_spec.choose_spec
    (i, j) y (U.vec (A.tensor A) (i, j))
    (fun v => by with_reducible exact h₀ v) x
  with_reducible exact key

end ShortProofs.TuraevViroExtended.Pieces

end
