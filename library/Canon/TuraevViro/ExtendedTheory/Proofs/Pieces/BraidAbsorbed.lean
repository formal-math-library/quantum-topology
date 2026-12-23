/-
The vector of the exchange glued to the pair of pants, read on the seam piece of the moved unit.
-/
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.BraidAct
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.CylinderGlue
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.GluedIdentity
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.StructuralVectors

/-!
# The exchange glued to a piece

A vector glued to a chosen piece and read through an isomorphism of the composite is the glued
vector of a seam piece, read through the squeeze of the seam and that isomorphism.  The vector of
the exchange of two circles is the moved unit.

## Main results

* `PieceChoice.value_glue`: **gluing read on a seam piece.**
* `PieceChoice.symVec_braid`: the vector of the exchange.
-/

universe v u

open CategoryTheory hiding SimpleClass
open MonoidalCategory TensorCat
open Function Bicategory BordismB DefectTQFT TuraevViro TuraevViro.Excision
open BordismPresentation BordismPresentation.Model
open BordismPresentation.Surfaces (circles)
open BordismPresentation.Generation (valueBordism)

noncomputable section

namespace ShortProofs.TuraevViroExtended.Pieces

open TwoBordism (Class)

attribute [local instance] TensorCat.centerPreadditive TensorCat.centerLinear

variable {k : Type} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  {r : {r : TensorCat.SimpleClass C → k //
    (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
    (∀ i, r (TensorCat.SimpleClass.dual k i) = r i) ∧ r (TensorCat.SimpleClass.unit k C) = 1}}
  (D : {D : k // TensorCat.IsGlobalDimension k C D}) {A₀ : MarkedCurve circle} [Unique A₀.Letter]
  {κ : CircleColours k C} {I : BuildInput} (U : UnitVectors A₀ r κ)

omit [Unique A₀.Letter] in
/-- A seam piece at another triangulation of its first piece. -/
theorem Piece.value_seamGlue_left (hD₀ : D.1 ≠ 0) {a b c : FreeMonoidalCategory PUnit.{1}}
    {f : BordismB (circles a) (circles b)} {g : BordismB (circles b) (circles c)}
    (P₀ P₁ : Piece (wordCurve A₀ a) (wordCurve A₀ b) f)
    (Q : Piece (wordCurve A₀ b) (wordCurve A₀ c) g)
    {R : Piece (wordCurve A₀ a) (wordCurve A₀ c)
      (BordismB.glue (BordismB.glue f (BordismB.cylinder (circles b))) g)}
    {gA : Fin P₁.T.numVertices → Fin R.T.numVertices}
    {gR : Fin Q.T.numVertices → Fin R.T.numVertices}
    (hR : Piece.IsPrismPiece R P₁ Q (glueL _ _ ∘ glueL _ _) (glueR _ _)
      (glueL _ _ ∘ glueR f (BordismB.cylinder (circles b))) gA gR)
    (X : WordColour κ.Colour a) (z : WordColour κ.Colour b) (Y : WordColour κ.Colour c)
    (x : colourSpace r κ P₀ X z) (w : colourSpace r κ Q z Y) :
    (Piece.seamPiece P₀ Q).value k r D R (κ.obj ∘ letterColour c Y)
        (κ.dual ∘ letterColour a X) (Class.id _) (Piece.seamGlue P₀ Q X z Y x w) =
      (hR.glued.{0} (isGluing_glueL_glueR _ _) (isGluing_glueL_glueR _ _) rfl k
        ⟨r.1, r.2.1⟩ r.2.2.1).glue (κ.obj ∘ letterColour c Y) (κ.dual ∘ letterColour b z)
        (κ.obj ∘ letterColour b z) (κ.dual ∘ letterColour a X)
        (fun l => κ.pairing (letterColour b z l))
        (P₀.value k r D P₁ (κ.obj ∘ letterColour b z) (κ.dual ∘ letterColour a X) (Class.id f) x)
        w := by
  have h := Piece.IsPrismPiece.value_glue_left.{0} (Q := Q)
    (jT := Function.comp (α := PrismSpace 1 (circles b).carrier) (glueL _ g)
      (glueR f (BordismB.cylinder (circles b)))) k r D hD₀
    (isGluing_glueL_glueR f _) (isGluing_glueL_glueR _ g) rfl rfl
    (κ.obj ∘ letterColour c Y) (κ.dual ∘ letterColour b z)
    (κ.obj ∘ letterColour b z) (κ.dual ∘ letterColour a X)
    (fun l => κ.pairing (letterColour b z l))
    (Piece.exists_isPrismPiece_seamPiece P₀ Q).choose_spec.choose_spec hR x w
  delta Piece.seamGlue Piece.seamGlued colourSpace at *
  with_reducible exact h

omit [Unique A₀.Letter] in
/-- A vector glued to a chosen piece and read through an isomorphism of the composite is the
glued vector of a seam piece read through the squeeze of the seam and that isomorphism, whenever
the vector is the value of the identity at a vector of another piece. -/
theorem PieceChoice.value_glue {G₁ : FreeMonoidalCategory PUnit.{1} →
      FreeMonoidalCategory PUnit.{1} → Type}
    {m : ∀ {a b : FreeMonoidalCategory PUnit.{1}}, G₁ a b →
      ((BordismBicat 1).evalWord (fun _ : PUnit.{1} => circle) a ⟶
        (BordismBicat 1).evalWord (fun _ : PUnit.{1} => circle) b)}
    (P : PieceChoice A₀ m r κ) (hD₀ : D.1 ≠ 0) {a b c : FreeMonoidalCategory PUnit.{1}}
    (t : BinarySentence G₁ b c) (s : BinarySentence G₁ a b)
    (P₀ : Piece (wordCurve A₀ a) (wordCurve A₀ b)
      (valueBordism (fun _ : PUnit.{1} => circle) m s))
    {h : BordismB (circles a) (circles c)} (S : Piece (wordCurve A₀ a) (wordCurve A₀ c) h)
    (p : CollarDiffeo (valueBordism (fun _ : PUnit.{1} => circle) m (t.comp s)) h)
    (X : WordColour κ.Colour a) (z : WordColour κ.Colour b) (Y : WordColour κ.Colour c)
    (x : colourSpace r κ P₀ X z) {u : colourSpace r κ (P.piece s) X z}
    (hu : u = P₀.value k r D (P.piece s) _ _ (Class.id _) x)
    (w : colourSpace r κ (P.piece t) z Y) :
    (P.piece (t.comp s)).value k r D S (κ.obj ∘ letterColour c Y) (κ.dual ∘ letterColour a X)
        (Class.ofDiffeo p) (P.glue D hD₀ t s X z Y u w) =
      (Piece.seamPiece P₀ (P.piece t)).value k r D S (κ.obj ∘ letterColour c Y)
        (κ.dual ∘ letterColour a X)
        (Class.ofDiffeo ((glueDiffeo
          (rightUnitDiffeo (valueBordism (fun _ : PUnit.{1} => circle) m s) 1 one_pos)
          (CollarDiffeo.refl (valueBordism (fun _ : PUnit.{1} => circle) m t))).trans p))
        (Piece.seamGlue P₀ (P.piece t) X z Y x w) := by
  subst hu
  have hG := (P.exists_glued_eq t s).choose_spec.choose_spec.choose_spec
  have hR' := (P.exists_glued_eq t s).choose_spec.choose_spec.choose
  have hglue : P.joinedGlue t s X z Y (P₀.value k r D (P.piece s) _ _ (Class.id _) x) w =
      (Piece.seamPiece P₀ (P.piece t)).value k r D (P.joined t s) (κ.obj ∘ letterColour c Y)
        (κ.dual ∘ letterColour a X) (Class.id _) (Piece.seamGlue P₀ (P.piece t) X z Y x w) := by
    delta PieceChoice.joinedGlue
    rw [hG]
    with_reducible exact (Piece.value_seamGlue_left D hD₀ P₀ (P.piece s) (P.piece t) hR' X z Y x
      w).symm
  have hseam : Class.ofDiffeo (seamDiffeo (valueBordism (fun _ : PUnit.{1} => circle) m s)
      (valueBordism (fun _ : PUnit.{1} => circle) m t)) =
      Class.ofDiffeo (glueDiffeo (rightUnitDiffeo (valueBordism (fun _ : PUnit.{1} => circle)
        m s) 1 one_pos) (CollarDiffeo.refl _)) :=
    (Class.hglue_ofDiffeo _ _).symm.trans ((congrArg (fun c => Class.hglue c _)
      (exists_rightUnitorDiffeo _).choose_spec).trans (Class.hglue_ofDiffeo _ _))
  refine (congrArg (fun v => (P.piece (t.comp s)).value k r D S (κ.obj ∘ letterColour c Y)
    (κ.dual ∘ letterColour a X) (Class.ofDiffeo p)
    ((P.joined t s).value k r D (P.piece (t.comp s)) (κ.obj ∘ letterColour c Y)
      (κ.dual ∘ letterColour a X) (Class.ofDiffeo (seamDiffeo _ _)) v)) hglue).trans ?_
  refine (Piece.value_comp k r D _ _ _ _ _ hD₀ _ _ _).trans ?_
  rw [← Class.ofDiffeo_refl]
  refine (Piece.value_comp k r D _ _ _ _ _ hD₀ _ _ _).trans ?_
  refine congrArg (fun c' => (Piece.seamPiece P₀ (P.piece t)).value k r D S _ _ c'
    (Piece.seamGlue P₀ (P.piece t) X z Y x w)) ?_
  rw [← Class.vcomp_ofDiffeo, Class.ofDiffeo_refl, Class.id_vcomp]
  exact (Class.vcomp_ofDiffeo _ p).symm.trans
    ((congrArg (fun c' => Class.vcomp c' _) hseam).trans (Class.vcomp_ofDiffeo _ p))

omit [Unique A₀.Letter] in
/-- The inverse of an isomorphism of class the identity has class the identity. -/
theorem ofDiffeo_symm_eq_id {M N : BordismB.ClosedOrientedManifold 1} {f : BordismB M N}
    {q : CollarDiffeo f f} (hq : Class.ofDiffeo q = Class.id f) :
    Class.ofDiffeo q.symm = Class.id f :=
  (Class.vcomp_id _).symm.trans ((congrArg (Class.vcomp _) hq.symm).trans
    ((Class.vcomp_ofDiffeo _ _).trans ((congrArg Class.ofDiffeo
      (CollarDiffeo.ext fun x => q.apply_symm_apply x)).trans (Class.ofDiffeo_refl _))))

open RibbonGen₁ (A) in
omit [Unique A₀.Letter] in
/-- The vector of the exchange is the moved unit at the value of the exchange. -/
theorem PieceChoice.symVec_braid
    (P : PieceChoice A₀ (fun x => dataHom.{1, 1, 1, 0} I.data x) r κ)
    (hsym : ∀ {a b : FreeMonoidalCategory PUnit.{1}} (x : BinaryWord₁.Symbol PUnit.{1} a b)
      (X : WordColour κ.Colour a),
      P.symVec x X = P.structuralVec U D (.word (.sym x)) trivial X)
    (hc : Nonempty (MarkedCurve.Correspondence (wordCurve A₀ (A.tensor A))
      (wordCurve A₀ (A.tensor A)) legSwap.1))
    (i j : κ.Colour)
    (hz : letterColour (A.tensor A) (j, i) ∘ hc.some.letters =
      letterColour (A₀ := A₀) (A.tensor A) (i, j)) :
    P.symVec (.braid RibbonGen₁.A RibbonGen₁.A) (i, j) =
      (U.movedPiece (a := A.tensor A) (b := A.tensor A) legSwap hc).value k r D
        (P.piece RibbonGen₁.σ)
        (κ.obj ∘ letterColour (A.tensor A) (j, i)) (κ.dual ∘ letterColour (A.tensor A) (i, j))
        (Class.id (BordismB.ofDiffeo legSwap.1 legSwap.2))
        (U.moved (a := A.tensor A) (b := A.tensor A) legSwap hc hz) := by
  have hsd : Class.ofDiffeo (structuralDiffeo (fun _ : PUnit.{1} => circle)
      (fun x => dataHom.{1, 1, 1, 0} I.data x) RibbonGen₁.σ trivial).symm =
      Class.id (BordismB.ofDiffeo legSwap.1 legSwap.2) :=
    ofDiffeo_symm_eq_id (structuralMark_hom _ _ _ _).symm
  refine (hsym (.braid RibbonGen₁.A RibbonGen₁.A) (i, j)).trans (Eq.trans ?_
    (congrArg (fun c => (U.movedPiece (a := A.tensor A) (b := A.tensor A) legSwap hc).value k r D
      (P.piece RibbonGen₁.σ) (κ.obj ∘ letterColour (A.tensor A) (j, i))
      (κ.dual ∘ letterColour (A.tensor A) (i, j)) c
      (U.moved (a := A.tensor A) (b := A.tensor A) legSwap hc hz)) hsd))
  rfl

end ShortProofs.TuraevViroExtended.Pieces

end
