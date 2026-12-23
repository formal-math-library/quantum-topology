/-
The values of whiskered classes on glued pieces out of the empty curve.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Pieces.BentRelabel
import Canon.Lemmas.ShortProofs.TuraevViro.Pieces.BentWhiskering
import Canon.Lemmas.ShortProofs.TuraevViro.Pieces.EmptySource
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.StateSumSystem
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.WhiskeredValue

/-!
# Whiskered classes on glued pieces

Two pieces out of the empty curve are glued along a prism with one second piece.  The value of a
class of cobordisms between the first two, whiskered with the second, carries a glued state to
the value on the first state glued with the same second state.  In a choice of pieces whose bands
follow replacements, gluing therefore commutes with the values of all classes out of the empty
word.

## Main results

* `Piece.value_vcomp_ofDiffeo`, `Piece.value_ofDiffeo_vcomp`: classes composed with isomorphisms.
* `Piece.IsPrismPiece.value_whiskered_glue`: **the value of a whiskered class.**
* `PieceChoice.value_whiskerRight_glue`: **gluing commutes with values of classes.**
-/

universe s w v u

open Set Function CategoryTheory Bicategory MonoidalCategory TensorCat BordismB DefectTQFT
open TuraevViro TuraevViro.Excision
open BordismPresentation.Surfaces (circles)
open BordismPresentation.Generation (valueBordism)
open ShortProofs.TuraevViro (bendTwo rangeValue)
open scoped Manifold ContDiff

noncomputable section

namespace ShortProofs.TuraevViroExtended.Pieces

open TwoBordism (Class)

attribute [local instance] TensorCat.centerPreadditive TensorCat.centerLinear

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  (r : {r : TensorCat.SimpleClass C → k //
    (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
    (∀ i, r (TensorCat.SimpleClass.dual k i) = r i) ∧ r (TensorCat.SimpleClass.unit k C) = 1})
  (D : {D : k // TensorCat.IsGlobalDimension k C D}) (hD₀ : D.1 ≠ 0)

namespace Piece

variable {M N : BordismB.ClosedOrientedManifold 1} {A : MarkedCurve M} {B : MarkedCurve N}
  {f g g' : BordismB M N} {P : Piece A B f} {Q : Piece A B g} {Q' : Piece A B g'}
  (Y : B.Letter → Center C) (X : A.Letter → Center C)

include hD₀ in
/-- A class followed by an isomorphism. -/
theorem value_vcomp_ofDiffeo (c : Class f g) (q : CollarDiffeo g g')
    (x : P.space k ⟨r.1, r.2.1⟩ Y X) :
    P.value k r D Q' Y X (Class.vcomp c (Class.ofDiffeo q)) x =
      Q.value k r D Q' Y X (Class.ofDiffeo q) (P.value k r D Q Y X c x) := by
  obtain ⟨V, rfl⟩ := c.exists_rep
  obtain ⟨U, hU⟩ := (Class.vcomp (Class.mk V) (Class.ofDiffeo q)).exists_rep
  obtain ⟨W, hW⟩ := (Class.ofDiffeo (bendInDiffeo q)).exists_rep
  obtain ⟨K⟩ := P.nonempty_triangulation Q (bendTwo V)
  obtain ⟨K'⟩ := Q.nonempty_triangulation Q' W
  obtain ⟨K''⟩ := P.nonempty_triangulation Q' (bendTwo U)
  rw [value_eq_rangeValue k r D Y X hD₀ hU rfl K'', value_eq_rangeValue k r D Y X hD₀ rfl rfl K,
    value_ofDiffeo k r D Y X hD₀ hW K']
  refine (LinearMap.congr_fun (ShortProofs.TuraevViro.rangeValue_comp k r D hD₀ K K' K''
    (projector_comp_map k K'.relative _ r D hD₀) ?_) x).symm
  rw [mk_bendTwo_vcomp_ofDiffeo hU, hW]
  exact Class.isVComp_vcomp _ _

include hD₀ in
/-- An isomorphism followed by a class. -/
theorem value_ofDiffeo_vcomp (q : CollarDiffeo f g) (c : Class g g')
    (x : P.space k ⟨r.1, r.2.1⟩ Y X) :
    P.value k r D Q' Y X (Class.vcomp (Class.ofDiffeo q) c) x =
      Q.value k r D Q' Y X c (P.value k r D Q Y X (Class.ofDiffeo q) x) := by
  obtain ⟨V, rfl⟩ := c.exists_rep
  obtain ⟨U, hU⟩ := (Class.vcomp (Class.ofDiffeo q) (Class.mk V)).exists_rep
  obtain ⟨W, hW⟩ := (Class.ofDiffeo (bendInDiffeo q)).exists_rep
  obtain ⟨K⟩ := P.nonempty_triangulation Q W
  obtain ⟨K'⟩ := Q.nonempty_triangulation Q' (bendTwo V)
  obtain ⟨K''⟩ := P.nonempty_triangulation Q' (bendTwo U)
  rw [value_eq_rangeValue k r D Y X hD₀ hU rfl K'', value_eq_rangeValue k r D Y X hD₀ rfl rfl K',
    value_ofDiffeo k r D Y X hD₀ hW K]
  refine (LinearMap.congr_fun (ShortProofs.TuraevViro.rangeValue_comp k r D hD₀ K K' K''
    (projector_comp_map k K'.relative _ r D hD₀) ?_) x).symm
  rw [mk_bendTwo_ofDiffeo_vcomp hU, hW]
  exact Class.isVComp_vcomp _ _

end Piece

section Whiskered

variable {M N L : BordismB.ClosedOrientedManifold 1} [IsEmpty M.carrier] {A : MarkedCurve M}
  {B : MarkedCurve N} {E : MarkedCurve L} {f f' y y' : BordismB M N} {g : BordismB N L}
  {h h' : BordismB M L} {P : Piece A B f} {P' : Piece A B f'} {Q : Piece B E g}
  {R : Piece A E h} {R' : Piece A E h'} {i₁ : f.carrier → y.carrier}
  {i₂ : (BordismB.cylinder N).carrier → y.carrier} {j₁ : y.carrier → h.carrier}
  {j₂ : g.carrier → h.carrier} {i₁' : f'.carrier → y'.carrier}
  {i₂' : (BordismB.cylinder N).carrier → y'.carrier} {j₁' : y'.carrier → h'.carrier}
  {j₂' : g.carrier → h'.carrier}
  {gA : Fin P.T.numVertices → Fin R.T.numVertices}
  {gR : Fin Q.T.numVertices → Fin R.T.numVertices}
  {gA' : Fin P'.T.numVertices → Fin R'.T.numVertices}
  {gR' : Fin Q.T.numVertices → Fin R'.T.numVertices}

open Classical in
include hD₀ in
/-- **The value of a whiskered class** on a glued state is the value on the first state, glued
with the second. -/
theorem Piece.IsPrismPiece.value_whiskered_glue
    (hR : Piece.IsPrismPiece R P Q (j₁ ∘ i₁) j₂ (j₁ ∘ i₂) gA gR)
    (hR' : Piece.IsPrismPiece R' P' Q (j₁' ∘ i₁') j₂' (j₁' ∘ i₂') gA' gR')
    (h₁ : BordismB.IsGluing f (BordismB.cylinder N) y i₁ i₂)
    (h₂ : BordismB.IsGluing y g h j₁ j₂)
    (h₁' : BordismB.IsGluing f' (BordismB.cylinder N) y' i₁' i₂')
    (h₂' : BordismB.IsGluing y' g h' j₁' j₂')
    (G : Glued.{s} k ⟨r.1, r.2.1⟩ P Q R) (G' : Glued.{s} k ⟨r.1, r.2.1⟩ P' Q R')
    (hG : G.FollowsReplacements r D G' (P.surfaceMap R gA) (P'.surfaceMap R' gA')
      (Q.surfaceMap R gR) (Q.surfaceMap R' gR'))
    (c : Class f f') (Y : E.Letter → Center C) (z' z : B.Letter → Center C)
    (X : A.Letter → Center C) (π : ∀ b, z' b ⊗ z b ⟶ 𝟙_ (Center C))
    (v : P.space k ⟨r.1, r.2.1⟩ z X) (w : Q.space k ⟨r.1, r.2.1⟩ Y z') :
    R.value k r D R' Y X
        (Class.hcomp h₂ h₂' (Class.hcomp h₁ h₁' c (Class.id (BordismB.cylinder N)))
          (Class.id g))
        (G.glue Y z' z X π v w) =
      G'.glue Y z' z X π (P.value k r D P' z X c v) w := by
  refine Exists.elim c.exists_rep fun W hW => ?_
  refine Exists.elim (Class.hcomp h₂ h₂'
    (Class.hcomp h₁ h₁' c (Class.id (BordismB.cylinder N))) (Class.id g)).exists_rep
    fun Z hZ => ?_
  refine Exists.elim (exists_isGluing_bendIn_of_isEmpty h₁ h₂) fun a ha => ?_
  refine Exists.elim (exists_isGluing_bendIn_of_isEmpty h₁' h₂') fun b hb => ?_
  refine Nonempty.elim (P.nonempty_triangulation P' (bendTwo W)) fun K => ?_
  refine Nonempty.elim (R.nonempty_triangulation R' (bendTwo Z)) fun K' => ?_
  have hX := mk_bendTwo_hcomp_of_isEmpty h₁ h₂ h₁' h₂' ha.1 hb.1 ha.2.1 ha.2.2 hb.2.1 hb.2.2
    (W := W) (Z := Z) (hW ▸ hZ)
  rw [Piece.value_eq_rangeValue k r D Y X hD₀ hZ rfl K',
    Piece.value_eq_rangeValue k r D z X hD₀ hW rfl K]
  let ι : (glue (BordismB.cylinder N) g).carrier →
      ((glue (BordismB.cylinder N) g).sum (BordismB.cylinder M).mate).carrier := Sum.inl
  refine Piece.IsPrismPiece.rangeValue_whiskered_glue r D hD₀ hR hR' ha.1 hb.1
    (zR := ι ∘ glueR (BordismB.cylinder N) g) (zT := ι ∘ glueL (BordismB.cylinder N) g)
    ha.2.1 hb.2.1 ha.2.2 hb.2.2 ?_
    (fun h₀ Z₀ Y₀ => projector_comp_map_identity k r D hD₀ h₀ Z₀ Y₀) G G' hG rfl K hX K'
    Y z' z X π v w
  rintro (q | q)
  · rcases (isGluing_glueL_glueR (BordismB.cylinder N) g).exists_eq q with
      ⟨p, rfl⟩ | ⟨p, rfl⟩
    exacts [Or.inr ⟨p, rfl⟩, Or.inl ⟨p, rfl⟩]
  · exact isEmptyElim (α := M.carrier) (cylinderDiffeomorph M q).2

open Classical in
include hD₀ in
/-- The value of a whiskered class, read on other pieces through isomorphisms of the glued
bordisms. -/
theorem Piece.IsPrismPiece.value_glue_of_comm
    (hR : Piece.IsPrismPiece R P Q (j₁ ∘ i₁) j₂ (j₁ ∘ i₂) gA gR)
    (hR' : Piece.IsPrismPiece R' P' Q (j₁' ∘ i₁') j₂' (j₁' ∘ i₂') gA' gR')
    (h₁ : BordismB.IsGluing f (BordismB.cylinder N) y i₁ i₂)
    (h₂ : BordismB.IsGluing y g h j₁ j₂)
    (h₁' : BordismB.IsGluing f' (BordismB.cylinder N) y' i₁' i₂')
    (h₂' : BordismB.IsGluing y' g h' j₁' j₂')
    (G : Glued.{s} k ⟨r.1, r.2.1⟩ P Q R) (G' : Glued.{s} k ⟨r.1, r.2.1⟩ P' Q R')
    (hG : G.FollowsReplacements r D G' (P.surfaceMap R gA) (P'.surfaceMap R' gA')
      (Q.surfaceMap R gR) (Q.surfaceMap R' gR'))
    {h₀ h₀' : BordismB M L} (S : Piece A E h₀) (S' : Piece A E h₀') (q : CollarDiffeo h h₀)
    (q' : CollarDiffeo h' h₀') (c : Class f f') (d : Class h₀ h₀')
    (hd : Class.vcomp (Class.ofDiffeo q) d = Class.vcomp (Class.hcomp h₂ h₂'
      (Class.hcomp h₁ h₁' c (Class.id (BordismB.cylinder N))) (Class.id g)) (Class.ofDiffeo q'))
    (Y : E.Letter → Center C) (z' z : B.Letter → Center C) (X : A.Letter → Center C)
    (π : ∀ b, z' b ⊗ z b ⟶ 𝟙_ (Center C))
    (v : P.space k ⟨r.1, r.2.1⟩ z X) (w : Q.space k ⟨r.1, r.2.1⟩ Y z') :
    S.value k r D S' Y X d (R.value k r D S Y X (Class.ofDiffeo q) (G.glue Y z' z X π v w)) =
      R'.value k r D S' Y X (Class.ofDiffeo q')
        (G'.glue Y z' z X π (P.value k r D P' z X c v) w) :=
  (Piece.value_ofDiffeo_vcomp r D hD₀ Y X q d _).symm.trans
    ((congrArg (fun c' => R.value k r D S' Y X c' (G.glue Y z' z X π v w)) hd).trans
      ((Piece.value_vcomp_ofDiffeo r D hD₀ Y X _ q' _).trans
        (congrArg (R'.value k r D S' Y X (Class.ofDiffeo q'))
          (hR.value_whiskered_glue r D hD₀ hR' h₁ h₂ h₁' h₂' G G' hG c Y z' z X π v w))))

end Whiskered

/-- The absorption of the cylinder at a seam commutes with whiskering. -/
theorem vcomp_seamDiffeo {a b c : FreeMonoidalCategory PUnit.{1}}
    {f f' : (BordismBicat 1).evalWord (fun _ : PUnit.{1} => circle) a ⟶
      (BordismBicat 1).evalWord (fun _ : PUnit.{1} => circle) b}
    (g : (BordismBicat 1).evalWord (fun _ : PUnit.{1} => circle) b ⟶
      (BordismBicat 1).evalWord (fun _ : PUnit.{1} => circle) c)
    (η : f ⟶ f') :
    Class.vcomp (Class.ofDiffeo (seamDiffeo (a := a) f g)) (η ▷ g) =
      Class.vcomp (Class.hglue (Class.hglue η (Class.id (BordismB.cylinder (circles b))))
        (Class.id g)) (Class.ofDiffeo (seamDiffeo f' g)) := by
  have hρ : Class.vcomp (Class.ofDiffeo (exists_rightUnitorDiffeo (a := a) f).choose) η =
      Class.vcomp (Class.hglue η (Class.id (BordismB.cylinder (circles b))))
        (Class.ofDiffeo (exists_rightUnitorDiffeo (a := a) f').choose) := by
    rw [(exists_rightUnitorDiffeo (a := a) f).choose_spec,
      (exists_rightUnitorDiffeo (a := a) f').choose_spec]
    exact (Bicategory.rightUnitor_naturality η).symm
  refine (congrArg (fun e => Class.vcomp e (Class.hglue η (Class.id g)))
    (Class.hglue_ofDiffeo _ _).symm).trans ((Class.hglue_vcomp _ _ _ _).symm.trans ?_)
  refine Eq.trans ?_ (congrArg (Class.vcomp _) (Class.hglue_ofDiffeo _ _))
  refine Eq.trans ?_ (Class.hglue_vcomp _ _ _ _)
  exact congrArg₂ Class.hglue hρ ((Class.vcomp_id _).trans (Class.id_vcomp _).symm)

namespace PieceChoice

variable {A₀ : MarkedCurve circle}
  {G₁ : FreeMonoidalCategory PUnit.{1} → FreeMonoidalCategory PUnit.{1} → Type}
  {m : ∀ {a b : FreeMonoidalCategory PUnit.{1}}, G₁ a b →
    ((BordismBicat 1).evalWord (fun _ : PUnit.{1} => circle) a ⟶
      (BordismBicat 1).evalWord (fun _ : PUnit.{1} => circle) b)}
  {κ : CircleColours k C} {r} (P : PieceChoice A₀ m r κ)

include hD₀ in
/-- **Gluing commutes with the values of classes** out of the empty word, when the bands follow
replacements. -/
theorem value_whiskerRight_glue {b c : FreeMonoidalCategory PUnit.{1}} (t : BinarySentence G₁ b c)
    {s s' : BinarySentence G₁ .unit b}
    (hG : ∀ gA gR gA' gR',
      Piece.IsPrismPiece (P.joined t s) (P.piece s) (P.piece t) (glueL _ _ ∘ glueL _ _) (glueR _ _)
        (glueL _ _ ∘ glueR _ (BordismB.cylinder (circles b))) gA gR →
      Piece.IsPrismPiece (P.joined t s') (P.piece s') (P.piece t) (glueL _ _ ∘ glueL _ _)
        (glueR _ _) (glueL _ _ ∘ glueR _ (BordismB.cylinder (circles b))) gA' gR' →
      (P.glued t s).FollowsReplacements r D (P.glued t s')
        ((P.piece s).surfaceMap (P.joined t s) gA)
        ((P.piece s').surfaceMap (P.joined t s') gA')
        ((P.piece t).surfaceMap (P.joined t s) gR) ((P.piece t).surfaceMap (P.joined t s') gR'))
    (η : (BordismBicat 1).evalSentence (fun _ : PUnit.{1} => circle) m s ⟶
      (BordismBicat 1).evalSentence (fun _ : PUnit.{1} => circle) m s')
    (X : WordColour κ.Colour .unit) (z : WordColour κ.Colour b) (Y : WordColour κ.Colour c)
    (v : colourSpace r κ (P.piece s) X z) (w : colourSpace r κ (P.piece t) z Y) :
    (P.piece (t.comp s)).value k r D (P.piece (t.comp s')) (κ.obj ∘ letterColour c Y)
        (κ.dual ∘ letterColour .unit X)
        (η ▷ (BordismBicat 1).evalSentence (fun _ : PUnit.{1} => circle) m t)
        (P.glue D hD₀ t s X z Y v w) =
      P.glue D hD₀ t s' X z Y
        ((P.piece s).value k r D (P.piece s') (κ.obj ∘ letterColour b z)
          (κ.dual ∘ letterColour .unit X) η v) w := by
  have : IsEmpty (circles (.unit : FreeMonoidalCategory PUnit.{1})).carrier :=
    inferInstanceAs (IsEmpty (BordismB.ClosedOrientedManifold.empty 1).carrier)
  have hR := (P.isPrismPiece t s).choose_spec.choose_spec
  have hR' := (P.isPrismPiece t s').choose_spec.choose_spec
  exact hR.value_glue_of_comm r D hD₀ hR' (isGluing_glueL_glueR _ _) (isGluing_glueL_glueR _ _)
    (isGluing_glueL_glueR _ _) (isGluing_glueL_glueR _ _) (P.glued t s) (P.glued t s')
    (hG _ _ _ _ hR hR') (P.piece (t.comp s)) (P.piece (t.comp s'))
    (seamDiffeo _ _) (seamDiffeo _ _) η _ (vcomp_seamDiffeo _ η) _ _ _ _
    (fun j => κ.pairing (letterColour b z j)) v w

end PieceChoice

end ShortProofs.TuraevViroExtended.Pieces

end
