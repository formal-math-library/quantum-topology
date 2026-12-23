/-
The system of pieces of chosen triangulations of the values of sentences.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Pieces.CoherenceDiffeo
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.Glue
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.GluedInsertion
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.LetterColours
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.PrismPiece
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.UnionValue
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.ValueEquiv

/-!
# The state-sum system of pieces

A choice of pieces gives every sentence in the circle some piece of its value in the bordism
bicategory, every composite the piece glued with a cylinder at the seam, every tensor product a
union, and vectors at the structure symbols.  With colours that glue circles bijectively it gives
a system of pieces: gluing and union are followed by the values of the identifications with the
pieces chosen for the sentences, and paragraphs act by the state sums of their values.

## Main definitions

* `ShortProofs.TuraevViroExtended.Pieces.CircleColours`: colours that glue circles bijectively.
* `ShortProofs.TuraevViroExtended.Pieces.PieceChoice`: the choices of pieces.
* `seamDiffeo`: the cylinder at a seam is absorbed.
* `PieceChoice.system`: the system of pieces.
-/

universe w v u

open Function CategoryTheory Bicategory MonoidalCategory TensorCat BordismB DefectTQFT TuraevViro
open TuraevViro.Excision
open Oriented.CobBicat
open BordismPresentation.Surfaces (circles)
open BordismPresentation.Generation (valueBordism)
open scoped TensorProduct DirectSum

noncomputable section

namespace ShortProofs.TuraevViroExtended.Pieces

attribute [local instance] TensorCat.centerPreadditive TensorCat.centerLinear

variable (k : Type w) [Field k] [IsAlgClosed k] (C : Type u) [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]

/-- Finitely many colours of circles with dual ones that pair with them and glue circles
bijectively. -/
structure CircleColours where
  /-- The colours. -/
  Colour : Type
  [finite : Finite Colour]
  /-- The colour of an outgoing letter. -/
  obj : Colour → Center C
  /-- The colour of an incoming letter. -/
  dual : Colour → Center C
  /-- The pairings. -/
  pairing : ∀ i, dual i ⊗ obj i ⟶ 𝟙_ (Center C)
  bijective_tubeGlue : ∀ A B : C,
    Bijective (tubeGlue k obj dual (fun i => (pairing i).f) A B)

instance (κ : CircleColours k C) : Finite κ.Colour := κ.finite

variable {k C} {A₀ : MarkedCurve circle}

/-- The colours of a union of two words are those of the two. -/
theorem comp_letterColour_tensor {I : Type} {α : Type*} (c : I → α)
    {a b : FreeMonoidalCategory PUnit.{1}} (X : WordColour I a) (X' : WordColour I b) :
    Sum.elim (c ∘ letterColour (A₀ := A₀) a X) (c ∘ letterColour b X') =
      c ∘ letterColour (a.tensor b) (X, X') :=
  funext fun j => by cases j <;> rfl

variable {G₁ : FreeMonoidalCategory PUnit.{1} → FreeMonoidalCategory PUnit.{1} → Type}
  (m : ∀ {a b : FreeMonoidalCategory PUnit.{1}}, G₁ a b →
    ((BordismBicat 1).evalWord (fun _ : PUnit.{1} => circle) a ⟶
      (BordismBicat 1).evalWord (fun _ : PUnit.{1} => circle) b))

variable (A₀) in
/-- The piece of the value of a sentence. -/
abbrev SentencePiece {a b : FreeMonoidalCategory PUnit.{1}} (s : BinarySentence G₁ a b) : Type :=
  Piece (wordCurve A₀ a) (wordCurve A₀ b) (valueBordism (fun _ : PUnit.{1} => circle) m s)

variable (r : {r : TensorCat.SimpleClass C → k // (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
    (∀ i, r (TensorCat.SimpleClass.dual k i) = r i) ∧ r (TensorCat.SimpleClass.unit k C) = 1})

/-- The space of a piece at colours of its words. -/
abbrev colourSpace (κ : CircleColours k C) {a b : FreeMonoidalCategory PUnit.{1}}
    {f : BordismB (circles a) (circles b)} (P : Piece (wordCurve A₀ a) (wordCurve A₀ b) f)
    (X : WordColour κ.Colour a) (Y : WordColour κ.Colour b) :=
  P.space k ⟨r.1, r.2.1⟩ (κ.obj ∘ letterColour b Y) (κ.dual ∘ letterColour a X)

omit [IsAlgClosed k] [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C] in
/-- The right unitor is the class of an isomorphism. -/
theorem exists_rightUnitorDiffeo {a b : FreeMonoidalCategory PUnit.{1}}
    (f : (BordismBicat 1).evalWord (fun _ : PUnit.{1} => circle) a ⟶
      (BordismBicat 1).evalWord (fun _ : PUnit.{1} => circle) b) :
    ∃ q : CollarDiffeo (BordismB.glue f (BordismB.cylinder (circles b))) f,
      TwoBordism.Class.ofDiffeo q = (Bicategory.rightUnitor f).hom :=
  let ⟨q, hq⟩ := isDiffeoClass_rightUnitor f
  ⟨q, hq.symm⟩

/-- Two bordisms glued with a cylinder between, read as their composite. -/
def seamDiffeo {a b c : FreeMonoidalCategory PUnit.{1}} (f : BordismB (circles a) (circles b))
    (g : BordismB (circles b) (circles c)) :
    CollarDiffeo (BordismB.glue (BordismB.glue f (BordismB.cylinder (circles b))) g)
      (BordismB.glue f g) :=
  glueDiffeo (exists_rightUnitorDiffeo f).choose (CollarDiffeo.refl g)

variable (A₀) in
/-- A choice of some piece for the value of every sentence, of a piece glued with a cylinder for
every composite and of a union for every tensor product, with vectors at the structure symbols. -/
structure PieceChoice (κ : CircleColours k C) where
  /-- The pieces. -/
  piece : ∀ {a b : FreeMonoidalCategory PUnit.{1}} (s : BinarySentence G₁ a b), SentencePiece A₀ m s
  /-- The glued piece of a composite, with the cylinder at the seam. -/
  joined : ∀ {a b c : FreeMonoidalCategory PUnit.{1}} (t : BinarySentence G₁ b c)
    (s : BinarySentence G₁ a b),
    Piece (wordCurve A₀ a) (wordCurve A₀ c)
      (BordismB.glue (BordismB.glue (valueBordism (fun _ : PUnit.{1} => circle) m s)
        (BordismB.cylinder (circles b))) (valueBordism (fun _ : PUnit.{1} => circle) m t))
  /-- It is glued along the prism over the seam. -/
  isPrismPiece : ∀ {a b c : FreeMonoidalCategory PUnit.{1}} (t : BinarySentence G₁ b c)
    (s : BinarySentence G₁ a b), ∃ gA gR,
    Piece.IsPrismPiece (joined t s) (piece s) (piece t) (glueL _ _ ∘ glueL _ _) (glueR _ _)
      (glueL _ _ ∘ glueR _ (BordismB.cylinder (circles b))) gA gR
  /-- The union of a tensor product. -/
  united : ∀ {a b a' b' : FreeMonoidalCategory PUnit.{1}} (s : BinarySentence G₁ a b)
    (t : BinarySentence G₁ a' b'),
    Piece ((wordCurve A₀ a).sum (wordCurve A₀ a')) ((wordCurve A₀ b).sum (wordCurve A₀ b'))
      ((valueBordism (fun _ : PUnit.{1} => circle) m s).sum
        (valueBordism (fun _ : PUnit.{1} => circle) m t))
  /-- The vertices of the first part of a union. -/
  left : ∀ {a b a' b' : FreeMonoidalCategory PUnit.{1}} (s : BinarySentence G₁ a b)
    (t : BinarySentence G₁ a' b'), Fin (piece s).surface.triangulation.numVertices →
      Fin (united s t).surface.triangulation.numVertices
  /-- The vertices of the second part. -/
  right : ∀ {a b a' b' : FreeMonoidalCategory PUnit.{1}} (s : BinarySentence G₁ a b)
    (t : BinarySentence G₁ a' b'), Fin (piece t).surface.triangulation.numVertices →
      Fin (united s t).surface.triangulation.numVertices
  /-- It is the union. -/
  isUnion : ∀ {a b a' b' : FreeMonoidalCategory PUnit.{1}} (s : BinarySentence G₁ a b)
    (t : BinarySentence G₁ a' b'),
    Piece.IsUnion (united s t) (piece s) (piece t) (left s t) (right s t)
  /-- The vector of a structure symbol. -/
  symVec : ∀ {a b : FreeMonoidalCategory PUnit.{1}} (x : BinaryWord₁.Symbol PUnit.{1} a b)
    (X : WordColour κ.Colour a), colourSpace r κ (piece (.word (.sym x))) X (symbolPerm x X)
  /-- The vector of the formal inverse of a structure symbol. -/
  symInvVec : ∀ {a b : FreeMonoidalCategory PUnit.{1}} (x : BinaryWord₁.Symbol PUnit.{1} a b)
    (Y : WordColour κ.Colour b),
    colourSpace r κ (piece (.word (.symInv x))) Y ((symbolPerm x).symm Y)

variable {m r} {κ : CircleColours k C} (P : PieceChoice A₀ m r κ) [Unique A₀.Letter]
  (D : {D : k // TensorCat.IsGlobalDimension k C D}) (hD₀ : D.1 ≠ 0)

namespace PieceChoice

variable {a b c a' b' : FreeMonoidalCategory PUnit.{1}}

omit [Unique A₀.Letter] in
/-- The bands of a prism piece glue the space of a composite. -/
theorem exists_prismGlued (t : BinarySentence G₁ b c) (s : BinarySentence G₁ a b) :
    ∃ G : Glued.{0} k ⟨r.1, r.2.1⟩ (P.piece s) (P.piece t) (P.joined t s),
      ∃ gA gR, ∃ hR : Piece.IsPrismPiece (P.joined t s) (P.piece s) (P.piece t)
        (glueL _ _ ∘ glueL _ _) (glueR _ _)
        (glueL _ _ ∘ glueR _ (BordismB.cylinder (circles b))) gA gR,
        G = hR.glued (isGluing_glueL_glueR _ _) (isGluing_glueL_glueR _ _) rfl k
          ⟨r.1, r.2.1⟩ r.2.2.1 :=
  ⟨_, _, _, (P.isPrismPiece t s).choose_spec.choose_spec, rfl⟩

omit [Unique A₀.Letter] in
/-- The space of a glued piece is glued from those of the two by the bands of its prism piece. -/
def glued (t : BinarySentence G₁ b c) (s : BinarySentence G₁ a b) :
    Glued.{0} k ⟨r.1, r.2.1⟩ (P.piece s) (P.piece t) (P.joined t s) :=
  (P.exists_prismGlued t s).choose

omit [Unique A₀.Letter] in
/-- The gluing of a composite is that of a prism piece. -/
theorem exists_glued_eq (t : BinarySentence G₁ b c) (s : BinarySentence G₁ a b) :
    ∃ gA gR, ∃ hR : Piece.IsPrismPiece (P.joined t s) (P.piece s) (P.piece t)
      (glueL _ _ ∘ glueL _ _) (glueR _ _)
      (glueL _ _ ∘ glueR _ (BordismB.cylinder (circles b))) gA gR,
      P.glued t s = hR.glued (isGluing_glueL_glueR _ _) (isGluing_glueL_glueR _ _) rfl k
        ⟨r.1, r.2.1⟩ r.2.2.1 :=
  (P.exists_prismGlued t s).choose_spec

/-- The gluing of two chosen pieces at colours of the words, before the seam is absorbed. -/
def joinedGlue (t : BinarySentence G₁ b c) (s : BinarySentence G₁ a b) (X : WordColour κ.Colour a)
    (z : WordColour κ.Colour b) (Y : WordColour κ.Colour c) :
    colourSpace r κ (P.piece s) X z →ₗ[k] colourSpace r κ (P.piece t) z Y →ₗ[k]
      colourSpace r κ (P.joined t s) X Y :=
  (P.glued t s).glue (κ.obj ∘ letterColour c Y) (κ.dual ∘ letterColour b z)
    (κ.obj ∘ letterColour b z) (κ.dual ∘ letterColour a X)
    fun j => κ.pairing (letterColour b z j)

/-- The space of the glued piece read on the piece of the composite. -/
def seamEquiv (t : BinarySentence G₁ b c) (s : BinarySentence G₁ a b) (X : WordColour κ.Colour a)
    (Y : WordColour κ.Colour c) :
    colourSpace r κ (P.joined t s) X Y ≃ₗ[k] colourSpace r κ (P.piece (t.comp s)) X Y :=
  (P.joined t s).valueEquiv k r D (P.piece (t.comp s)) _ _ hD₀
    (seamDiffeo (valueBordism (fun _ : PUnit.{1} => circle) m s)
      (valueBordism (fun _ : PUnit.{1} => circle) m t))

/-- The gluing of two chosen pieces at colours of the words. -/
def glue (t : BinarySentence G₁ b c) (s : BinarySentence G₁ a b) (X : WordColour κ.Colour a)
    (z : WordColour κ.Colour b) (Y : WordColour κ.Colour c) :
    colourSpace r κ (P.piece s) X z →ₗ[k] colourSpace r κ (P.piece t) z Y →ₗ[k]
      colourSpace r κ (P.piece (t.comp s)) X Y :=
  (P.joinedGlue t s X z Y).compr₂ (P.seamEquiv D hD₀ t s X Y).toLinearMap

/-- Over all colours of the middle word the gluing is bijective. -/
theorem bijective_glue [DecidableEq (WordColour κ.Colour b)] (t : BinarySentence G₁ b c)
    (s : BinarySentence G₁ a b) (X : WordColour κ.Colour a) (Y : WordColour κ.Colour c) :
    Bijective (DirectSum.toModule k (WordColour κ.Colour b)
      (colourSpace r κ (P.piece (t.comp s)) X Y)
      fun z => TensorProduct.lift (P.glue D hD₀ t s X z Y)) := by
  classical
  have : Fintype ((wordCurve A₀ b).Letter → κ.Colour) := Fintype.ofFinite _
  have h : Bijective (DirectSum.toModule k (WordColour κ.Colour b)
      (colourSpace r κ (P.joined t s) X Y)
      fun z => TensorProduct.lift (P.joinedGlue t s X z Y)) :=
    bijective_toModule_comp_equiv (letterColourEquiv κ.Colour b)
      (fun l => TensorProduct.lift ((P.glued t s).glue (κ.obj ∘ letterColour c Y) (κ.dual ∘ l)
        (κ.obj ∘ l) (κ.dual ∘ letterColour a X) fun j => κ.pairing (l j)))
      ((P.glued t s).bijective_glue (κ.obj ∘ letterColour c Y) (κ.dual ∘ letterColour a X)
        κ.obj κ.dual κ.pairing κ.bijective_tubeGlue)
  have key : (DirectSum.toModule k (WordColour κ.Colour b)
        (colourSpace r κ (P.piece (t.comp s)) X Y)
        fun z => TensorProduct.lift (P.glue D hD₀ t s X z Y)) =
      (P.seamEquiv D hD₀ t s X Y).toLinearMap ∘ₗ DirectSum.toModule k (WordColour κ.Colour b)
        (colourSpace r κ (P.joined t s) X Y)
        fun z => TensorProduct.lift (P.joinedGlue t s X z Y) :=
    DirectSum.linearMap_ext k fun z => TensorProduct.ext' fun v w => by
      simp [glue]
  rw [key]
  exact (P.seamEquiv D hD₀ t s X Y).bijective.comp h

/-- The space of a tensor product at colours of the words. -/
def unionEquiv (s : BinarySentence G₁ a b) (t : BinarySentence G₁ a' b')
    (X : WordColour κ.Colour a) (Y : WordColour κ.Colour b) (X' : WordColour κ.Colour a')
    (Y' : WordColour κ.Colour b') :
    colourSpace r κ (P.piece s) X Y ⊗[k] colourSpace r κ (P.piece t) X' Y' ≃ₗ[k]
      colourSpace r κ (P.piece (s.tensor t)) (X, X') (Y, Y') :=
  ((P.isUnion s t).unionEquiv k ⟨r.1, r.2.1⟩ _ _ _ _).trans
    ((Piece.rangeCast k (P.united s t).surface.closure ⟨r.1, r.2.1⟩
      (congrArg₂ Sum.elim (comp_letterColour_tensor κ.obj Y Y')
        (comp_letterColour_tensor κ.dual X X'))).trans
      ((P.united s t).valueEquiv k r D (P.piece (s.tensor t)) _ _ hD₀ (CollarDiffeo.refl _)))

variable {G₂ : ∀ {a b : FreeMonoidalCategory PUnit.{1}}, BinarySentence G₁ a b →
    BinarySentence G₁ a b → Type}
  (t₂ : ∀ {a b : FreeMonoidalCategory PUnit.{1}} {f g : BinarySentence G₁ a b}, G₂ f g →
    ((BordismBicat 1).evalSentence (fun _ : PUnit.{1} => circle) m f ⟶
      (BordismBicat 1).evalSentence (fun _ : PUnit.{1} => circle) m g))

/-- **The system of the chosen pieces**, paragraphs acting by the state sums of their values. -/
def system : PieceSystem κ.Colour k G₂ where
  space s X Y := ModuleCat.of k (colourSpace r κ (P.piece s) X Y)
  glue t s X z Y := P.glue D hD₀ t s X z Y
  bijective_glue t s X Y := by
    classical
    exact P.bijective_glue D hD₀ t s X Y
  union s t X Y X' Y' := TensorProduct.curry (P.unionEquiv D hD₀ s t X Y X' Y').toLinearMap
  bijective_union s t X Y X' Y' := by
    have h : TensorProduct.lift (TensorProduct.curry (P.unionEquiv D hD₀ s t X Y X' Y').toLinearMap) =
        (P.unionEquiv D hD₀ s t X Y X' Y').toLinearMap := TensorProduct.ext' fun _ _ => rfl
    exact (congrArg (fun l : _ →ₗ[k] _ => Bijective l) h).mpr (P.unionEquiv D hD₀ s t X Y X' Y').bijective
  symVec x X := P.symVec x X
  symInvVec x Y := P.symInvVec x Y
  act {a b} f g p X Y :=
    (P.piece f).value k r D (P.piece g) (κ.obj ∘ letterColour b Y) (κ.dual ∘ letterColour a X)
      ((BordismBicat 1).evalParagraph (fun _ : PUnit.{1} => circle) m t₂ p)

end PieceChoice

end ShortProofs.TuraevViroExtended.Pieces

end
