/-
The extended theory from a choice of pieces compared with the values in linear categories.
-/
import Canon.TuraevViro.ExtendedTheory.Proofs.Sentences.IdentitySystem
import Canon.TuraevViro.ExtendedTheory.Proofs.Sentences.SentencePieces

/-!
# The extended theory from chosen pieces

A choice of pieces, whose system is coherent, spanned and compared with the values of data in
linear categories, has surfaces bounded by circles with insertion systems and the spaces of the
pieces.  So a homomorphism compared with that data is the extended Turaev–Viro theory as soon as
gluing commutes with the values of whiskered classes.

## Main results

* `ShortProofs.TuraevViroExtended.exists_sentenceSurfaces`: the surfaces, their systems and
  spaces, paragraphs and gluing.
* `ShortProofs.TuraevViroExtended.isExtendedTheory_of_pieceChoice`: the criterion.
-/

open Function CategoryTheory Bicategory MonoidalCategory BordismB TensorCat TuraevViro DefectTQFT
open BordismPresentation BordismPresentation.Model
open BordismPresentation.Generation (valueBordism)
open CategoryTheory.FinSemisimpleLinCat
open ShortProofs.TuraevViro (rangeValue)
open ShortProofs.TuraevViroExtended.Pieces (MarkedCurve Piece PieceChoice CircleColours wordCurve
  letterColour colourSpace WordColour)

universe v u

noncomputable section

namespace ShortProofs.TuraevViroExtended

attribute [local instance] TensorCat.centerPreadditive TensorCat.centerLinear

/-- Parallel cells over equal objects have a cell equal to a given one. -/
theorem exists_cell_heq {B : SymMonBicat} {a b b' : B.carrier} (hb : b = b') {f g : a ⟶ b}
    {f' g' : a ⟶ b'} (hf : f ≍ f') (hg : g ≍ g') (η : f' ⟶ g') : ∃ c : f ⟶ g, c ≍ η := by
  subst hb
  obtain rfl := eq_of_heq hf
  obtain rfl := eq_of_heq hg
  exact ⟨η, HEq.rfl⟩

/-- A whiskered cell over equal objects, between composites written with other names. -/
theorem heq_whiskerRight {B : SymMonBicat} {a b b' d d' : B.carrier} (hb : b = b') (hd : d = d')
    {f g : a ⟶ b} {f' g' : a ⟶ b'} {h : b ⟶ d} {h' : b' ⟶ d'} {F G : a ⟶ d'}
    (hf : f ≍ f') (hg : g ≍ g') (hh : h ≍ h') {c : f ⟶ g} {η : f' ⟶ g'} (hc : c ≍ η)
    (q : F = f' ≫ h') (q' : G = g' ≫ h') :
    c ▷ h ≍ eqToHom q ≫ η ▷ h' ≫ eqToHom q'.symm := by
  subst hb hd
  obtain rfl := eq_of_heq hf
  obtain rfl := eq_of_heq hg
  obtain rfl := eq_of_heq hh
  obtain rfl := eq_of_heq hc
  subst q q'
  simp

variable {k : Type} [Field k] [IsAlgClosed k]
  {V : FinSemisimpleLinCat.DeligneSymMonBicat.{0, v, max u v} k}
  {Z : SymmetricMonoidalHomomorphism (BordismBicat 1) V.toSymMonBicat}
  {I : BuildInput} {hI : I.IsCircleInput}
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  {r : {r : TensorCat.SimpleClass C → k //
    (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
    (∀ i, r (TensorCat.SimpleClass.dual k i) = r i) ∧ r (TensorCat.SimpleClass.unit k C) = 1}}
  {D : {D : k // TensorCat.IsGlobalDimension k C D}}
  {A₀ : MarkedCurve circle} [Unique A₀.Letter] {κ : CircleColours k C}
  (P : PieceChoice A₀ (fun x => dataHom.{1, 1, 1, 0} I.data x) r κ)
  (z : κ.Colour → DrinfeldCenter C)

/-- The class of a cobordism between surfaces of sentences as a class between their values, also
whiskered by the value of a sentence. -/
theorem exists_whiskered_cell {m n : ℕ}
    (h : BinarySentence RibbonGen₁.{0} (Surfaces.circlesWord m) (Surfaces.circlesWord n))
    {h₀ : TuraevViro.circles m ⟶ TuraevViro.circles n}
    (hh : h₀ ≍ (modelOfData.{1, 1, 1, 0} I.data hI.isAnomalyFree_data).sentence h)
    (s s' : BinarySentence RibbonGen₁.{0} .unit (Surfaces.circlesWord m))
    (η : sentenceSurface hI m s ⟶ sentenceSurface hI m s')
    (q : sentenceSurface hI n (h.comp s) = sentenceSurface hI m s ≫ h₀)
    (q' : sentenceSurface hI n (h.comp s') = sentenceSurface hI m s' ≫ h₀) :
    ∃ c : (BordismBicat 1).evalSentence (fun _ : PUnit.{1} => circle)
        (fun x => dataHom.{1, 1, 1, 0} I.data x) s ⟶
      (BordismBicat 1).evalSentence (fun _ : PUnit.{1} => circle)
        (fun x => dataHom.{1, 1, 1, 0} I.data x) s',
      c ≍ η ∧ c ▷ (BordismBicat 1).evalSentence (fun _ : PUnit.{1} => circle)
          (fun x => dataHom.{1, 1, 1, 0} I.data x) h ≍
        eqToHom q ≫ η ▷ h₀ ≫ eqToHom q'.symm := by
  obtain ⟨c, hc⟩ := exists_cell_heq (B := BordismBicat 1) (evalWord_circlesWord m)
    (sentenceSurface_heq hI m s).symm (sentenceSurface_heq hI m s').symm η
  exact ⟨c, hc, heq_whiskerRight (B := BordismBicat 1) (evalWord_circlesWord m)
    (evalWord_circlesWord n) (sentenceSurface_heq hI m s).symm
    (sentenceSurface_heq hI m s').symm hh.symm hc q q'⟩

variable (D) in
/-- The system of a choice of pieces, paragraphs of the three cylinder cells acting by their
values. -/
abbrev pieceSystem (hD₀ : D.1 ≠ 0) :=
  P.system D hD₀ (G₂ := CylinderCell.{0}) (fun c : CylinderCell _ _ => dataHom₂ I.data c.1)

/-- **Gluing commutes with the values of whiskered classes** of pieces out of the empty word. -/
abbrev GlueCommutes (hD₀ : D.1 ≠ 0) : Prop :=
  ∀ {b d : FreeMonoidalCategory PUnit.{1}} (h : BinarySentence RibbonGen₁.{0} b d)
    {s s' : BinarySentence RibbonGen₁.{0} .unit b}
    (c : (BordismBicat 1).evalSentence (fun _ : PUnit.{1} => circle)
        (fun x => dataHom.{1, 1, 1, 0} I.data x) s ⟶
      (BordismBicat 1).evalSentence (fun _ : PUnit.{1} => circle)
        (fun x => dataHom.{1, 1, 1, 0} I.data x) s')
    (X : WordColour κ.Colour (.unit : FreeMonoidalCategory PUnit.{1}))
    (z' : WordColour κ.Colour b) (Y : WordColour κ.Colour d)
    (v : colourSpace r κ (P.piece s) X z') (y : colourSpace r κ (P.piece h) z' Y),
    (P.piece (h.comp s)).value k r D (P.piece (h.comp s'))
        (κ.obj ∘ letterColour d Y) (κ.dual ∘ letterColour .unit X)
        (c ▷ (BordismBicat 1).evalSentence (fun _ : PUnit.{1} => circle)
          (fun x => dataHom.{1, 1, 1, 0} I.data x) h)
        (P.glue D hD₀ h s X z' Y v y) =
      P.glue D hD₀ h s' X z' Y
        ((P.piece s).value k r D (P.piece s') (κ.obj ∘ letterColour b z')
          (κ.dual ∘ letterColour .unit X) c v) y

set_option maxHeartbeats 400000 in
-- the spaces of the system are unfolded to those of the pieces
include hI in
/-- **Surfaces of the circles from chosen pieces**, with insertion systems of the identity
surfaces, the spaces of the pieces, the state sums of paragraphs and gluing. -/
theorem exists_sentenceSurfaces (hA : ∀ j, A₀.point j = (1 : Circle)) (hobj : ∀ i, κ.obj i = z i)
    (hD₀ : D.1 ≠ 0)
    (e : DrinfeldCenter C ≌ (V.imageObj Z TuraevViro.circleObj).carrier) [e.functor.Additive]
    [e.functor.Linear k]
    (htube : ∀ A B : C, Bijective (tubeGlue k (fun x => (z x : Center C))
      (fun x => (((z x)ᘁ : DrinfeldCenter C) : Center C)) (fun x => (evalPairing (z x)).f) A B))
    (hwhisker : GlueCommutes (D := D) P hD₀) [DecidableEq κ.Colour] :
    ∃ (U : ∀ n s, SurfaceTriangulation false (sentenceSurface hI n s) (markedPoint n))
      (ι : ∀ n (s : BinarySentence RibbonGen₁.{0} .unit (Surfaces.circlesWord n))
        (l : Fin n → κ.Colour),
        (pieceSystem D P hD₀).space s PUnit.unit (circleColour κ.Colour n l) ≃ₗ[k]
          LinearMap.range ((U n s).closure.projector k (fun j => (z (l j) : Center C))
            ⟨r.1, r.2.1⟩)),
      (∀ n s, (U n s).IsChordFree) ∧ (∀ n s s', (U n s).AgreeOnCircles (U n s')) ∧
      (∀ n s (U' : SurfaceTriangulation false (sentenceSurface hI n s) (markedPoint n)),
        U'.IsChordFree → ∃ A : InsertionSystem r D Z (𝟙 (TuraevViro.circles n)) e
          (sentenceSurface hI n) (U n) (fun (l : Fin n → κ.Colour) j => z (l j)),
          ∀ s', (A.surface s').AgreeOnCircles U') ∧
      (∀ n (s s' : BinarySentence RibbonGen₁.{0} .unit (Surfaces.circlesWord n))
        (p : Paragraph CylinderCell.{0} s s')
        (η : sentenceSurface hI n s ⟶ sentenceSurface hI n s'),
        η ≍ (BordismBicat 1).evalParagraph (fun _ => I.data.obj) (dataHom.{1, 1, 1, 0} I.data)
          (fun c : CylinderCell _ _ => dataHom₂ I.data c.1) p →
        ∀ X : TwoBordism (sentenceSurface hI n s) (sentenceSurface hI n s'),
          TwoBordism.Class.mk X = η → ∀ (K : CobordismTriangulation X (U n s) (U n s'))
            (l : Fin n → κ.Colour) v,
            K.value k (fun j => (z (l j) : Center C)) r D (ι n s l v).1 =
              (ι n s' l ((pieceSystem D P hD₀).act p _ _ v)).1) ∧
      ∀ m n (h : BinarySentence RibbonGen₁.{0} (Surfaces.circlesWord m)
          (Surfaces.circlesWord n)) (h₀ : TuraevViro.circles m ⟶ TuraevViro.circles n),
        h₀ ≍ (modelOfData.{1, 1, 1, 0} I.data hI.isAnomalyFree_data).sentence h →
        ∀ s s' (q : sentenceSurface hI n (h.comp s) = sentenceSurface hI m s ≫ h₀)
          (q' : sentenceSurface hI n (h.comp s') = sentenceSurface hI m s' ≫ h₀)
          (η : sentenceSurface hI m s ⟶ sentenceSurface hI m s') (X : TwoBordism _ _),
          TwoBordism.Class.mk X = η → ∀ (K : CobordismTriangulation X (U m s) (U m s'))
            (X' : TwoBordism _ _),
          TwoBordism.Class.mk X' = eqToHom q ≫ η ▷ h₀ ≫ eqToHom q'.symm →
          ∀ (K' : CobordismTriangulation X' (U n (h.comp s)) (U n (h.comp s')))
            (l : Fin m → κ.Colour) (l' : Fin n → κ.Colour) v w,
            K.value k (fun j => (z (l j) : Center C)) r D (ι m s l v).1 = (ι m s' l w).1 →
            ∀ y, K'.value k (fun j => (z (l' j) : Center C)) r D
                (ι n (h.comp s) l' ((pieceSystem D P hD₀).glue h s _ _ _ v y)).1 =
              (ι n (h.comp s') l' ((pieceSystem D P hD₀).glue h s' _ _ _ w y)).1 := by
  choose U ι hU hUU hfull hval using exists_sentenceSpaces D hD₀ hA hI P hobj
  refine ⟨U, ι, hU, hUU, fun n s U' _ => ?_, fun n s s' p η hη X hX K l v => ?_,
    fun m n h h₀ hh s s' q q' η X hX K X' hX' K' l l' v w hw y => ?_⟩
  · obtain ⟨T₁, mk, col, hC1, hs₁, hmk, hadj, hconn, hends⟩ := hfull n
    choose A' hA' using hends
    exact exists_identitySystem r D Z e hD₀ z htube hC1 hs₁ hmk hadj hconn (U n) A' hA' U'
  · exact hval n s s' X _ (hη.symm.trans (heq_of_eq hX.symm)) K l v
  · obtain ⟨c, hc, hc'⟩ := exists_whiskered_cell (hI := hI) h hh s s' η q q'
    have h₁ := hval m s s' X c (hc.trans (heq_of_eq hX.symm)) K l v
    obtain rfl := (ι m s' l).injective (Subtype.ext (h₁.symm.trans hw))
    have h₂ := hval n (h.comp s) (h.comp s') X'
      (c ▷ (BordismBicat 1).evalSentence (fun _ : PUnit.{1} => circle)
        (fun x => dataHom.{1, 1, 1, 0} I.data x) h)
      (hc'.trans (heq_of_eq hX'.symm)) K' l'
      (P.glue D hD₀ h s PUnit.unit (circleColour κ.Colour m l) (circleColour κ.Colour n l') v y)
    have h₃ := hwhisker h c PUnit.unit _ (circleColour κ.Colour n l') v y
    exact h₂.trans (congrArg (fun x => (ι n (h.comp s') l' x).1) h₃)

variable {M : ModularObjectData V.toSymMonBicat} {hM : M.IsAnomalyFree}
  (T : SentenceTransport Z (modelOfData.{1, 1, 1, 0} I.data hI.isAnomalyFree_data)
    (modelOfData M hM))
  {E : DrinfeldCenter C ≌ Pieces.dataCat V M} [E.functor.Additive] [E.functor.Linear k]
  {hc : ∀ g : PUnit.{1}, Pieces.IsSimpleFamily k (Pieces.dataColour V M E (fun i => (z i)ᘁ) g)}

include T in
/-- **The extended theory from chosen pieces.** -/
theorem isExtendedTheory_of_pieceChoice (hA : ∀ j, A₀.point j = (1 : Circle))
    (hobj : ∀ i, κ.obj i = z i) (hD₀ : D.1 ≠ 0)
    (φ : Pieces.WordIso (pieceSystem D P hD₀) (Pieces.linearSystem V (fun _ => Pieces.dataCat V M)
      (dataHom.{_, _, _, 0} M) (Pieces.dataColour V M E fun i => (z i)ᘁ)
      (fun c : CylinderCell _ _ => dataHom₂ M c.1) hc))
    (htube : ∀ A B : C, Bijective (tubeGlue k (fun x => (z x : Center C))
      (fun x => (((z x)ᘁ : DrinfeldCenter C) : Center C)) (fun x => (evalPairing (z x)).f) A B))
    (hwhisker : GlueCommutes (D := D) P hD₀)
    (hcircle : ∀ P : BalancedPseudomonoid (BordismBicat 1),
      (BordismBicat.monoidalCells 1).IsCirclePseudomonoid P →
        V.IsBalancedCategoryOfImage Z P (DrinfeldCenter C)
          (pivotalTwist (C := DrinfeldCenter C) PivotalCategoryB.pivotalIso
            PivotalCategoryB.pivotalIso_naturality))
    (hproj : ∀ {n : ℕ}
      {f f' : (BordismBicat 1).monoidal.tensorUnit.unit ⟶ TuraevViro.circles n}
      {W : TwoBordism f f'} {T : SurfaceTriangulation false f (markedPoint n)}
      {T' : SurfaceTriangulation false f' (markedPoint n)}
      (K : CobordismTriangulation W T T') (Y : Fin n → Center C),
      T'.closure.projector k Y ⟨r.1, r.2.1⟩ ∘ₗ K.relative.map k Y r D =
        K.relative.map k Y r D ∘ₗ T.closure.projector k Y ⟨r.1, r.2.1⟩)
    (hcylinder : ∀ {n : ℕ}
      {f : (BordismBicat 1).monoidal.tensorUnit.unit ⟶ TuraevViro.circles n}
      (T : SurfaceTriangulation false f (markedPoint n)), T.IsChordFree →
      ∃ (W : TwoBordism f f) (K : CobordismTriangulation W T T),
        TwoBordism.Class.mk W = 𝟙 f ∧ ∀ Y : Fin n → Center C,
          T.closure.projector k Y ⟨r.1, r.2.1⟩ ∘ₗ K.relative.map k Y r D =
            T.closure.projector k Y ⟨r.1, r.2.1⟩)
    (hS : (pieceSystem D P hD₀).IsCoherent) (hspan : (pieceSystem D P hD₀).IsSpanned)
    (halpha : φ.Commutes (Paragraph.ofGen (G₂ := CylinderCell.{0}) ⟨.alpha, .alpha⟩))
    (hbeta : φ.Commutes (Paragraph.ofGen (G₂ := CylinderCell.{0}) ⟨.beta, .beta⟩))
    (htheta : φ.Commutes (Paragraph.ofGen (G₂ := CylinderCell.{0}) ⟨.theta, .theta⟩)) :
    IsExtendedTheory Z C r D := by
  classical
  obtain ⟨e, _, _, he⟩ := exists_circleEquivalence (hI := hI) T E
  obtain ⟨U, ι, hU, hUU, hsys, hact, hglue⟩ :=
    exists_sentenceSurfaces (hI := hI) P z hA hobj hD₀ e htube hwhisker
  exact isExtendedTheory_of_pieceValues T z φ hD₀ hcircle hproj hcylinder he hS hspan halpha hbeta
    htheta U hU hUU hsys ι hact hglue

end ShortProofs.TuraevViroExtended

end
