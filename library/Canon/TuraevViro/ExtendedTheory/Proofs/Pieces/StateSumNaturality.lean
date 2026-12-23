/-
The naturality laws of the state-sum system of pieces.
-/
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.SquareHypothesis
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.UnitClosureUnion

/-!
# Naturality of the state-sum system

Each naturality symbol of the associator, the unitors and the braiding is inverse to a square over
two structure symbols.  So when a system of pieces carries squares, these symbols carry a vector
glued with that of the structure symbol at one end to the regrouped vector glued with that of the
structure symbol at the other.

## Main results

* `PieceChoice.act_of_carriesSquares`: a symbol inverse to a square.
* `PieceChoice.braidNat_system`: **the braiding is natural.**
* `PieceChoice.assocNat_system`: **the associator is natural.**
-/

universe w v u

open Function CategoryTheory Bicategory MonoidalCategory TensorCat BordismB DefectTQFT TuraevViro
open Oriented.CobBicat
open PreAbstractSimplicialComplex StringNet
open BordismPresentation.Surfaces (circles)
open BordismPresentation.Generation (valueBordism)
open scoped TensorProduct Manifold ContDiff

noncomputable section

namespace ShortProofs.TuraevViroExtended.Pieces

open TwoBordism (Class)

section Squares

variable {G₁ : FreeMonoidalCategory PUnit.{1} → FreeMonoidalCategory PUnit.{1} → Type}
  (m : ∀ {a b : FreeMonoidalCategory PUnit.{1}}, G₁ a b →
    ((BordismBicat 1).evalWord (fun _ : PUnit.{1} => circle) a ⟶
      (BordismBicat 1).evalWord (fun _ : PUnit.{1} => circle) b))
  {a b c a' b' c' : FreeMonoidalCategory PUnit.{1}}

omit m in
/-- Without marks a square is itself. -/
theorem whisker_refl_square {B : Type*} [Bicategory B] {X X' Y Y' : B} {f : X ⟶ Y} {j : Y ⟶ Y'}
    {i : X ⟶ X'} {g : X' ⟶ Y'} (q : CategoryStruct.comp f j ⟶ CategoryStruct.comp i g) :
    CategoryStruct.comp (Bicategory.whiskerLeft f (Iso.refl j).hom)
      (CategoryStruct.comp q (Bicategory.whiskerRight (Iso.refl i).inv g)) = q := by
  simp

/-- The inverse of the naturality of the associator is the square of the regrouping. -/
theorem inv_evalSymbol₂_assocNat (f : BinarySentence G₁ a a') (g : BinarySentence G₁ b b')
    (h : BinarySentence G₁ c c') :
    ((BordismBicat 1).evalSymbol₂ (fun _ : PUnit.{1} => circle) m (.assocNat f g h)).inv =
      symbolSquare m (.assoc a b c) (.assoc a' b' c') ((f.tensor g).tensor h)
        (f.tensor (g.tensor h))
        (sumAssocBordism (valueBordism (fun _ : PUnit.{1} => circle) m f)
          (valueBordism (fun _ : PUnit.{1} => circle) m g)
          (valueBordism (fun _ : PUnit.{1} => circle) m h))
        (isOver_sumAssocBordism _ _ _) :=
  (whisker_refl_square (B := Oriented.CobBicat 1) (squareHom
        (φ := symbolTight (fun _ : PUnit.{1} => circle) (.assoc a b c))
        (ψ := symbolTight (fun _ : PUnit.{1} => circle) (.assoc a' b' c'))
        (f := (BordismBicat 1).evalSentence (fun _ : PUnit.{1} => circle) m ((f.tensor g).tensor h))
        (g := (BordismBicat 1).evalSentence (fun _ : PUnit.{1} => circle) m (f.tensor (g.tensor h)))
        (sumAssocBordism (valueBordism (fun _ : PUnit.{1} => circle) m f)
          (valueBordism (fun _ : PUnit.{1} => circle) m g)
          (valueBordism (fun _ : PUnit.{1} => circle) m h))
        (isOver_sumAssocBordism _ _ _))).symm

/-- The inverse of the naturality of the left unitor is the square that drops the empty part. -/
theorem inv_evalSymbol₂_leftUnitNat (f : BinarySentence G₁ a b) :
    ((BordismBicat 1).evalSymbol₂ (fun _ : PUnit.{1} => circle) m (.leftUnitNat f)).inv =
      symbolSquare m (.leftUnitor a) (.leftUnitor b) ((BinarySentence.id .unit).tensor f) f
        (emptyHomSum ((BordismBicat 1).evalSentence (fun _ : PUnit.{1} => circle) m f))
        (isOver_emptyHomSum _) :=
  (whisker_refl_square (B := Oriented.CobBicat 1) (squareHom
        (φ := symbolTight (fun _ : PUnit.{1} => circle) (.leftUnitor a))
        (ψ := symbolTight (fun _ : PUnit.{1} => circle) (.leftUnitor b))
        (f := (BordismBicat 1).evalSentence (fun _ : PUnit.{1} => circle) m
          ((BinarySentence.id .unit).tensor f))
        (g := (BordismBicat 1).evalSentence (fun _ : PUnit.{1} => circle) m f)
        (emptyHomSum ((BordismBicat 1).evalSentence (fun _ : PUnit.{1} => circle) m f))
        (isOver_emptyHomSum _))).symm

/-- The inverse of the naturality of the right unitor is the square that adds the empty part. -/
theorem inv_evalSymbol₂_rightUnitNat (f : BinarySentence G₁ a b) :
    ((BordismBicat 1).evalSymbol₂ (fun _ : PUnit.{1} => circle) m (.rightUnitNat f)).inv =
      symbolSquare m (.rightUnitor a) (.rightUnitor b) f (f.tensor (BinarySentence.id .unit))
        (homSumEmpty (X := (BordismBicat 1).evalWord (fun _ : PUnit.{1} => circle) a)
          (Y := (BordismBicat 1).evalWord (fun _ : PUnit.{1} => circle) b)
          (valueBordism (fun _ : PUnit.{1} => circle) m f)).symm
        (isCellMap_symm (isOver_homSumEmpty _)) :=
  (whisker_refl_square (B := Oriented.CobBicat 1) (squareHom
        (φ := symbolTight (fun _ : PUnit.{1} => circle) (.rightUnitor a))
        (ψ := symbolTight (fun _ : PUnit.{1} => circle) (.rightUnitor b))
        (f := (BordismBicat 1).evalSentence (fun _ : PUnit.{1} => circle) m f)
        (g := (BordismBicat 1).evalSentence (fun _ : PUnit.{1} => circle) m
          (f.tensor (BinarySentence.id .unit)))
        (homSumEmpty (X := (BordismBicat 1).evalWord (fun _ : PUnit.{1} => circle) a)
          (Y := (BordismBicat 1).evalWord (fun _ : PUnit.{1} => circle) b)
          (valueBordism (fun _ : PUnit.{1} => circle) m f)).symm
        (isCellMap_symm (isOver_homSumEmpty _)))).symm

/-- The inverse of the naturality of the braiding is the square of the exchange. -/
theorem inv_evalSymbol₂_braidNat (f : BinarySentence G₁ a a') (g : BinarySentence G₁ b b') :
    ((BordismBicat 1).evalSymbol₂ (fun _ : PUnit.{1} => circle) m (.braidNat f g)).inv =
      symbolSquare m (.braid a b) (.braid a' b') (f.tensor g) (g.tensor f)
        (sumCommBordism (valueBordism (fun _ : PUnit.{1} => circle) m f)
          (valueBordism (fun _ : PUnit.{1} => circle) m g)) (isOver_sumCommBordism _ _) :=
  (whisker_refl_square (B := Oriented.CobBicat 1) (squareHom
        (φ := symbolTight (fun _ : PUnit.{1} => circle) (.braid a b))
        (ψ := symbolTight (fun _ : PUnit.{1} => circle) (.braid a' b'))
        (f := (BordismBicat 1).evalSentence (fun _ : PUnit.{1} => circle) m (f.tensor g))
        (g := (BordismBicat 1).evalSentence (fun _ : PUnit.{1} => circle) m (g.tensor f))
        (sumCommBordism (valueBordism (fun _ : PUnit.{1} => circle) m f)
          (valueBordism (fun _ : PUnit.{1} => circle) m g)) (isOver_sumCommBordism _ _))).symm

end Squares

attribute [local instance] TensorCat.centerPreadditive TensorCat.centerLinear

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
  (P : PieceChoice A₀ m r κ) (hD₀ : D.1 ≠ 0) {a b c a' b' c' : FreeMonoidalCategory PUnit.{1}}

namespace Piece

section Moved

variable {M N M₁ N₁ : BordismB.ClosedOrientedManifold 1} {A : MarkedCurve M} {B : MarkedCurve N}
  {A₁ : MarkedCurve M₁} {B₁ : MarkedCurve N₁} {f : BordismB M N} {f₁ : BordismB M₁ N₁}
  {P : Piece A B f} {P₁ : Piece A₁ B₁ f₁}

/-- Moving commutes with equalities of colours. -/
theorem moveVector_rangeCast
    (r : {r : TensorCat.SimpleClass C → k //
      ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out})
    {σ : Fin P.surface.triangulation.numVertices ≃ Fin P₁.surface.triangulation.numVertices}
    {ea : A.Letter ≃ A₁.Letter} {eb : B.Letter ≃ B₁.Letter}
    (R : IsRelabelling P.surface.closure P₁.surface.closure σ (eb.sumCongr ea))
    {Y₀ Y₀' : B.Letter → Center C} {X₀ X₀' : A.Letter → Center C}
    {Y Y' : B₁.Letter → Center C} {X X' : A₁.Letter → Center C} (hY₀ : Y₀ = Y₀') (hX₀ : X₀ = X₀')
    (hY₁ : Y = Y') (hX₁ : X = X') (hY : Y₀ = Y ∘ eb) (hX : X₀ = X ∘ ea) (hY' : Y₀' = Y' ∘ eb)
    (hX' : X₀' = X' ∘ ea) {x : P.space k r Y₀ X₀} {y : P₁.space k r Y X}
    (h : moveVector k r R hY hX x = y) :
    moveVector k r R hY' hX' (rangeCast k P.surface.closure r (congrArg₂ Sum.elim hY₀ hX₀) x) =
      rangeCast k P₁.surface.closure r (congrArg₂ Sum.elim hY₁ hX₁) y := by
  subst hY₀ hX₀ hY₁ hX₁ h
  exact (congrArg (moveVector k r R hY hX) (Subtype.ext rfl)).trans (Subtype.ext rfl)

end Moved

/-- Reading at the same colours is the identity. -/
theorem rangeCast_rfl
    (r : {r : TensorCat.SimpleClass C → k //
      ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out})
    {n : ℕ} {ι : Type} {K : PreAbstractSimplicialComplex (Fin n)}
    {O : Set (Fin 3 → Fin n)} {v : ι → Fin n} (S : DiscClosure K O v) {Z : ι → Center C}
    (x : LinearMap.range (S.projector k Z r)) : rangeCast k S r rfl x = x :=
  Subtype.ext rfl

variable {M N M' N' M'' N'' : BordismB.ClosedOrientedManifold 1} {A : MarkedCurve M}
  {B : MarkedCurve N} {A' : MarkedCurve M'} {B' : MarkedCurve N'} {A'' : MarkedCurve M''}
  {B'' : MarkedCurve N''} {f : BordismB M N} {f' : BordismB M' N'} {f'' : BordismB M'' N''}
  {P : Piece A B f} {Q : Piece A' B' f'} {R : Piece A'' B'' f''}
  {U : Piece (A.sum A') (B.sum B') (f.sum f')}
  {i₁ : Fin P.surface.triangulation.numVertices → Fin U.surface.triangulation.numVertices}
  {i₂ : Fin Q.surface.triangulation.numVertices → Fin U.surface.triangulation.numVertices}
  {V : Piece ((A.sum A').sum A'') ((B.sum B').sum B'') ((f.sum f').sum f'')}
  {c₁ : Fin U.surface.triangulation.numVertices → Fin V.surface.triangulation.numVertices}
  {c₂ : Fin R.surface.triangulation.numVertices → Fin V.surface.triangulation.numVertices}
  {U' : Piece (A'.sum A'') (B'.sum B'') (f'.sum f'')}
  {b₂ : Fin Q.surface.triangulation.numVertices → Fin U'.surface.triangulation.numVertices}
  {b₃ : Fin R.surface.triangulation.numVertices → Fin U'.surface.triangulation.numVertices}
  {V' : Piece (A.sum (A'.sum A'')) (B.sum (B'.sum B'')) (f.sum (f'.sum f''))}
  {d₁ : Fin P.surface.triangulation.numVertices → Fin V'.surface.triangulation.numVertices}
  {d₅ : Fin U'.surface.triangulation.numVertices → Fin V'.surface.triangulation.numVertices}

set_option maxHeartbeats 800000 in
-- the colours of the letters of the four unions are compared through the regrouping
/-- The union of three pieces moves along the regrouping, read at equal colours. -/
theorem IsUnion.exists_assoc_moveVector_rangeCast
    (r : {r : TensorCat.SimpleClass C → k //
      ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out})
    (hr : ∀ i, r.1 (SimpleClass.dual k i) = r.1 i)
    (hU : IsUnion U P Q i₁ i₂) (hV : IsUnion V U R c₁ c₂) (hU' : IsUnion U' Q R b₂ b₃)
    (hV' : IsUnion V' P U' d₁ d₅) :
    ∃ (σ : Fin V.surface.triangulation.numVertices ≃ Fin V'.surface.triangulation.numVertices)
      (S : IsRelabelling V.surface.closure V'.surface.closure σ
        ((Equiv.sumAssoc B.Letter B'.Letter B''.Letter).sumCongr
          (Equiv.sumAssoc A.Letter A'.Letter A''.Letter))),
      (∀ s, s.image σ ∈ V'.surface.triangulation.faces ↔ s ∈ V.surface.triangulation.faces) ∧
      (∀ (z : V.surface.triangulation.complex.stdRealization)
        (z' : V'.surface.triangulation.complex.stdRealization),
        (∀ u, (z' : Fin V'.surface.triangulation.numVertices → ℝ) (σ u) =
          (z : Fin V.surface.triangulation.numVertices → ℝ) u) →
        V'.surface.triangulation.toHomeomorph z' =
          Equiv.sumAssoc f.carrier f'.carrier f''.carrier
            (V.surface.triangulation.toHomeomorph z)) ∧
      (∀ j, ∀ d ∈ walk V.surface.closure.toMap (V.surface.closure.base.1 (Sum.inr j)),
        (d.1.2 < d.1.1 ↔ σ d.1.2 < σ d.1.1)) ∧
      ∀ {Y : B.Letter → Center C} {Y' : B'.Letter → Center C} {Y'' : B''.Letter → Center C}
        {X : A.Letter → Center C} {X' : A'.Letter → Center C} {X'' : A''.Letter → Center C}
        {Y₁ : (B.sum B').Letter → Center C} {X₁ : (A.sum A').Letter → Center C}
        {Y₂ : (B'.sum B'').Letter → Center C} {X₂ : (A'.sum A'').Letter → Center C}
        {Y₃ : ((B.sum B').sum B'').Letter → Center C} {X₃ : ((A.sum A').sum A'').Letter → Center C}
        {Y₄ : (B.sum (B'.sum B'')).Letter → Center C} {X₄ : (A.sum (A'.sum A'')).Letter → Center C}
        (hY₁ : Sum.elim Y Y' = Y₁) (hX₁ : Sum.elim X X' = X₁) (hY₂ : Sum.elim Y' Y'' = Y₂)
        (hX₂ : Sum.elim X' X'' = X₂) (hY₃ : Sum.elim Y₁ Y'' = Y₃) (hX₃ : Sum.elim X₁ X'' = X₃)
        (hY₄ : Sum.elim Y Y₂ = Y₄) (hX₄ : Sum.elim X X₂ = X₄)
        (hY : Y₃ = Y₄ ∘ Equiv.sumAssoc B.Letter B'.Letter B''.Letter)
        (hX : X₃ = X₄ ∘ Equiv.sumAssoc A.Letter A'.Letter A''.Letter)
        (x : P.space k r Y X) (y : Q.space k r Y' X') (z : R.space k r Y'' X''),
        moveVector k r S hY hX (rangeCast k V.surface.closure r (congrArg₂ Sum.elim hY₃ hX₃)
            (hV.unionEquiv k r Y₁ Y'' X₁ X'' (rangeCast k U.surface.closure r
              (congrArg₂ Sum.elim hY₁ hX₁) (hU.unionEquiv k r Y Y' X X' (x ⊗ₜ y)) ⊗ₜ z))) =
          rangeCast k V'.surface.closure r (congrArg₂ Sum.elim hY₄ hX₄)
            (hV'.unionEquiv k r Y Y₂ X X₂ (x ⊗ₜ rangeCast k U'.surface.closure r
              (congrArg₂ Sum.elim hY₂ hX₂) (hU'.unionEquiv k r Y' Y'' X' X'' (y ⊗ₜ z)))) := by
  obtain ⟨σ, S, h₁, h₂, h₃, h⟩ := exists_assoc_moveVector k r hr hU hV hU' hV'
  refine ⟨σ, S, h₁, h₂, h₃, ?_⟩
  intro Y Y' Y'' X X' X'' Y₁ X₁ Y₂ X₂ Y₃ X₃ Y₄ X₄ hY₁ hX₁ hY₂ hX₂ hY₃ hX₃ hY₄ hX₄ hY hX x y z
  subst hY₁ hX₁ hY₂ hX₂
  subst hY₃ hX₃ hY₄ hX₄
  refine Eq.trans (DFunLike.congr rfl ?_) ((h hY hX x y z).trans ?_)
  · exact (rangeCast_rfl r _ _).trans (congrArg (fun w => hV.unionEquiv k r _ _ _ _ (w ⊗ₜ z))
      (rangeCast_rfl r _ _))
  · exact ((rangeCast_rfl r _ _).trans (congrArg (fun w => hV'.unionEquiv k r _ _ _ _ (x ⊗ₜ w))
      (rangeCast_rfl r _ _))).symm

end Piece

namespace PieceChoice

include ht in
set_option maxRecDepth 4096 in
/-- **A symbol inverse to a square** carries a vector glued with that of the incoming structure
symbol to the vector it is moved from, glued with that of the outgoing one. -/
theorem act_of_carriesSquares (hsq : P.CarriesSquares D hD₀)
    (x : BinaryWord₁.Symbol PUnit.{1} a a') (y : BinaryWord₁.Symbol PUnit.{1} b b')
    (s : BinarySentence G₁ a b) (s' : BinarySentence G₁ a' b')
    (z : BinaryWord₂.Symbol G₁ (s'.comp (BinarySentence.word (.sym x)))
      ((BinarySentence.word (.sym y)).comp s))
    (e : CoreDiffeo ((BordismBicat 1).evalSentence (fun _ : PUnit.{1} => circle) m s)
      ((BordismBicat 1).evalSentence (fun _ : PUnit.{1} => circle) m s'))
    (he : BordismB.IsOver (symbolTight (fun _ : PUnit.{1} => circle) x).1
      (symbolTight (fun _ : PUnit.{1} => circle) y).1 e)
    (hz : ((BordismBicat 1).evalSymbol₂ (fun _ : PUnit.{1} => circle) m z).inv =
      symbolSquare m x y s s' e he)
    (hin : ∀ t p, e (BordismB.inCollar (valueBordism (fun _ : PUnit.{1} => circle) m s) (t, p)) =
      BordismB.inCollar (valueBordism (fun _ : PUnit.{1} => circle) m s')
        (t, (symbolTight (fun _ : PUnit.{1} => circle) x).1 p))
    {U : SentencePiece A₀ m s} {V : SentencePiece A₀ m s'}
    {σ : Fin U.surface.triangulation.numVertices ≃ Fin V.surface.triangulation.numVertices}
    {ea : (wordCurve A₀ a).Letter ≃ (wordCurve A₀ a').Letter}
    {eb : (wordCurve A₀ b).Letter ≃ (wordCurve A₀ b').Letter}
    (ha : ea = (symbolCorrespondence x).letters) (hb : eb = (symbolCorrespondence y).letters)
    (R : IsRelabelling U.surface.closure V.surface.closure σ (eb.sumCongr ea))
    (hfaces : ∀ s, s.image σ ∈ V.surface.triangulation.faces ↔ s ∈ U.surface.triangulation.faces)
    (hpt : ∀ (z : U.surface.triangulation.complex.stdRealization)
      (z' : V.surface.triangulation.complex.stdRealization),
      (∀ u, (z' : Fin V.surface.triangulation.numVertices → ℝ) (σ u) =
        (z : Fin U.surface.triangulation.numVertices → ℝ) u) →
      V.surface.triangulation.toHomeomorph z' = e (U.surface.triangulation.toHomeomorph z))
    (hdisc : ∀ j, ∀ d ∈ walk U.surface.closure.toMap (U.surface.closure.base.1 (Sum.inr j)),
      (d.1.2 < d.1.1 ↔ σ d.1.2 < σ d.1.1))
    {X : WordColour κ.Colour a} {X' : WordColour κ.Colour a'} {Y : WordColour κ.Colour b}
    {Y' : WordColour κ.Colour b'} {p : colourSpace r κ (P.piece (.word (.sym x))) X X'}
    {q : colourSpace r κ (P.piece (.word (.sym y))) Y Y'}
    (hp : (⟨symbolPerm x X, P.symVec x X⟩ :
      Σ Z, colourSpace r κ (P.piece (.word (.sym x))) X Z) = ⟨X', p⟩)
    (hq : (⟨symbolPerm y Y, P.symVec y Y⟩ :
      Σ Z, colourSpace r κ (P.piece (.word (.sym y))) Y Z) = ⟨Y', q⟩)
    (hX : κ.dual ∘ letterColour a X = (κ.dual ∘ letterColour a' X') ∘ ea)
    (hY : κ.obj ∘ letterColour b Y = (κ.obj ∘ letterColour b' Y') ∘ eb)
    {u : colourSpace r κ U X Y} {u' : colourSpace r κ V X' Y'}
    (hu : Piece.moveVector k ⟨r.1, r.2.1⟩ R hY hX u = u')
    {v : colourSpace r κ (P.piece s) X Y} {w : colourSpace r κ (P.piece s') X' Y'}
    (hv : U.value k r D (P.piece s) (κ.obj ∘ letterColour b Y) (κ.dual ∘ letterColour a X)
      (Class.ofDiffeo (CollarDiffeo.refl _)) u = v)
    (hw : V.value k r D (P.piece s') (κ.obj ∘ letterColour b' Y') (κ.dual ∘ letterColour a' X')
      (Class.ofDiffeo (CollarDiffeo.refl _)) u' = w) :
    (P.system D hD₀ t₂).act (.ofSym z) X Y'
        ((P.system D hD₀ t₂).glue s' (.word (.sym x)) X X' Y' p w) =
      (P.system D hD₀ t₂).glue (.word (.sym y)) s X Y Y' v q := by
  cases hp
  cases hq
  subst ha hb hu hv hw
  refine (congrArg ((P.system D hD₀ t₂).act (.ofSym z) X (symbolPerm y Y))
    ((hsq x y s s' e he hin U V σ R hfaces hpt hdisc X Y u).symm.trans
      (congrArg (fun c => (P.piece ((BinarySentence.word (.sym y)).comp s)).value k r D
          (P.piece (s'.comp (BinarySentence.word (.sym x))))
          (κ.obj ∘ letterColour b' (symbolPerm y Y)) (κ.dual ∘ letterColour a X) c _)
        hz.symm))).trans ?_
  exact P.act_ofSym_ofSymInv D t₂ ht hD₀ z X (symbolPerm y Y) _

omit [Unique A₀.Letter] in
/-- The union of two vectors, read on the piece of the tensor product. -/
theorem unionEquiv_tmul (f : BinarySentence G₁ a b) (g : BinarySentence G₁ a' b')
    (X : WordColour κ.Colour a) (Y : WordColour κ.Colour b) (X' : WordColour κ.Colour a')
    (Y' : WordColour κ.Colour b') (v : colourSpace r κ (P.piece f) X Y)
    (w : colourSpace r κ (P.piece g) X' Y') :
    P.unionEquiv D hD₀ f g X Y X' Y' (v ⊗ₜ w) =
      (P.united f g).value k r D (P.piece (f.tensor g))
        (κ.obj ∘ letterColour (b.tensor b') (Y, Y')) (κ.dual ∘ letterColour (a.tensor a') (X, X'))
        (Class.ofDiffeo (CollarDiffeo.refl _))
        (Piece.rangeCast k (P.united f g).surface.closure ⟨r.1, r.2.1⟩
          (congrArg₂ Sum.elim (comp_letterColour_tensor κ.obj Y Y')
            (comp_letterColour_tensor κ.dual X X'))
          ((P.isUnion f g).unionEquiv k ⟨r.1, r.2.1⟩ _ _ _ _ (v ⊗ₜ w))) :=
  Piece.coe_valueEquiv k r D _ _ _ _ hD₀ _ _

include ht in
set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
-- the pieces of the tensor products are compared with unions through their carriers
/-- **The braiding is natural.** -/
theorem braidNat_system (hsq : P.CarriesSquares D hD₀) (f : BinarySentence G₁ a a')
    (g : BinarySentence G₁ b b') (X : WordColour κ.Colour a) (X' : WordColour κ.Colour a')
    (Y : WordColour κ.Colour b) (Y' : WordColour κ.Colour b')
    (v : (P.system D hD₀ t₂).space f X X') (w : (P.system D hD₀ t₂).space g Y Y') :
    (P.system D hD₀ t₂).act (.ofSym (.braidNat f g)) (X, Y) (Y', X')
        ((P.system D hD₀ t₂).glue (g.tensor f) (.word (.sym (.braid a b))) (X, Y) (Y, X) (Y', X')
          ((P.system D hD₀ t₂).symVec (.braid a b) (X, Y))
          ((P.system D hD₀ t₂).union g f Y Y' X X' w v)) =
      (P.system D hD₀ t₂).glue (.word (.sym (.braid a' b'))) (f.tensor g) (X, Y) (X', Y') (Y', X')
        ((P.system D hD₀ t₂).union f g X X' Y Y' v w)
        ((P.system D hD₀ t₂).symVec (.braid a' b') (X', Y')) := by
  have h := Piece.IsUnion.exists_comm_moveVector k ⟨r.1, r.2.1⟩ r.2.2.1 (P.isUnion f g)
    (P.isUnion g f)
  refine h.elim fun σ h => h.elim fun R h => ?_
  have hm := @h.2.2.2 (κ.obj ∘ letterColour a' X') (κ.obj ∘ letterColour b' Y')
    (κ.dual ∘ letterColour a X) (κ.dual ∘ letterColour b Y)
    (funext fun j => by rcases j with j | j <;> rfl)
    (funext fun j => by rcases j with j | j <;> rfl) v w
  have hX : κ.dual ∘ letterColour (A₀ := A₀) (a.tensor b) (X, Y) =
      (κ.dual ∘ letterColour (b.tensor a) (Y, X)) ∘ Equiv.sumComm _ _ :=
    funext fun j => by rcases j with j | j <;> rfl
  have hY : κ.obj ∘ letterColour (A₀ := A₀) (a'.tensor b') (X', Y') =
      (κ.obj ∘ letterColour (b'.tensor a') (Y', X')) ∘ Equiv.sumComm _ _ :=
    funext fun j => by rcases j with j | j <;> rfl
  have hc := Piece.moveVector_rangeCast ⟨r.1, r.2.1⟩ R (comp_letterColour_tensor κ.obj X' Y')
    (comp_letterColour_tensor κ.dual X Y) (comp_letterColour_tensor κ.obj Y' X')
    (comp_letterColour_tensor κ.dual Y X) _ _ hY hX hm
  refine P.act_of_carriesSquares D t₂ ht hD₀ hsq (.braid a b) (.braid a' b') (f.tensor g)
    (g.tensor f) (.braidNat f g) (sumCommBordism (valueBordism (fun _ : PUnit.{1} => circle) m f)
      (valueBordism (fun _ : PUnit.{1} => circle) m g)) (isOver_sumCommBordism _ _)
    (inv_evalSymbol₂_braidNat m f g) (fun _ p => by rcases p with p | p <;> rfl)
    (U := P.united f g) (V := P.united g f) (σ := σ) (ea := Equiv.sumComm _ _)
    (eb := Equiv.sumComm _ _) (X := (X, Y)) (X' := (Y, X)) (Y := (X', Y')) (Y' := (Y', X'))
    (p := P.symVec (.braid a b) (X, Y)) (q := P.symVec (.braid a' b') (X', Y'))
    (u := Piece.rangeCast k (P.united f g).surface.closure ⟨r.1, r.2.1⟩
        (congrArg₂ Sum.elim (comp_letterColour_tensor κ.obj X' Y')
          (comp_letterColour_tensor κ.dual X Y))
        ((P.isUnion f g).unionEquiv k ⟨r.1, r.2.1⟩ _ _ _ _ (v ⊗ₜ w)))
    (u' := Piece.rangeCast k (P.united g f).surface.closure ⟨r.1, r.2.1⟩
        (congrArg₂ Sum.elim (comp_letterColour_tensor κ.obj Y' X')
          (comp_letterColour_tensor κ.dual Y X))
        ((P.isUnion g f).unionEquiv k ⟨r.1, r.2.1⟩ _ _ _ _ (w ⊗ₜ v)))
    rfl rfl R h.1 h.2.1 h.2.2.1 rfl rfl hX hY ?_ ?_ ?_
  · refine Eq.trans ?_ (Eq.trans hc ?_)
    · exact DFunLike.congr rfl (DFunLike.congr rfl (by rfl))
    · exact DFunLike.congr rfl (by rfl)
  · exact (P.unionEquiv_tmul D hD₀ f g X X' Y Y' v w).symm
  · exact (P.unionEquiv_tmul D hD₀ g f Y Y' X X' w v).symm

omit [Unique A₀.Letter] in
/-- A union of any pieces of two values, read on the piece of the tensor product. -/
theorem value_union (f : BinarySentence G₁ a b) (g : BinarySentence G₁ a' b')
    {P₀ : SentencePiece A₀ m f} {Q₀ : SentencePiece A₀ m g} {W : SentencePiece A₀ m (f.tensor g)}
    {i₁ : Fin P₀.surface.triangulation.numVertices → Fin W.surface.triangulation.numVertices}
    {i₂ : Fin Q₀.surface.triangulation.numVertices → Fin W.surface.triangulation.numVertices}
    (h : Piece.IsUnion (f := valueBordism (fun _ : PUnit.{1} => circle) m f)
      (f' := valueBordism (fun _ : PUnit.{1} => circle) m g) W P₀ Q₀ i₁ i₂)
    {X : WordColour κ.Colour a} {Y : WordColour κ.Colour b} {X' : WordColour κ.Colour a'}
    {Y' : WordColour κ.Colour b'} {v₀ : colourSpace r κ P₀ X Y} {w₀ : colourSpace r κ Q₀ X' Y'}
    {v : colourSpace r κ (P.piece f) X Y} {w : colourSpace r κ (P.piece g) X' Y'}
    (hv : P₀.value k r D (P.piece f) (κ.obj ∘ letterColour b Y) (κ.dual ∘ letterColour a X)
      (Class.ofDiffeo (CollarDiffeo.refl _)) v₀ = v)
    (hw : Q₀.value k r D (P.piece g) (κ.obj ∘ letterColour b' Y') (κ.dual ∘ letterColour a' X')
      (Class.ofDiffeo (CollarDiffeo.refl _)) w₀ = w) :
    W.value k r D (P.piece (f.tensor g)) (κ.obj ∘ letterColour (b.tensor b') (Y, Y'))
        (κ.dual ∘ letterColour (a.tensor a') (X, X')) (Class.ofDiffeo (CollarDiffeo.refl _))
        (Piece.rangeCast k W.surface.closure ⟨r.1, r.2.1⟩
          (congrArg₂ Sum.elim (comp_letterColour_tensor κ.obj Y Y')
            (comp_letterColour_tensor κ.dual X X'))
          (h.unionEquiv k ⟨r.1, r.2.1⟩ _ _ _ _ (v₀ ⊗ₜ w₀))) =
      P.unionEquiv D hD₀ f g X Y X' Y' (v ⊗ₜ w) := by
  subst hv hw
  refine Eq.trans ?_ (P.unionEquiv_value D hD₀ f g h (CollarDiffeo.refl _) (CollarDiffeo.refl _)
    X Y X' Y' v₀ w₀).symm
  have hc : Class.ofDiffeo (CollarDiffeo.refl (valueBordism (fun _ : PUnit.{1} => circle) m
      (f.tensor g))) = Class.ofDiffeo (CollarDiffeo.sum
        (CollarDiffeo.refl (valueBordism (fun _ : PUnit.{1} => circle) m f))
        (CollarDiffeo.refl (valueBordism (fun _ : PUnit.{1} => circle) m g))) :=
    congrArg Class.ofDiffeo (CollarDiffeo.ext fun z => by rcases z with z | z <;> rfl)
  refine DFunLike.congr (congrArg (W.value k r D (P.piece (f.tensor g)) _ _) hc) ?_
  exact DFunLike.congr rfl (by rfl)

include ht in
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
-- the pieces of the tensor products are compared with unions through their carriers
/-- **The associator is natural.** -/
theorem assocNat_system (hsq : P.CarriesSquares D hD₀) (f : BinarySentence G₁ a a')
    (g : BinarySentence G₁ b b') (h : BinarySentence G₁ c c') (X : WordColour κ.Colour a)
    (X' : WordColour κ.Colour a') (Y : WordColour κ.Colour b) (Y' : WordColour κ.Colour b')
    (Z : WordColour κ.Colour c) (Z' : WordColour κ.Colour c')
    (u : (P.system D hD₀ t₂).space f X X') (v : (P.system D hD₀ t₂).space g Y Y')
    (w : (P.system D hD₀ t₂).space h Z Z') :
    (P.system D hD₀ t₂).act (.ofSym (.assocNat f g h)) ((X, Y), Z) (X', Y', Z')
        ((P.system D hD₀ t₂).glue (f.tensor (g.tensor h)) (.word (.sym (.assoc a b c)))
          ((X, Y), Z) (X, Y, Z) (X', Y', Z')
          ((P.system D hD₀ t₂).symVec (.assoc a b c) ((X, Y), Z))
          ((P.system D hD₀ t₂).union f (g.tensor h) X X' (Y, Z) (Y', Z') u
            ((P.system D hD₀ t₂).union g h Y Y' Z Z' v w))) =
      (P.system D hD₀ t₂).glue (.word (.sym (.assoc a' b' c'))) ((f.tensor g).tensor h)
        ((X, Y), Z) ((X', Y'), Z') (X', Y', Z')
        ((P.system D hD₀ t₂).union (f.tensor g) h (X, Y) (X', Y') Z Z'
          ((P.system D hD₀ t₂).union f g X X' Y Y' u v) w)
        ((P.system D hD₀ t₂).symVec (.assoc a' b' c') ((X', Y'), Z')) := by
  have hV := Piece.exists_isUnion
    (f := BordismB.sum (valueBordism (fun _ : PUnit.{1} => circle) m f)
      (valueBordism (fun _ : PUnit.{1} => circle) m g))
    (f' := valueBordism (fun _ : PUnit.{1} => circle) m h) (P.united f g) (P.piece h)
  have hV' := Piece.exists_isUnion (f := valueBordism (fun _ : PUnit.{1} => circle) m f)
    (f' := BordismB.sum (valueBordism (fun _ : PUnit.{1} => circle) m g)
      (valueBordism (fun _ : PUnit.{1} => circle) m h)) (P.piece f) (P.united g h)
  refine hV.elim fun V hV => hV.elim fun c₁ hV => hV.elim fun c₂ hV => ?_
  refine hV'.elim fun V' hV' => hV'.elim fun d₁ hV' => hV'.elim fun d₅ hV' => ?_
  have h₀ := Piece.IsUnion.exists_assoc_moveVector_rangeCast ⟨r.1, r.2.1⟩ r.2.2.1 (P.isUnion f g)
    hV (P.isUnion g h) hV'
  refine h₀.elim fun σ h₀ => h₀.elim fun R h₀ => ?_
  have hX : κ.dual ∘ letterColour (A₀ := A₀) ((a.tensor b).tensor c) ((X, Y), Z) =
      (κ.dual ∘ letterColour (a.tensor (b.tensor c)) (X, Y, Z)) ∘ Equiv.sumAssoc _ _ _ :=
    funext fun j => by rcases j with (j | j) | j <;> rfl
  have hY : κ.obj ∘ letterColour (A₀ := A₀) ((a'.tensor b').tensor c') ((X', Y'), Z') =
      (κ.obj ∘ letterColour (a'.tensor (b'.tensor c')) (X', Y', Z')) ∘ Equiv.sumAssoc _ _ _ :=
    funext fun j => by rcases j with (j | j) | j <;> rfl
  have hc := h₀.2.2.2 (comp_letterColour_tensor κ.obj X' Y')
    (comp_letterColour_tensor κ.dual X Y) (comp_letterColour_tensor κ.obj Y' Z')
    (comp_letterColour_tensor κ.dual Y Z)
    (comp_letterColour_tensor κ.obj (a := a'.tensor b') (b := c') (X', Y') Z')
    (comp_letterColour_tensor κ.dual (a := a.tensor b) (b := c) (X, Y) Z)
    (comp_letterColour_tensor κ.obj (a := a') (b := b'.tensor c') X' (Y', Z'))
    (comp_letterColour_tensor κ.dual (a := a) (b := b.tensor c) X (Y, Z)) hY hX u v w
  refine P.act_of_carriesSquares D t₂ ht hD₀ hsq (.assoc a b c) (.assoc a' b' c')
    ((f.tensor g).tensor h) (f.tensor (g.tensor h)) (.assocNat f g h)
    (sumAssocBordism (valueBordism (fun _ : PUnit.{1} => circle) m f)
      (valueBordism (fun _ : PUnit.{1} => circle) m g)
      (valueBordism (fun _ : PUnit.{1} => circle) m h)) (isOver_sumAssocBordism _ _ _)
    (inv_evalSymbol₂_assocNat m f g h) (fun _ p => by rcases p with (p | p) | p <;> rfl)
    (U := V) (V := V') (σ := σ) (ea := Equiv.sumAssoc _ _ _)
    (eb := Equiv.sumAssoc _ _ _) (X := ((X, Y), Z)) (X' := (X, Y, Z)) (Y := ((X', Y'), Z'))
    (Y' := (X', Y', Z'))
    (p := P.symVec (.assoc a b c) ((X, Y), Z)) (q := P.symVec (.assoc a' b' c') ((X', Y'), Z'))
    (u := Piece.rangeCast k V.surface.closure ⟨r.1, r.2.1⟩
        (congrArg₂ Sum.elim
          (comp_letterColour_tensor κ.obj (a := a'.tensor b') (b := c') (X', Y') Z')
          (comp_letterColour_tensor κ.dual (a := a.tensor b) (b := c) (X, Y) Z))
        (hV.unionEquiv k ⟨r.1, r.2.1⟩ _ _ _ _ (Piece.rangeCast k (P.united f g).surface.closure
          ⟨r.1, r.2.1⟩ (congrArg₂ Sum.elim (comp_letterColour_tensor κ.obj X' Y')
            (comp_letterColour_tensor κ.dual X Y))
          ((P.isUnion f g).unionEquiv k ⟨r.1, r.2.1⟩ _ _ _ _ (u ⊗ₜ v)) ⊗ₜ w)))
    (u' := Piece.rangeCast k V'.surface.closure ⟨r.1, r.2.1⟩
        (congrArg₂ Sum.elim
          (comp_letterColour_tensor κ.obj (a := a') (b := b'.tensor c') X' (Y', Z'))
          (comp_letterColour_tensor κ.dual (a := a) (b := b.tensor c) X (Y, Z)))
        (hV'.unionEquiv k ⟨r.1, r.2.1⟩ _ _ _ _ (u ⊗ₜ
          Piece.rangeCast k (P.united g h).surface.closure
            ⟨r.1, r.2.1⟩ (congrArg₂ Sum.elim (comp_letterColour_tensor κ.obj Y' Z')
              (comp_letterColour_tensor κ.dual Y Z))
            ((P.isUnion g h).unionEquiv k ⟨r.1, r.2.1⟩ _ _ _ _ (v ⊗ₜ w)))))
    rfl rfl R h₀.1 h₀.2.1 h₀.2.2.1 rfl rfl hX hY ?_ ?_ ?_
  · refine Eq.trans ?_ (Eq.trans hc ?_)
    · exact DFunLike.congr rfl (DFunLike.congr rfl (by rfl))
    · exact DFunLike.congr rfl (by rfl)
  · exact P.value_union D hD₀ (f.tensor g) h hV (P.unionEquiv_tmul D hD₀ f g X X' Y Y' u v).symm
      (Piece.value_ofDiffeo_refl D hD₀ (P.piece h) Z Z' w)
  · exact P.value_union D hD₀ f (g.tensor h) hV'
      (Piece.value_ofDiffeo_refl D hD₀ (P.piece f) X X' u)
      (P.unionEquiv_tmul D hD₀ g h Y Y' Z Z' v w).symm

end PieceChoice

end ShortProofs.TuraevViroExtended.Pieces

end
