/-
The gluing of a choice of pieces read on other glued pieces.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Reposition.Proofs.TreeModel
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.GluedIdentity
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.StateSumSystem
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.UnionValue

/-!
# Glued vectors on other pieces

The pieces of a choice may be replaced by any others of the same bordisms, such as pieces cut
through arcs: a union of vectors goes to the union of their values on these, and a glued vector,
with the seam opened, to the glued one.

## Main results

* `PieceChoice.value_unionEquiv`: **unions.**
* `PieceChoice.value_glue_replaced`: **glued vectors.**
-/

universe w v u

open Function CategoryTheory Bicategory MonoidalCategory TensorCat BordismB DefectTQFT TuraevViro
open BordismPresentation.Surfaces (circles)
open BordismPresentation.Generation (valueBordism)
open scoped TensorProduct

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
  (D : {D : k // TensorCat.IsGlobalDimension k C D})

/-- Values commute with equalities of colours. -/
theorem Piece.value_rangeCast {M N : BordismB.ClosedOrientedManifold 1} {A : MarkedCurve M}
    {B : MarkedCurve N} {f g : BordismB M N} (P : Piece A B f) (Q : Piece A B g)
    {Y Y' : B.Letter → Center C} {X X' : A.Letter → Center C} (hY : Y = Y') (hX : X = X')
    (c : Class f g) (x : P.space k ⟨r.1, r.2.1⟩ Y X) :
    P.value k r D Q Y' X' c
        (Piece.rangeCast k P.surface.closure ⟨r.1, r.2.1⟩ (congrArg₂ Sum.elim hY hX) x) =
      Piece.rangeCast k Q.surface.closure ⟨r.1, r.2.1⟩ (congrArg₂ Sum.elim hY hX)
        (P.value k r D Q Y X c x) := by
  subst hY hX
  exact (congrArg (P.value k r D Q Y X c) (Subtype.ext rfl)).trans (Subtype.ext rfl)

/-- The values of identities compose. -/
theorem Piece.value_id_value_id {M N : BordismB.ClosedOrientedManifold 1} {A : MarkedCurve M}
    {B : MarkedCurve N} {f : BordismB M N} (hD₀ : D.1 ≠ 0) (P Q R : Piece A B f)
    (Y : B.Letter → Center C) (X : A.Letter → Center C) (x : P.space k ⟨r.1, r.2.1⟩ Y X) :
    Q.value k r D R Y X (Class.id f) (P.value k r D Q Y X (Class.id f) x) =
      P.value k r D R Y X (Class.id f) x := by
  simp only [← Class.ofDiffeo_refl]
  refine (Piece.value_comp k r D _ _ _ _ _ hD₀ _ _ x).trans ?_
  exact congrArg (fun c => P.value k r D R Y X c x)
    (congrArg Class.ofDiffeo (CollarDiffeo.ext fun _ => rfl))

/-- An isomorphism undone by another of its class. -/
theorem Piece.value_symm_value_of_eq {M N : BordismB.ClosedOrientedManifold 1} {A : MarkedCurve M}
    {B : MarkedCurve N} {f g : BordismB M N} (hD₀ : D.1 ≠ 0) (P : Piece A B f) (Q : Piece A B g)
    (R : Piece A B f) (Y : B.Letter → Center C) (X : A.Letter → Center C) {p q : CollarDiffeo f g}
    (h : Class.ofDiffeo p = Class.ofDiffeo q) (x : P.space k ⟨r.1, r.2.1⟩ Y X) :
    Q.value k r D R Y X (Class.ofDiffeo p.symm) (P.value k r D Q Y X (Class.ofDiffeo q) x) =
      P.value k r D R Y X (Class.id f) x := by
  rw [← h, ← Class.ofDiffeo_refl]
  refine (Piece.value_comp k r D _ _ _ _ _ hD₀ _ _ x).trans ?_
  exact congrArg (fun c => P.value k r D R Y X c x)
    (congrArg Class.ofDiffeo (CollarDiffeo.ext fun y => CollarDiffeo.symm_apply_apply _ y))

/-- The value of the identity on a union read at other colours. -/
theorem Piece.IsUnion.value_id_rangeCast {M N M' N' : BordismB.ClosedOrientedManifold 1}
    {A : MarkedCurve M} {B : MarkedCurve N} {A' : MarkedCurve M'} {B' : MarkedCurve N'}
    {f : BordismB M N} {f' : BordismB M' N'} (hD₀ : D.1 ≠ 0)
    {U V W : Piece (A.sum A') (B.sum B') (f.sum f')} {P P' : Piece A B f} {Q Q' : Piece A' B' f'}
    {i₁ : Fin P.surface.triangulation.numVertices → Fin U.surface.triangulation.numVertices}
    {i₂ : Fin Q.surface.triangulation.numVertices → Fin U.surface.triangulation.numVertices}
    {j₁ : Fin P'.surface.triangulation.numVertices → Fin V.surface.triangulation.numVertices}
    {j₂ : Fin Q'.surface.triangulation.numVertices → Fin V.surface.triangulation.numVertices}
    (h : Piece.IsUnion U P Q i₁ i₂) (h' : Piece.IsUnion V P' Q' j₁ j₂)
    {Y : B.Letter → Center C} {Y' : B'.Letter → Center C} {X : A.Letter → Center C}
    {X' : A'.Letter → Center C} {Z : (B.sum B').Letter → Center C}
    {T : (A.sum A').Letter → Center C} (hY : Sum.elim Y Y' = Z) (hX : Sum.elim X X' = T)
    (a : P.space k ⟨r.1, r.2.1⟩ Y X) (b : Q.space k ⟨r.1, r.2.1⟩ Y' X') :
    W.value k r D V Z T (Class.id _)
        ((h.unionEquiv k ⟨r.1, r.2.1⟩ Y Y' X X').trans
          ((Piece.rangeCast k U.surface.closure ⟨r.1, r.2.1⟩ (congrArg₂ Sum.elim hY hX)).trans
            (U.valueEquiv k r D W Z T hD₀ (CollarDiffeo.refl _))) (a ⊗ₜ b)) =
      Piece.rangeCast k V.surface.closure ⟨r.1, r.2.1⟩ (congrArg₂ Sum.elim hY hX)
        (h'.unionEquiv k ⟨r.1, r.2.1⟩ Y Y' X X' (P.value k r D P' Y X (Class.id f) a ⊗ₜ
          Q.value k r D Q' Y' X' (Class.id f') b)) := by
  simp only [LinearEquiv.trans_apply]
  rw [Piece.coe_valueEquiv]
  refine (congrArg (fun c => W.value k r D V Z T c (U.value k r D W Z T
    (Class.ofDiffeo (CollarDiffeo.refl _)) _)) (Class.ofDiffeo_refl (f.sum f')).symm).trans ?_
  refine (Piece.value_comp k r D _ _ _ _ _ hD₀ _ _ _).trans ?_
  refine (Piece.value_rangeCast D _ _ hY hX _ _).trans (congrArg _ ?_)
  have hc : (CollarDiffeo.refl (f.sum f')).trans (CollarDiffeo.refl _) =
      (CollarDiffeo.refl f).sum (CollarDiffeo.refl f') :=
    CollarDiffeo.ext fun x => by rcases x with x | x <;> rfl
  refine (congrArg (fun q => U.value k r D V _ _ (Class.ofDiffeo q) _) hc).trans ?_
  refine (h.value_sum k r D hD₀ h' _ _ _ _ _ _ a b).trans ?_
  exact congrArg₂ (fun c d => h'.unionEquiv k ⟨r.1, r.2.1⟩ Y Y' X X'
    (P.value k r D P' Y X c a ⊗ₜ Q.value k r D Q' Y' X' d b))
    (Class.ofDiffeo_refl f) (Class.ofDiffeo_refl f')

set_option maxRecDepth 2000 in
open Classical in
/-- A glued vector on a glued piece with both pieces triangulated anew. -/
theorem Piece.IsPrismPiece.value_glue_id {L M N : BordismB.ClosedOrientedManifold 1}
    {A : MarkedCurve L} {B : MarkedCurve M} {E : MarkedCurve N} {f : BordismB L M}
    {g : BordismB M N} (hD₀ : D.1 ≠ 0) {P P' : Piece A B f} {Q Q' : Piece B E g}
    {R R' : Piece A E (BordismB.glue (BordismB.glue f (BordismB.cylinder M)) g)}
    {jT : PrismSpace 1 M.carrier →
      (BordismB.glue (BordismB.glue f (BordismB.cylinder M)) g).carrier}
    (hjT : jT = glueL _ _ ∘ glueR _ (BordismB.cylinder M))
    {gA : Fin P.T.numVertices → Fin R.T.numVertices}
    {gR : Fin Q.T.numVertices → Fin R.T.numVertices}
    {gA' : Fin P'.T.numVertices → Fin R'.T.numVertices}
    {gR' : Fin Q'.T.numVertices → Fin R'.T.numVertices}
    (hR : Piece.IsPrismPiece R P Q (glueL _ _ ∘ glueL _ _) (glueR _ _) jT gA gR)
    (hR' : Piece.IsPrismPiece R' P' Q' (glueL _ _ ∘ glueL _ _) (glueR _ _) jT gA' gR')
    (Y : E.Letter → Center C) (z' z : B.Letter → Center C) (X : A.Letter → Center C)
    (π : ∀ b, z' b ⊗ z b ⟶ 𝟙_ (Center C)) (x : P.space k ⟨r.1, r.2.1⟩ z X)
    (w : Q.space k ⟨r.1, r.2.1⟩ Y z') :
    R.value k r D R' Y X (Class.id _)
        ((hR.glued.{0} (isGluing_glueL_glueR f (BordismB.cylinder M))
          (isGluing_glueL_glueR _ g) rfl k ⟨r.1, r.2.1⟩ r.2.2.1).glue Y z' z X π x w) =
      (hR'.glued.{0} (isGluing_glueL_glueR f (BordismB.cylinder M))
          (isGluing_glueL_glueR _ g) rfl k ⟨r.1, r.2.1⟩ r.2.2.1).glue Y z' z X π
        (P.value k r D P' z X (Class.id f) x) (Q.value k r D Q' Y z' (Class.id g) w) := by
  obtain ⟨R₁, gA₁, gR₁, h₁⟩ : ∃ R₁ gA₁ gR₁, Piece.IsPrismPiece (A := A) (E := E) R₁ P' Q
      (glueL _ _ ∘ glueL _ _) (glueR _ _) jT gA₁ gR₁ := by
    rw [hjT]
    exact Piece.exists_isPrismPiece (isGluing_glueL_glueR f (BordismB.cylinder M))
      (isGluing_glueL_glueR (BordismB.glue f (BordismB.cylinder M)) g) P' Q
  refine (Piece.value_id_value_id D hD₀ R R₁ R' _ _ _).symm.trans ?_
  rw [Piece.IsPrismPiece.value_glue_left.{0} k r D hD₀
    (isGluing_glueL_glueR f (BordismB.cylinder M))
    (isGluing_glueL_glueR (BordismB.glue f (BordismB.cylinder M)) g) rfl hjT Y z' z X π hR h₁ x w]
  exact Piece.IsPrismPiece.value_glue_right.{0} k r D hD₀
    (isGluing_glueL_glueR f (BordismB.cylinder M))
    (isGluing_glueL_glueR (BordismB.glue f (BordismB.cylinder M)) g) rfl hjT Y z' z X π h₁ hR'
    (P.value k r D P' z X (Class.id f) x) w

namespace PieceChoice

variable {A₀ : MarkedCurve circle}
  {G₁ : FreeMonoidalCategory PUnit.{1} → FreeMonoidalCategory PUnit.{1} → Type}
  {m : ∀ {a b : FreeMonoidalCategory PUnit.{1}}, G₁ a b →
    ((BordismBicat 1).evalWord (fun _ : PUnit.{1} => circle) a ⟶
      (BordismBicat 1).evalWord (fun _ : PUnit.{1} => circle) b)}
  {κ : CircleColours k C} (P : PieceChoice A₀ m r κ) [Unique A₀.Letter] (hD₀ : D.1 ≠ 0)
  {a b c a' b' : FreeMonoidalCategory PUnit.{1}}

omit [Unique A₀.Letter] in
/-- **A union of vectors on a union of other pieces.** -/
theorem value_unionEquiv (s : BinarySentence G₁ a b) (t : BinarySentence G₁ a' b')
    {Ps : SentencePiece A₀ m s} {Pt : SentencePiece A₀ m t}
    {U : Piece ((wordCurve A₀ a).sum (wordCurve A₀ a')) ((wordCurve A₀ b).sum (wordCurve A₀ b'))
      ((valueBordism (fun _ : PUnit.{1} => circle) m s).sum
        (valueBordism (fun _ : PUnit.{1} => circle) m t))}
    {i₁ : Fin Ps.surface.triangulation.numVertices → Fin U.surface.triangulation.numVertices}
    {i₂ : Fin Pt.surface.triangulation.numVertices → Fin U.surface.triangulation.numVertices}
    (hU : Piece.IsUnion U Ps Pt i₁ i₂) (X : WordColour κ.Colour a) (Y : WordColour κ.Colour b)
    (X' : WordColour κ.Colour a') (Y' : WordColour κ.Colour b')
    (v : colourSpace r κ (P.piece s) X Y) (e : colourSpace r κ (P.piece t) X' Y') :
    Piece.value k r D (A := (wordCurve A₀ a).sum (wordCurve A₀ a'))
        (B := (wordCurve A₀ b).sum (wordCurve A₀ b'))
        (f := (valueBordism (fun _ : PUnit.{1} => circle) m s).sum
        (valueBordism (fun _ : PUnit.{1} => circle) m t)) (P.piece (s.tensor t)) U
        (κ.obj ∘ letterColour (b.tensor b') (Y, Y'))
        (κ.dual ∘ letterColour (a.tensor a') (X, X')) (Class.id _)
        (P.unionEquiv D hD₀ s t X Y X' Y' (v ⊗ₜ e)) =
      Piece.rangeCast k U.surface.closure ⟨r.1, r.2.1⟩
        (congrArg₂ Sum.elim (comp_letterColour_tensor κ.obj Y Y')
          (comp_letterColour_tensor κ.dual X X'))
        (hU.unionEquiv k ⟨r.1, r.2.1⟩ _ _ _ _
          ((P.piece s).value k r D Ps _ _ (Class.id _) v ⊗ₜ
            (P.piece t).value k r D Pt _ _ (Class.id _) e)) := by
  have h := Piece.IsUnion.value_id_rangeCast D hD₀ (A := wordCurve A₀ a) (A' := wordCurve A₀ a')
    (B := wordCurve A₀ b) (B' := wordCurve A₀ b')
    (f := valueBordism (fun _ : PUnit.{1} => circle) m s)
    (f' := valueBordism (fun _ : PUnit.{1} => circle) m t) (U := P.united s t) (V := U)
    (W := P.piece (s.tensor t)) (P.isUnion s t) hU
    (comp_letterColour_tensor κ.obj Y Y') (comp_letterColour_tensor κ.dual X X') v e
  delta PieceChoice.unionEquiv colourSpace at *
  refine Eq.trans (congrArg _ ?_) h
  congr 2

set_option maxRecDepth 2000 in
omit [Unique A₀.Letter] in
open Classical in
/-- **A glued vector on another glued piece**, the seam opened. -/
theorem value_glue_replaced (t : BinarySentence G₁ b c) (s : BinarySentence G₁ a b)
    {Ps : SentencePiece A₀ m s} {Pt : SentencePiece A₀ m t}
    {R : Piece (wordCurve A₀ a) (wordCurve A₀ c)
      (BordismB.glue (BordismB.glue (valueBordism (fun _ : PUnit.{1} => circle) m s)
        (BordismB.cylinder (circles b))) (valueBordism (fun _ : PUnit.{1} => circle) m t))}
    {gA : Fin Ps.T.numVertices → Fin R.T.numVertices}
    {gR : Fin Pt.T.numVertices → Fin R.T.numVertices}
    (hR : Piece.IsPrismPiece R Ps Pt (glueL _ _ ∘ glueL _ _) (glueR _ _)
      (glueL _ _ ∘ glueR _ (BordismB.cylinder (circles b))) gA gR)
    (X : WordColour κ.Colour a) (z : WordColour κ.Colour b) (Y : WordColour κ.Colour c)
    (x : colourSpace r κ (P.piece s) X z) (w : colourSpace r κ (P.piece t) z Y) :
    (P.piece (t.comp s)).value k r D R (κ.obj ∘ letterColour c Y) (κ.dual ∘ letterColour a X)
        (Class.ofDiffeo (seamedDiffeo (valueBordism (fun _ : PUnit.{1} => circle) m s)
          (valueBordism (fun _ : PUnit.{1} => circle) m t)).symm)
        (P.glue D hD₀ t s X z Y x w) =
      (hR.glued.{0} (isGluing_glueL_glueR _ _) (isGluing_glueL_glueR _ _) rfl k ⟨r.1, r.2.1⟩
        r.2.2.1).glue (κ.obj ∘ letterColour c Y) (κ.dual ∘ letterColour b z)
          (κ.obj ∘ letterColour b z) (κ.dual ∘ letterColour a X)
          (fun j => κ.pairing (letterColour b z j))
          ((P.piece s).value k r D Ps (κ.obj ∘ letterColour b z) (κ.dual ∘ letterColour a X)
            (Class.id _) x)
          ((P.piece t).value k r D Pt (κ.obj ∘ letterColour c Y) (κ.dual ∘ letterColour b z)
            (Class.id _) w) := by
  obtain ⟨gA₀, gR₀, h₀, hG⟩ := P.exists_glued_eq t s
  refine (Piece.value_symm_value_of_eq D hD₀ (P.joined t s) (P.piece (t.comp s)) R _ _
    (ofDiffeo_seamedDiffeo _ _) _).trans ?_
  have h := Piece.IsPrismPiece.value_glue_id D hD₀
    (jT := Function.comp (α := PrismSpace 1 (circles b).carrier)
      (glueL _ (valueBordism (fun _ : PUnit.{1} => circle) m t))
      (glueR (valueBordism (fun _ : PUnit.{1} => circle) m s) (BordismB.cylinder (circles b))))
    rfl h₀ hR (κ.obj ∘ letterColour c Y) (κ.dual ∘ letterColour b z) (κ.obj ∘ letterColour b z)
    (κ.dual ∘ letterColour a X) (fun j => κ.pairing (letterColour b z j)) x w
  delta joinedGlue
  rw [hG]
  delta colourSpace at *
  with_reducible exact h

end PieceChoice

end ShortProofs.TuraevViroExtended.Pieces

end
