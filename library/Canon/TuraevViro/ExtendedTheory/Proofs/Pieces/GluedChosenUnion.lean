/-
A union of vectors of a choice of pieces glued to a third vector, read on other pieces.
-/
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.GluedChosen

/-!
# Glued unions on other pieces

The pieces of a choice may be replaced by any others of the same bordisms: two vectors side by
side, glued to a third one, go with the seam opened to their values side by side, glued to the
value of the third.

## Main results

* `PieceChoice.value_glue_union`: **glued unions.**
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

namespace PieceChoice

variable {A₀ : MarkedCurve circle}
  {G₁ : FreeMonoidalCategory PUnit.{1} → FreeMonoidalCategory PUnit.{1} → Type}
  {m : ∀ {a b : FreeMonoidalCategory PUnit.{1}}, G₁ a b →
    ((BordismBicat 1).evalWord (fun _ : PUnit.{1} => circle) a ⟶
      (BordismBicat 1).evalWord (fun _ : PUnit.{1} => circle) b)}
  {κ : CircleColours k C} (P : PieceChoice A₀ m r κ) (hD₀ : D.1 ≠ 0)
  {a b c a' b' : FreeMonoidalCategory PUnit.{1}}

open Classical in
/-- **A union of vectors glued to a third one**, on other pieces, the seam opened. -/
theorem value_glue_union (t : BinarySentence G₁ (b.tensor b') c) (s : BinarySentence G₁ a b)
    (s' : BinarySentence G₁ a' b') {Ps : SentencePiece A₀ m s} {Ps' : SentencePiece A₀ m s'}
    {Pt : SentencePiece A₀ m t}
    {U : Piece ((wordCurve A₀ a).sum (wordCurve A₀ a')) ((wordCurve A₀ b).sum (wordCurve A₀ b'))
      ((valueBordism (fun _ : PUnit.{1} => circle) m s).sum
        (valueBordism (fun _ : PUnit.{1} => circle) m s'))}
    {i₁ : Fin Ps.surface.triangulation.numVertices → Fin U.surface.triangulation.numVertices}
    {i₂ : Fin Ps'.surface.triangulation.numVertices → Fin U.surface.triangulation.numVertices}
    (hU : Piece.IsUnion U Ps Ps' i₁ i₂)
    {R : Piece ((wordCurve A₀ a).sum (wordCurve A₀ a')) (wordCurve A₀ c)
      (BordismB.glue (BordismB.glue ((valueBordism (fun _ : PUnit.{1} => circle) m s).sum
        (valueBordism (fun _ : PUnit.{1} => circle) m s'))
        (BordismB.cylinder ((circles b).sum (circles b'))))
        (valueBordism (fun _ : PUnit.{1} => circle) m t))}
    {gA : Fin U.T.numVertices → Fin R.T.numVertices}
    {gR : Fin Pt.T.numVertices → Fin R.T.numVertices}
    (hR : Piece.IsPrismPiece R U Pt (glueL _ _ ∘ glueL _ _) (glueR _ _)
      (glueL _ _ ∘ glueR _ (BordismB.cylinder ((circles b).sum (circles b')))) gA gR)
    (X : WordColour κ.Colour a) (z : WordColour κ.Colour b) (X' : WordColour κ.Colour a')
    (z' : WordColour κ.Colour b') (Y : WordColour κ.Colour c)
    (x : colourSpace r κ (P.piece s) X z) (x' : colourSpace r κ (P.piece s') X' z')
    (w : colourSpace r κ (P.piece t) (z, z') Y) :
    Piece.value k r D (A := (wordCurve A₀ a).sum (wordCurve A₀ a')) (P.piece (t.comp (s.tensor s')))
        R (κ.obj ∘ letterColour c Y) (κ.dual ∘ letterColour (a.tensor a') (X, X'))
        (Class.ofDiffeo (seamedDiffeo ((valueBordism (fun _ : PUnit.{1} => circle) m s).sum
          (valueBordism (fun _ : PUnit.{1} => circle) m s'))
          (valueBordism (fun _ : PUnit.{1} => circle) m t)).symm)
        (P.glue D hD₀ t (s.tensor s') (X, X') (z, z') Y
          (P.unionEquiv D hD₀ s s' X z X' z' (x ⊗ₜ x')) w) =
      (hR.glued.{0} (isGluing_glueL_glueR _ _) (isGluing_glueL_glueR _ _) rfl k ⟨r.1, r.2.1⟩
        r.2.2.1).glue (κ.obj ∘ letterColour c Y) (κ.dual ∘ letterColour (b.tensor b') (z, z'))
          (κ.obj ∘ letterColour (b.tensor b') (z, z'))
          (κ.dual ∘ letterColour (a.tensor a') (X, X'))
          (fun j => κ.pairing (letterColour (b.tensor b') (z, z') j))
          (Piece.rangeCast k U.surface.closure ⟨r.1, r.2.1⟩
            (congrArg₂ Sum.elim (comp_letterColour_tensor κ.obj z z')
              (comp_letterColour_tensor κ.dual X X'))
            (hU.unionEquiv k ⟨r.1, r.2.1⟩ _ _ _ _
              ((P.piece s).value k r D Ps (κ.obj ∘ letterColour b z) (κ.dual ∘ letterColour a X)
                (Class.id _) x ⊗ₜ
              (P.piece s').value k r D Ps' (κ.obj ∘ letterColour b' z')
                (κ.dual ∘ letterColour a' X') (Class.id _) x')))
          ((P.piece t).value k r D Pt (κ.obj ∘ letterColour c Y)
            (κ.dual ∘ letterColour (b.tensor b') (z, z')) (Class.id _) w) := by
  have h₁ := P.value_glue_replaced D hD₀ t (s.tensor s') (Ps := U) (Pt := Pt) (R := R) hR (X, X')
    (z, z') Y (P.unionEquiv D hD₀ s s' X z X' z' (x ⊗ₜ x')) w
  have h₂ := P.value_unionEquiv D hD₀ s s' hU X z X' z' x x'
  refine h₁.trans (LinearMap.congr_fun ?_ _)
  -- the two glued structures differ only in the way their curves are written
  refine congr (congrArg DFunLike.coe ?_) h₂
  rfl

end PieceChoice

end ShortProofs.TuraevViroExtended.Pieces

end
