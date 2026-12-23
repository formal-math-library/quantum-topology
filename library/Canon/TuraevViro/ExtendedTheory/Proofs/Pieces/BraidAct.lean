/-
The action of the paragraph of the braiding on the pieces of the pair of pants.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Generators.BraidDiffeo
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.BraidPiece
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.StateSumSystem
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.ValueMoved
import Canon.TuraevViro.ExtendedTheory.Proofs.Sentences.SentenceSystem

/-!
# The paragraph of `β` on pieces

For the circle the value of `β` is a half twist onto the pair of pants with exchanged legs
followed by the expansion of the exchange.  When the expansion carries a vector moved to exchanged
legs to that vector glued with the vector of the exchange, the paragraph of `β` sends a vector of
the pair of pants to such a glued vector, of the vector which moves to the value of the half twist.

## Main results

* `ShortProofs.TuraevViroExtended.Pieces.exists_glue_eq_act_beta`: **the action.**
-/

universe v u

open CategoryTheory hiding SimpleClass
open MonoidalCategory TensorCat
open Function Bicategory BordismB DefectTQFT TuraevViro
open BordismPresentation BordismPresentation.Model

noncomputable section

namespace ShortProofs.TuraevViroExtended.Pieces

open TwoBordism (Class)

/-- The colours of two exchanged legs are those of the exchanged colours. -/
theorem letterColour_exchange {I : Type} {α : Type*} {A₀ : MarkedCurve circle} (c : I → α)
    (i j : I) :
    c ∘ letterColour (RibbonGen₁.A.tensor RibbonGen₁.A) (j, i) =
      (c ∘ letterColour (A₀ := A₀) (RibbonGen₁.A.tensor RibbonGen₁.A) (i, j)) ∘
        Equiv.sumComm A₀.Letter A₀.Letter :=
  funext fun x => by cases x <;> rfl

attribute [local instance] TensorCat.centerPreadditive TensorCat.centerLinear

variable {k : Type} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  {r : {r : TensorCat.SimpleClass C → k //
    (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
    (∀ i, r (TensorCat.SimpleClass.dual k i) = r i) ∧ r (TensorCat.SimpleClass.unit k C) = 1}}
  (D : {D : k // TensorCat.IsGlobalDimension k C D}) {A₀ : MarkedCurve circle} [Unique A₀.Letter]
  {κ : CircleColours k C} {I : BuildInput}

/-- **The paragraph of `β` on pieces.**  It sends a vector to the vector of the exchange glued
with the one which moves to the value of the half twist. -/
theorem exists_glue_eq_act_beta (hD₀ : D.1 ≠ 0)
    (P : PieceChoice A₀ (fun x => dataHom.{1, 1, 1, 0} I.data x) r κ)
    {T : CollarDiffeo I.mul (BordismB.readIn I.mul legSwap)}
    (hT : dataHom₂ I.data RibbonGen₂.beta =
      Class.ofDiffeo (T.trans (absorbDiffeo legSwap I.mul).symm))
    {Q : Piece (A₀.sum A₀) A₀ (BordismB.readIn I.mul legSwap)}
    {τ : Fin (P.piece RibbonGen₁.m).surface.triangulation.numVertices ≃
      Fin Q.surface.triangulation.numVertices}
    (RQ : IsRelabelling (P.piece RibbonGen₁.m).surface.closure Q.surface.closure τ
      ((Equiv.refl A₀.Letter).sumCongr (Equiv.sumComm A₀.Letter A₀.Letter)))
    (habs : ∀ (i j y : κ.Colour)
      (w : colourSpace r κ (P.piece RibbonGen₁.m) (j, i) y),
      (P.piece (RibbonGen₁.m.comp RibbonGen₁.σ)).value k r D Q (κ.obj ∘ letterColour _ y)
          (κ.dual ∘ letterColour (RibbonGen₁.A.tensor RibbonGen₁.A) (i, j))
          (Class.ofDiffeo (absorbDiffeo legSwap I.mul))
          (P.glue D hD₀ RibbonGen₁.m RibbonGen₁.σ (i, j) (j, i) y
            (P.symVec (.braid RibbonGen₁.A RibbonGen₁.A) (i, j)) w) =
        Piece.moveVector k ⟨r.1, r.2.1⟩ (eb := Equiv.refl _) RQ
          (Y := κ.obj ∘ letterColour RibbonGen₁.A y) rfl (letterColour_exchange κ.dual i j) w)
    (i j y : κ.Colour) (v : colourSpace r κ (P.piece RibbonGen₁.m) (i, j) y) :
    ∃ w : colourSpace r κ (P.piece RibbonGen₁.m) (j, i) y,
      (P.system D hD₀ (G₂ := CylinderCell.{0}) fun c : CylinderCell _ _ =>
          dataHom₂ I.data c.1).act (Paragraph.ofGen (G₂ := CylinderCell.{0}) ⟨.beta, .beta⟩)
          (i, j) y v =
        P.glue D hD₀ RibbonGen₁.m RibbonGen₁.σ (i, j) (j, i) y
          (P.symVec (.braid RibbonGen₁.A RibbonGen₁.A) (i, j)) w ∧
      Piece.moveVector k ⟨r.1, r.2.1⟩ (eb := Equiv.refl _) RQ
          (Y := κ.obj ∘ letterColour RibbonGen₁.A y) rfl (letterColour_exchange κ.dual i j) w =
        (P.piece RibbonGen₁.m).value k r D Q (κ.obj ∘ letterColour RibbonGen₁.A y)
          (κ.dual ∘ letterColour (RibbonGen₁.A.tensor RibbonGen₁.A) (i, j))
          (Class.ofDiffeo T) v := by
  obtain ⟨w, hw⟩ := (Piece.moveVector k ⟨r.1, r.2.1⟩ (eb := Equiv.refl _) RQ
    (Y := κ.obj ∘ letterColour RibbonGen₁.A y) rfl (letterColour_exchange κ.dual i j)).surjective
      ((P.piece RibbonGen₁.m).value k r D Q _ _ (Class.ofDiffeo T) v)
  refine ⟨w, ?_, hw⟩
  refine ((P.piece (RibbonGen₁.m.comp RibbonGen₁.σ)).valueEquiv k r D Q _ _ hD₀
    (absorbDiffeo legSwap I.mul)).injective (Eq.trans ?_ ((habs i j y w).trans hw).symm)
  show (P.piece (RibbonGen₁.m.comp RibbonGen₁.σ)).value k r D Q _ _
    (Class.ofDiffeo (absorbDiffeo legSwap I.mul))
    ((P.piece RibbonGen₁.m).value k r D (P.piece (RibbonGen₁.m.comp RibbonGen₁.σ))
      (κ.obj ∘ letterColour RibbonGen₁.A y)
      (κ.dual ∘ letterColour (RibbonGen₁.A.tensor RibbonGen₁.A) (i, j))
      (dataHom₂ I.data RibbonGen₂.beta) v) = _
  refine (congrArg (fun c => (P.piece (RibbonGen₁.m.comp RibbonGen₁.σ)).value k r D Q _ _
    (Class.ofDiffeo (absorbDiffeo legSwap I.mul))
    ((P.piece RibbonGen₁.m).value k r D (P.piece (RibbonGen₁.m.comp RibbonGen₁.σ)) _ _ c v))
    hT).trans ?_
  refine (Piece.value_comp k r D _ _ _ _ _ hD₀ _ _ _).trans ?_
  refine LinearMap.congr_fun (congrArg ((P.piece RibbonGen₁.m).value k r D Q _ _) ?_) v
  exact congrArg Class.ofDiffeo (CollarDiffeo.ext fun x =>
    (absorbDiffeo legSwap I.mul).apply_symm_apply _)

end ShortProofs.TuraevViroExtended.Pieces

end
