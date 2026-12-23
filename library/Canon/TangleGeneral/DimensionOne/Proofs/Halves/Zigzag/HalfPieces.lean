import Canon.TangleGeneral.DimensionOne.Proofs.Halves.CurveReading
import Canon.TangleGeneral.DimensionOne.Proofs.Halves.HalfConfigurations
import Canon.TangleGeneral.DimensionOne.Proofs.Halves.ShapeValues
import Canon.TangleGeneral.DimensionOne.Proofs.Halves.Zigzag.Shape

/-!
# The zigzag on the halves, from their cells

Maps out of the two halves with parameters are natural in selections, so they agree as soon as
they agree on the full selection of each half.  In particular the zigzag is the drawing of the
configurations of the halves once this holds on the cell of each.

## Main results

* `TangleGeneral.DimensionOne.sigmaCell_hom_ext`: maps agree when they agree on full selections.
* `TangleGeneral.DimensionOne.zigzagShape_halves_eq_of_cell`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat
open TangleGeneral.Local (Diagram Sub sigmaDiagram)
open TangleGeneral.Generation (smoothSignedTurnSet maximaCurves)
open TangleGeneral.Generation.BirthPath (hasSmoothStarts_smoothSignedTurnSet)

noncomputable section

namespace TangleGeneral.DimensionOne

variable {k : ℕ} {S : SSet.{0}} {Y : Diagram (k + (0 + 1))} {ι : Type}
  {q : Fin (k + (0 + 1)) → SimplexCategory}

/-- **Maps out of copies of a cell with parameters agree when they agree on the full selection of
each copy.** -/
theorem sigmaCell_hom_ext
    {f g : sigmaDiagram (fun _ : ι ↦ representable.{0} q) ⋙ tensorRight S ⟶ Y}
    (h : ∀ L (b : ι) (u : S.obj L), (f.app (op q)).app L (⟨b, ULift.up (𝟙 q)⟩, u) =
      (g.app (op q)).app L (⟨b, ULift.up (𝟙 q)⟩, u)) : f = g := by
  refine diagram_hom_ext fun K L z ↦ ?_
  obtain ⟨⟨b, ⟨a⟩⟩, u⟩ := z
  let top : ((sigmaDiagram fun _ : ι ↦ representable.{0} q).obj (op q) ⊗ S).obj L :=
    (⟨b, ULift.up (𝟙 q)⟩, u)
  have e : ∀ f : sigmaDiagram (fun _ : ι ↦ representable.{0} q) ⋙ tensorRight S ⟶ Y,
      (f.app K).app L (⟨b, ULift.up a⟩, u) = (Y.map a.op).app L ((f.app (op q)).app L top) := by
    intro f
    have hn : (f.app K).app L
        (((sigmaDiagram (fun _ : ι ↦ representable.{0} q) ⋙ tensorRight S).map a.op).app L top) =
        (Y.map a.op).app L ((f.app (op q)).app L top) :=
      ConcreteCategory.congr_hom (NatTrans.congr_app (f.naturality a.op) L) top
    have hz : ((sigmaDiagram (fun _ : ι ↦ representable.{0} q) ⋙ tensorRight S).map a.op).app L
        top = (⟨b, ULift.up (a ≫ 𝟙 q)⟩, u) := rfl
    rw [hz, Category.comp_id] at hn
    exact hn
  rw [e f, e g, h L b u]

variable (k) in
/-- **The zigzag on the halves is the drawing of their configurations**, when it is so on the
cell of each half. -/
theorem zigzagShape_halves_eq_of_cell
    (h : ∀ L (b : Bool) (u : (signedTurns k).obj L),
      ((Functor.whiskerRight (Sub.lift (halfPiecesMap k) (birthShape k)
          fun w ↦ birthShapeSplit_le k _ (mem_birthShapeSplit_halfPieces w))
            (tensorRight (signedTurns k)) ≫
          zigzagShape (smoothSignedTurnSet 0 k).ι (hasSmoothStarts_smoothSignedTurnSet k)).app
        (op (cellIndex (k + 1) (k + 1)))).app L (⟨b, ULift.up (𝟙 _)⟩, u) =
      ((overParameter (halfConfigurations k) ≫ halfReading k).app
        (op (cellIndex (k + 1) (k + 1)))).app L (⟨b, ULift.up (𝟙 _)⟩, u)) :
    Functor.whiskerRight (Sub.lift (halfPiecesMap k) (birthShape k)
        fun w ↦ birthShapeSplit_le k _ (mem_birthShapeSplit_halfPieces w))
          (tensorRight (signedTurns k)) ≫
        zigzagShape (smoothSignedTurnSet 0 k).ι (hasSmoothStarts_smoothSignedTurnSet k) =
      overParameter (halfConfigurations k) ≫ halfReading k :=
  sigmaCell_hom_ext h

end TangleGeneral.DimensionOne
