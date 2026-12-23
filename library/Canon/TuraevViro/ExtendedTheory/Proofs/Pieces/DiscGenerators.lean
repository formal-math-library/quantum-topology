/-
The values of the pieces of the cup and the cap.
-/
import Canon.Lemmas.BordismPresentation.Model.Build
import Canon.Lemmas.BordismPresentation.Presentation.ModelOfData
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.Disc
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.StateSumSystem

/-!
# The cup and the cap in the state-sum system

For an input of the circle the cup has a standard disc model and the cap is its reverse, so both
are contractible: in a state-sum system of pieces their values are the morphisms of the centre from
the unit to the colour of their one letter, the colour of an outgoing letter for the cup and of an
incoming one for the cap.

## Main results

* `ShortProofs.TuraevViroExtended.Pieces.contractibleSpace_of_isStandardDisc`: a disc is
  contractible.
* `PieceChoice.nonempty_space_cup`, `PieceChoice.nonempty_space_cap`: the values.
-/

universe w v u

open CategoryTheory Bicategory MonoidalCategory TensorCat BordismB TuraevViro
open BordismPresentation BordismPresentation.Model

noncomputable section

namespace ShortProofs.TuraevViroExtended.Pieces

attribute [local instance] TensorCat.centerPreadditive TensorCat.centerLinear

/-- A surface with a standard disc model is contractible. -/
theorem contractibleSpace_of_isStandardDisc
    {W : BordismB (BordismB.ClosedOrientedManifold.empty 1) circle} {κ : W.carrier → ℂ}
    (h : IsStandardDisc W κ) : ContractibleSpace W.carrier := by
  obtain ⟨⟨hinj, hsmooth, -, -⟩, hrange, -⟩ := h
  let e : W.carrier ≃ₜ Set.range κ :=
    (hsmooth.continuous.isClosedEmbedding hinj).isEmbedding.toHomeomorph
  have : ContractibleSpace (Set.range κ) :=
    (hrange ▸ convex_closedBall (0 : ℂ) 1 : Convex ℝ (Set.range κ)).contractibleSpace
      ⟨0, by rw [hrange]; simp⟩
  exact e.contractibleSpace

variable {I : BuildInput} (hI : I.IsCircleInput)

include hI in
/-- The values of the cup and the cap are contractible. -/
theorem contractibleSpace_cup_cap :
    ContractibleSpace (Generation.valueBordism (fun _ : PUnit.{1} => circle)
      (fun x => dataHom I.data x) RibbonGen₁.u).carrier ∧
    ContractibleSpace (Generation.valueBordism (fun _ : PUnit.{1} => circle)
      (fun x => dataHom I.data x) RibbonGen₁.e).carrier := by
  obtain ⟨ι, κ, -, ⟨-, -, W, κ₀, hW, hWW, -⟩, -⟩ := hI.circleCells
  obtain rfl := eq_of_heq hWW
  exact ⟨contractibleSpace_of_isStandardDisc hW, contractibleSpace_of_isStandardDisc hW⟩

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  (hdim : PivotalCategoryB.categoryDim k (fun i : TensorCat.SimpleClass C => i.out) ≠ 0)
  {r : {r : TensorCat.SimpleClass C → k //
    (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
    (∀ i, r (TensorCat.SimpleClass.dual k i) = r i) ∧ r (TensorCat.SimpleClass.unit k C) = 1}}
  {κ : CircleColours k C}

namespace PieceChoice

variable {A₀ : MarkedCurve circle} [hA₀ : Unique A₀.Letter]
  (P : PieceChoice A₀ (fun x => dataHom I.data x) r κ)

include hI hdim in
/-- **The value of the cup** at the colour of its letter. -/
theorem nonempty_space_cup {z : κ.Colour → DrinfeldCenter C} (hobj : ∀ i, κ.obj i = z i)
    (X : WordColour κ.Colour (.unit : FreeMonoidalCategory PUnit.{1})) (y : κ.Colour) :
    Nonempty (colourSpace r κ (P.piece RibbonGen₁.u) X y ≃ₗ[k] (𝟙_ (DrinfeldCenter C) ⟶ z y)) := by
  let _ : Unique ((wordCurve A₀ (.of PUnit.unit.{1})).sum
      (wordCurve A₀ (.unit : FreeMonoidalCategory PUnit.{1})).reverse).Letter :=
    { default := Sum.inl (hA₀.default : A₀.Letter)
      uniq := by
        rintro (j | j)
        · exact congrArg Sum.inl (hA₀.uniq j)
        · exact PEmpty.elim j }
  have : ContractibleSpace
      (Generation.valueBordism (fun _ : PUnit.{1} => circle)
        (fun x => dataHom I.data x) RibbonGen₁.u).carrier := (contractibleSpace_cup_cap hI).1
  obtain ⟨e⟩ := Piece.nonempty_space_disc (P.piece RibbonGen₁.u) k hdim ⟨r.1, r.2.1⟩
    (fun j => z (letterColour (.of PUnit.unit) y j)) (fun j => PEmpty.elim j)
  refine ⟨(Piece.rangeCast k _ ⟨r.1, r.2.1⟩ ?_).trans e⟩
  exact funext fun j => match j with
    | Sum.inl j => hobj (letterColour (.of PUnit.unit) y j)
    | Sum.inr j => PEmpty.elim j

include hI hdim in
/-- **The value of the cap** at the dual colour of its letter. -/
theorem nonempty_space_cap {W : κ.Colour → DrinfeldCenter C} (hdual : ∀ i, κ.dual i = W i)
    (X : WordColour κ.Colour (.unit : FreeMonoidalCategory PUnit.{1})) (y : κ.Colour) :
    Nonempty (colourSpace r κ (P.piece RibbonGen₁.e) y X ≃ₗ[k] (𝟙_ (DrinfeldCenter C) ⟶ W y)) := by
  let _ : Unique ((wordCurve A₀ (.unit : FreeMonoidalCategory PUnit.{1})).sum
      (wordCurve A₀ (.of PUnit.unit.{1})).reverse).Letter :=
    { default := Sum.inr (hA₀.default : A₀.Letter)
      uniq := by
        rintro (j | j)
        · exact PEmpty.elim j
        · exact congrArg Sum.inr (hA₀.uniq j) }
  have : ContractibleSpace
      (Generation.valueBordism (fun _ : PUnit.{1} => circle)
        (fun x => dataHom I.data x) RibbonGen₁.e).carrier := (contractibleSpace_cup_cap hI).2
  obtain ⟨e⟩ := Piece.nonempty_space_disc (P.piece RibbonGen₁.e) k hdim ⟨r.1, r.2.1⟩
    (fun j => PEmpty.elim j) (fun j => W (letterColour (.of PUnit.unit) y j))
  refine ⟨(Piece.rangeCast k _ ⟨r.1, r.2.1⟩ ?_).trans e⟩
  exact funext fun j => match j with
    | Sum.inl j => PEmpty.elim j
    | Sum.inr j => hdual (letterColour (.of PUnit.unit) y j)

end PieceChoice

end ShortProofs.TuraevViroExtended.Pieces

end
