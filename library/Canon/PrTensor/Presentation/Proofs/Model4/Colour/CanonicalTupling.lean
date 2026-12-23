import Canon.PrTensor.Presentation.Proofs.Model4.Colour.CopowerUnits
import Canon.PrTensor.Presentation.Proofs.Model4.Colour.TrivialSpan
import Canon.PrTensor.Presentation.Proofs.Model4.Colour.TuplingGrid

/-!
# Canonical tuplings of planes

A tupling of planes is canonical when its spans at the empty colours are trivial and all its
tuplings of rows and of columns have copower units. Its grid is then Morita, and the restriction
of the grid to one colour has canonical rows and columns.

## Main definitions

* `BraidedDualizability.BrTensModel.PlaneTupling.IsCanonical`: canonical tuplings.

## Main results

* `PlaneTupling.IsCanonical.isMorita_grid`, `PlaneTupling.IsCanonical.pullback_level`,
  `PlaneTupling.IsCanonical.pullback_colLevel`.
-/

noncomputable section

open CategoryTheory

open Canon

namespace BraidedDualizability.BrTensModel

open TensModel

universe u

variable {k : Type u} [Field k] {m : ℕ} {P Q : Type} [Preorder P] [Preorder Q]
  {B : Fin m → Plane k P Q}

namespace PlaneTupling

/-- Trivial spans at the empty colours and copower units on every row and every column. -/
structure IsCanonical (M : PlaneTupling B) : Prop where
  /-- The spans at the empty colours are trivial. -/
  span_empty : ∀ S (hS : IsColourEmpty S), M.span S = PlaneSpan.trivial B hS
  /-- The tuplings of rows have copower units. -/
  row : ∀ p q g, (M.rowTupling p q g).HasCopowerUnits
  /-- The tuplings of columns have copower units. -/
  col : ∀ i j h, (M.colTupling i j h).HasCopowerUnits

namespace IsCanonical

variable {M : PlaneTupling B} (hM : M.IsCanonical)
include hM

/-- The grid of a canonical tupling is Morita. -/
theorem isMorita_grid : M.grid.IsMorita :=
  GridData.isMorita_of_levels (fun p q g ↦ M.grid_level p q g ▸ (hM.row p q g).isMoritaLevel)
    fun i j h ↦ M.grid_colLevel i j h ▸ (hM.col i j h).isMoritaLevel

/-- The planes of the grid at the empty colours are trivial. -/
theorem plane_empty {S : Fin m → Bool} (hS : IsColourEmpty S) :
    M.grid.plane S = trivialPlane k P Q :=
  congrArg PlaneSpan.plane (hM.span_empty S hS)

/-- The rows of the restriction to one colour are canonical. -/
theorem pullback_level (φ : ColourMap 1 m) (p q : Q) (g : p ≤ q) :
    (M.grid.pullback φ OrderHom.id OrderHom.id).level p q g =
      LevelData.ofCollage ((M.grid.plane (φ.toFun fun _ ↦ true)).row p q g) :=
  (M.grid.level_pullback φ OrderHom.id OrderHom.id p q g).trans <|
    (congrArg (fun L ↦ L.pullback φ OrderHom.id) (M.grid_level p q g)).trans
      ((hM.row p q g).pullback_level φ)

/-- The columns of the restriction to one colour are canonical. -/
theorem pullback_colLevel (φ : ColourMap 1 m) (i j : P) (h : i ≤ j) :
    (M.grid.pullback φ OrderHom.id OrderHom.id).colLevel i j h =
      LevelData.ofCollage ((M.grid.plane (φ.toFun fun _ ↦ true)).col i j h) :=
  (M.grid.colLevel_pullback φ OrderHom.id OrderHom.id i j h).trans <|
    (congrArg (fun L ↦ L.pullback φ OrderHom.id) (M.grid_colLevel i j h)).trans
      ((hM.col i j h).pullback_level φ)

end IsCanonical

end PlaneTupling

end BraidedDualizability.BrTensModel

end
