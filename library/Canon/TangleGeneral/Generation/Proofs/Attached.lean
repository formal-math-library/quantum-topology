import Canon.HigherCat.Cell
import Canon.TangleGeneral.Local.Proofs.Closure

/-!
# Attachments of cells with parameters

The framed tangles whose height has critical points of one more kind are reached from the others
by attaching a cell with a space of parameters, the framings at the critical point, along its
boundary, up to a map which is local.

## Main definitions

* `TangleGeneral.Generation.IsAttached`: `W` is reached from `V` by attaching along a map.
* `TangleGeneral.Generation.cellWith`, `cellBoundaryWith`, `cellBoundaryWithι`: the cell of an
  extremum of curves of codimension `k`, times parameters, and its boundary.
-/

open CategoryTheory MonoidalCategory Limits
open TangleGeneral.Local (Diagram IsLocal)

noncomputable section

namespace TangleGeneral.Generation

variable {N : ℕ}

/-- `W` is reached from `V` by attaching along `i`: the square commutes and the map to `W` from
the pushout of `i` along the attaching map is local. -/
structure IsAttached {A B V W : Diagram N} (i : A ⟶ B) (b : A ⟶ V) (c : B ⟶ W) (j : V ⟶ W) :
    Prop where
  /-- The attached part extends the attaching map. -/
  comm : b ≫ j = i ≫ c
  /-- The pushout maps to `W` by a local map. -/
  isLocal_desc : IsLocal (pushout.desc j c comm)

/-- The cell of an extremum of curves in codimension `k`, the index with one interval between two
walls in all `k + 1` directions, times parameters. -/
abbrev cellWith (k : ℕ) (S : SSet.{0}) : Diagram (k + 1) :=
  HigherCat.representable.{0} (HigherCat.cellIndex (k + 1) (k + 1)) ⋙ tensorRight S

/-- The boundary of the cell of an extremum, times parameters. -/
abbrev cellBoundaryWith (k : ℕ) (S : SSet.{0}) : Diagram (k + 1) :=
  HigherCat.representableBoundary.{0} (HigherCat.cellIndex (k + 1) (k + 1)) ⋙ tensorRight S

/-- The inclusion of the boundary times parameters in the cell times parameters. -/
abbrev cellBoundaryWithι (k : ℕ) (S : SSet.{0}) : cellBoundaryWith k S ⟶ cellWith k S :=
  Functor.whiskerRight (HigherCat.representableBoundaryι _) (tensorRight S)

end TangleGeneral.Generation
