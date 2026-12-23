import Canon.TangleGeneral.Labels.Proofs.Point
import Canon.TangleGeneral.Values.Proofs.Hemispheres.Glue

/-!
# The empty tangles in the band of the boundary sphere

The empty tangles have all their labels in the band, so they base the tangles labelled in either
half compatibly.

## Main definitions

* `TangleGeneral.Values.emptyBand`: the empty tangles inside the band.

## Main results

* `TangleGeneral.Values.emptyBand_ι`: in either half they are those of the whole.
-/

open CategoryTheory Limits Simplicial HigherCat HigherBord TangleGeneral.Local TangleGeneral.Labels

noncomputable section

namespace TangleGeneral.Values

variable (c m : ℕ)

/-- **The empty tangles inside the band.** -/
def emptyBand :
    IntN ((c + 1) + m) ⟶ (labelSub (pathStart (spherePlane c m)) (bandLabels c m)).toDiagram :=
  Sub.lift (emptyLabelled (pathStart (spherePlane c m))) _ fun _ q => q.2.elim

/-- In either half the empty tangles are those of the whole. -/
theorem emptyBand_ι {v : RadiusSphere m}
    (h : labelSub (pathStart (spherePlane c m)) (bandLabels c m) ≤ halfSub c m v) :
    (emptyBand c m ≫ Sub.homOfLE h) ≫ (halfSub c m v).ι =
      emptyLabelled (pathStart (spherePlane c m)) := by
  rw [Category.assoc, Sub.homOfLE_ι]
  rfl

end TangleGeneral.Values
