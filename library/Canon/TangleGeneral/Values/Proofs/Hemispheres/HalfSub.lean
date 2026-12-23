import Canon.TangleGeneral.Values.Proofs.Hemispheres.Faces
import Canon.TangleGeneral.Values.Proofs.Hemispheres.Glue

/-!
# The tangles labelled by a half inside the labelled spheres

The tangles labelled by the sphere without a pole are the tangles labelled by the sphere whose
labels avoid that pole.

## Main definitions

* `TangleGeneral.Values.toHalfSub`: the tangles labelled by a half, as tangles with labels in it.

## Main results

* `TangleGeneral.Values.isIso_toHalfSub`: they are the same tangles.
-/

open CategoryTheory Opposite Simplicial HigherTangle TangleGeneral.Local TangleGeneral.Labels

noncomputable section

namespace TangleGeneral.Values

variable {c m l : ℕ}

/-- The tangles labelled by a half, as tangles with labels in it. -/
def toHalfSub (v : RadiusSphere m) (c : ℕ) :
    Labelled (pathStart (spherePlaneOn c m (offPole m v))) ⟶ (halfSub c m v).toDiagram :=
  toPathLabelSub (spherePlane c m) (offPole m v)

/-- They are the same tangles. -/
theorem isIso_toHalfSub (v : RadiusSphere m) : IsIso (toHalfSub v c) :=
  isIso_toPathLabelSub (spherePlane c m) (offPole m v)

end TangleGeneral.Values
