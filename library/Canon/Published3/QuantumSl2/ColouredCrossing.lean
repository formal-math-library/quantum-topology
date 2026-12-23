import Canon.QuantumSl2.RMatrix

/-!
# The map of a crossing of two coloured strands

The invariants of tangles that come from quantum `sl₂` colour every strand by a weight module and
turn a tangle into a linear map from the tensor product of the colours at the bottom to that of the
colours at the top. The universal R-matrix gives the map of a single crossing.

## Main definitions

* `Published3.colouredCrossing positive X Y`: the matrix of the map `X ⊗ Y → Y ⊗ X` of a crossing.
-/

namespace Published3

open QuantumSl2 QuantumSl2.WeightModuleB

variable {k : Type*} [Field k] {s : kˣ}

/-- The matrix of the map `X ⊗ Y → Y ⊗ X` that is assigned to a crossing of two strands, both
directed upwards, which are coloured by the weight modules `X` and `Y` of quantum `sl₂` from left
to right at the bottom. A positive crossing gets the braiding of `X` and `Y`, the R-matrix followed
by the flip of the two factors; a negative crossing gets the inverse of the braiding of `Y`
and `X`.

See more: cdm-vassiliev-book p.53
Convention: the R-matrix of the source is the universal R-matrix of quantum `sl₂` at `q = s ^ 2`, followed by the flip. -/
noncomputable def colouredCrossing (positive : Bool) (X Y : WeightModuleB (s ^ 2)) :
    Matrix (Y.ι × X.ι) (X.ι × Y.ι) k :=
  if positive then braidingMatrix X Y else braidingInvMatrix Y X

end Published3
