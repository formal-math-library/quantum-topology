/-
The faces of a bordism with corners.
-/
import Canon.Bordism.TwoBordism
import Canon.Manifold.HalfLine

/-!
# The inclusions of the faces of a bordism with corners

The boundary of a bordism `W` with corners from `S` to `T`, both bordisms from `M` to `N`, has a
horizontal part, a copy of the disjoint union of `S` and `T`, and a vertical part, a copy of the
disjoint union of the cylinders over `M` and `N`.  The two parts meet in the corners.

## Main definitions

* `Published2.TwoBordism.horizontalInclusion W`: the map `S ⊔ T → W`.
* `Published2.TwoBordism.verticalInclusion W`: the map `[0, 1] × M ⊔ [0, 1] × N → W`.
-/

noncomputable section

namespace Published2.TwoBordism

open BordismB Manifold

variable {m : ℕ} {M N : ClosedOrientedManifold m} {S T : BordismB M N}

/-- The **inclusion of the horizontal boundary** of a bordism `W` with corners from `S` to `T`: the
continuous map from the disjoint union of `S` and `T` to `W` which identifies `S` with the source
and `T` with the target of `W`.  On both summands it is the collar of the face at the height `0`.

See more: schommer-pries-thesis-2d-extended-tqft p.207 -/
def horizontalInclusion (W : BordismB.TwoBordism S T) : C(S.carrier ⊕ T.carrier, W.carrier) :=
  ⟨Sum.elim (fun p => W.sourceCollar (halfLineMk 0, p)) fun q => W.targetCollar (halfLineMk 0, q),
    (W.isLocalDiffeomorph_sourceCollar.contMDiff.continuous.comp (by fun_prop)).sumElim
      (W.isLocalDiffeomorph_targetCollar.contMDiff.continuous.comp (by fun_prop))⟩

/-- The **inclusion of the vertical boundary** of a bordism `W` with corners between bordisms from
`M` to `N`: the continuous map from the disjoint union of the cylinders over `M` and over `N` to `W`
which identifies them with the sides of `W`.  On both summands it is the collar of the side at the
height `0`.

See more: schommer-pries-thesis-2d-extended-tqft p.207 -/
def verticalInclusion (W : BordismB.TwoBordism S T) :
    C((cylinder M).carrier ⊕ (cylinder N).carrier, W.carrier) :=
  ⟨Sum.elim (fun p => W.inCollar (halfLineMk 0, p)) fun q => W.outCollar (halfLineMk 0, q),
    (W.isLocalDiffeomorph_inCollar.contMDiff.continuous.comp (by fun_prop)).sumElim
      (W.isLocalDiffeomorph_outCollar.contMDiff.continuous.comp (by fun_prop))⟩

end Published2.TwoBordism
