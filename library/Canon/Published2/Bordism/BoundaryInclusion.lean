/-
The inclusion of the two ends into a bordism.
-/
import Canon.Bordism.Ends

/-!
# The inclusion of the boundary of a bordism

The boundary of a bordism `W` from `M` to `N` is a copy of the disjoint union of `M` and `N`.  The
maps `M → W ← N` that identify the two ends with parts of the boundary belong to the data of a
bordism; together they are one map `M ⊔ N → W`.

## Main definition

* `Published2.Bordism.boundaryInclusion W`: the map `M ⊔ N → W`.
-/

noncomputable section

namespace Published2.Bordism

open BordismB

/-- The **inclusion of the boundary** of a bordism `W` from `M` to `N`: the continuous map from
the disjoint union of `M` and `N` to `W` which takes a point of `M` to the corresponding point of
the incoming boundary, and a point of `N` to the corresponding point of the outgoing boundary.  On
both summands it is the collar of the end at the height `0`.

See more: kock-frobenius-algebras-2d-tqft-notes p.7
See more: carqueville-runkel-introductory-lectures-tqft p.9 -/
def boundaryInclusion {m : ℕ} {M N : ClosedOrientedManifold m} (W : BordismB M N) :
    C(M.carrier ⊕ N.carrier, W.carrier) :=
  ⟨Sum.elim W.inEnd W.outEnd, W.inEnd.continuous.sumElim W.outEnd.continuous⟩

end Published2.Bordism
