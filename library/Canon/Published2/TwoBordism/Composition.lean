/-
Composing a bordism with corners with isomorphisms of its source and its target.
-/
import Canon.Bordism.TwoMappingCylinder
import Canon.Published2.Bordism.Iso

/-!
# Composition of a bordism with corners with isomorphisms

An isomorphism of bordisms is a bordism with corners, its mapping cylinder.  The composite with
another one needs no gluing: the source or the target is read through the isomorphism.

## Main definitions

* `Published2.TwoBordism.precomp φ W`: the isomorphism `φ : S' ≅ S` followed by `W` from `S` to `T`.
* `Published2.TwoBordism.postcomp W ψ`: `W` from `S` to `T` followed by the isomorphism
  `ψ : T ≅ T'`.
-/

noncomputable section

namespace Published2.TwoBordism

open BordismB

variable {m : ℕ} {M N : ClosedOrientedManifold m} {S S' T T' : BordismB M N}

/-- The **composite of an isomorphism with a bordism with corners**: for an isomorphism `φ` from the
bordism `S'` to the bordism `S` and a bordism `W` with corners from `S` to `T`, the bordism from
`S'` to `T` with the manifold of `W`, in which the point `p` of `S'` is the point `φ p` of the
source of `W`.

See more: standard textbooks
Convention: the isomorphism comes first; it acts as its mapping cylinder. -/
def precomp (φ : Bordism.Iso S' S) (W : BordismB.TwoBordism S T) : BordismB.TwoBordism S' T :=
  W.relabelSource (CollarDiffeo.toDiffeomorph φ) (CollarDiffeo.preserves φ)
    (CollarDiffeo.inCollar φ) (CollarDiffeo.outCollar φ)

/-- The **composite of a bordism with corners with an isomorphism**: for a bordism `W` with corners
from `S` to `T` and an isomorphism `ψ` from the bordism `T` to the bordism `T'`, the bordism from
`S` to `T'` with the manifold of `W`, in which the point `ψ q` of `T'` is the point `q` of the
target of `W`.

See more: standard textbooks
Convention: the isomorphism comes last; it acts as its mapping cylinder. -/
def postcomp (W : BordismB.TwoBordism S T) (ψ : Bordism.Iso T T') : BordismB.TwoBordism S T' :=
  W.relabelTarget (CollarDiffeo.toDiffeomorph ψ) (CollarDiffeo.preserves ψ)
    (CollarDiffeo.inCollar ψ) (CollarDiffeo.outCollar ψ)

end Published2.TwoBordism
