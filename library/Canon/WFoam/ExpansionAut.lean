import Canon.WFoam.Expansion
import Canon.WFoam.VertexAut

/-!
# The tangential automorphism attached to an expansion of w-tangled foams

Bar-Natan and Dancso, *Finite type invariants of w-knotted objects II*, put the group-like,
v-small homomorphic expansions of w-tangled foams in correspondence with the solutions of the
Kashiwara–Vergne equations: an expansion goes to the tangential automorphism attached to its
value on the vertex.

## Main definitions

* `WFoamB.IsExpansionAut K o Z L`: `F = exp L` is attached to the expansion `Z`.
-/

namespace WFoamB

variable (K : Type*) [Field K] [CharZero K] (o : Bool)

/-- `F = exp L` is the **tangential automorphism attached to the expansion** `Z` of the w-tangled
foams (`o = false`) or of the orientable ones (`o = true`): `F = e^{D²¹}` for the value
`V = e^b e^{uD}` of `Z` on the vertex. The bijection from the v-small, group-like homomorphic
expansions to the solutions of the Kashiwara–Vergne equations sends `Z` to this `F`.

See more: bar-natan-dancso-w-knotted-ii p.45
See more: bar-natan-dancso-w-knotted-ii p.47
Convention: F is given by the tangential derivation L with F = exp L; Z is any family of maps from the foams of each skeleton to sequences of arrow diagrams, in the source a homomorphic expansion; K is a field of characteristic zero. -/
def IsExpansionAut (Z : ∀ α : (foamSig o).Kind, (foam o).Obj α → ∀ m, ArrowSpace K o α m)
    (L : KV.tder K 2) : Prop :=
  ∃ V : GradedCompletion (ArrowAlgebra.degreePart K 2),
    ArrowSpace.IsVertexValue K o Z V ∧ IsVertexTangentialAut V L

end WFoamB
