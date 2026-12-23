/-
Good pairs of topological spaces.
-/
import Canon.Topology.DeformationRetract
import Mathlib.Topology.NhdsSet

/-!
# Good pairs

A pair of a space `X` and a subspace `A` is good if `A` is closed and some neighbourhood of `A` in
`X` deforms to it. The relative homology of a good pair is the reduced homology of the quotient
`X / A`.

## Main definition

* `Published3.IsGoodPair A`: the subset `A` of a space forms a good pair with it.
-/

open Topology

namespace Published3

/-- A topological space `X` and a subset `A` form a **good pair** if `A` is nonempty and closed, and
is a deformation retract of some neighbourhood of `A` in `X`.

See more: standard notion (Friedl, Algebraic Topology I–VI, §43.2, Definition; Møller, From singular chains to
Alexander Duality) -/
def IsGoodPair {X : Type*} [TopologicalSpace X] (A : Set X) : Prop :=
  A.Nonempty ∧ IsClosed A ∧
    ∃ U ∈ 𝓝ˢ A, IsDeformationRetract (Subtype.val ⁻¹' A : Set U)

end Published3
