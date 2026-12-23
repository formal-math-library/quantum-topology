/-
Isotopies of a topological space with compact support.
-/
import Canon.Published2.LevelIsotopy

/-!
# Isotopies with compact support

An isotopy of a topological space from the identity has compact support in a subset `V`, for example
in an open subset of the plane, if only points of some compact subset of `V` move.  Nothing is asked
to be smooth; for smooth isotopies of manifolds see
`Published2.AmbientIsotopy.IsCompactlySupportedIn`.
-/

namespace Published2.SupportedIsotopy

variable {X : Type*} [TopologicalSpace X]

/-- The maps `h t` of the space `X` to itself, one for each time `t` in `[0, 1]`, form an **isotopy
with compact support in** the subset `V` of `X`: they form an isotopy that starts at the identity,
and some compact subset of `V` contains every point that moves at some time.

See more: standard textbooks -/
def IsCompactlySupportedIn (h : unitInterval → X → X) (V : Set X) : Prop :=
  IsLevelIsotopy h ∧ h 0 = id ∧ ∃ K ⊆ V, IsCompact K ∧ ∀ t, ∀ x ∉ K, h t x = x

end Published2.SupportedIsotopy
