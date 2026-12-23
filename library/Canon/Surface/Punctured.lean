/-
Surfaces of finite type presented as a closed surface with finitely many points removed.
-/
import Canon.Surface.Basic
import Mathlib.Data.Set.Card
import Mathlib.Topology.Maps.Basic

/-!
# Punctured surfaces

A surface of finite type without boundary is a closed surface with finitely many points, its
punctures, removed.  Statements that speak of the individual punctures, of small loops around
one of them or of a number attached to each of them, need the closed surface and not only the
homeomorphism type of its complement.  Here the closed surface `Sbar` is a space of its own and
the punctured surface `S` comes with its inclusion `ι : S → Sbar`; the punctures are the points
of `Sbar` that `ι` misses.

## Main definitions

* `Surface.IsPuncturedSurface ι g p`: the map `ι : S → Sbar` presents `S` as a closed surface of
  genus `g` with `p` points removed.
-/

namespace Surface

variable {S Sbar : Type*} [TopologicalSpace S] [TopologicalSpace Sbar]

/-- The map `ι : S → Sbar` presents `S` as a surface of finite type without boundary, of genus
`g` with `p` punctures, and `Sbar` as the completion of `S`, the surface with the punctures
filled in: the space `Sbar` is a closed connected orientable surface of genus `g`, the map `ι`
is a homeomorphism of `S` onto an open subset of `Sbar`, and exactly `p` points of `Sbar` lie
outside this subset.  These `p` points are the punctures of `S`.

For `p = 0` the map `ι` is a homeomorphism and `S` is itself closed.  The space `S` then has
type `(g, 0, p)` in the sense of `Surface.IsOfType`, and every space of that type is presented
in this way inside the standard closed surface of genus `g`.

See more: abdiel-frohman-frobenius p.1
See more: clay-rolfsen-ordered-groups p.94
See more: standard textbooks
Convention: the surface `S` comes with the map `ι` into its completion `Sbar`, its punctures the points outside the image; connected, no boundary, genus and number of punctures given, `p = 0` allowed; that `Sbar` can be oriented is part of `Surface.IsOfType`, a chosen orientation being an argument of its own. -/
def IsPuncturedSurface (ι : S → Sbar) (g p : ℕ) : Prop :=
  IsOfType Sbar g 0 0 ∧ Topology.IsOpenEmbedding ι ∧ (Set.range ι)ᶜ.Finite ∧
    (Set.range ι)ᶜ.ncard = p

end Surface
