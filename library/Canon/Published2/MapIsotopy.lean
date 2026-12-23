/-
Ambient isotopy of maps.
-/
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.UnitInterval

/-!
# Ambient isotopy of maps

Two maps into a space `Y`, for instance two parametrised knots, are ambiently isotopic when an
isotopy of the whole space `Y`, starting at the identity, carries the one to the other, point by
point.  Nothing is asked to be smooth; the smooth relation is `Knot.SmoothAmbientIsotopic`.

## Main definitions

* `Published2.MapIsotopy.AmbientlyIsotopicRel Z f g`: the maps `f` and `g` are ambiently isotopic
  relative to the subset `Z` of their source.
-/

namespace Published2.MapIsotopy

variable {X Y : Type*} [TopologicalSpace Y]

/-- Two maps `f`, `g` from `X` to a topological space `Y` are *ambiently isotopic relative to the
subset* `Z` of `X` if there is an isotopy of `Y`, a family of homeomorphisms `H t : Y → Y` for
`0 ≤ t ≤ 1` that is continuous in the time and the point together, such that `H 0` is the identity,
every `H t` fixes the image of every point of `Z`, and `H 1 ∘ f = g`.

For `Z = ∅` the maps are *ambiently isotopic*.  Two parametrised knots, embeddings of the circle,
are ambient isotopic in this sense when the end of the isotopy carries the one parametrisation to
the other; no change of parameter is allowed.

See more: fnop-foundations-four-manifolds p.15
Convention: the source writes the condition on `Z`, a subset of the source `X`, as if `X` lay in `Y`; here the points `f z` are fixed.  The maps `f` and `g` are any maps, continuous or not. -/
def AmbientlyIsotopicRel (Z : Set X) (f g : X → Y) : Prop :=
  ∃ H : unitInterval → Y ≃ₜ Y, Continuous (fun p : unitInterval × Y => H p.1 p.2) ∧
    H 0 = Homeomorph.refl Y ∧ (∀ t, ∀ z ∈ Z, H t (f z) = f z) ∧ H 1 ∘ f = g

end Published2.MapIsotopy
