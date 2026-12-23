/-
Khovanov's chain map for the first Reidemeister move.
-/
import Canon.Khovanov.BasepointAction
import Canon.Khovanov.Resolution
import Canon.Khovanov.SplitOff

/-!
# The chain map of the first Reidemeister move

Let a link diagram have a curl whose crossing is positive.  The 0-smoothing of this crossing cuts
off the loop of the curl as a small circle, and the 1-smoothing opens the curl and leaves the
diagram without it.  Khovanov's proof of invariance under the first Reidemeister move compares the
complexes of the two diagrams by a chain map `ρ₁` from the diagram without the curl to the diagram
with it, which is defined here.

## Main definitions

* `Published3.Khovanov.curlMap R h₁ h₂`: the chain map `ρ₁` for the curl at a dart `d`.
-/

namespace Published3.Khovanov

open Diagram KhovanovB

universe u

variable (R : Type u) [CommRing R] {D : PD} {d : D.Dart}

/-- **Khovanov's chain map `ρ₁` of the first Reidemeister move.**  The diagram `D` has a curl with a
positive crossing: the arc that leaves the crossing of `d` at `d` returns to it at the next dart,
and `d` lies on the under strand.  The map leads from the chains of the diagram without the curl,
which is the 1-smoothing of the crossing, to the chains of `D` over the states with the
0-smoothing of the crossing.  Such a state has the circles of the diagram without the curl and the
small circle of the curl.  A chain `z` goes to `z ⊗ x - (x z) ⊗ 1`, where the second factor is the
label of the small circle and `x z` is `z` multiplied by `x` on the circle through the place of the
curl.  So on the labels of these two circles the map is `1 ↦ 1 ⊗ x - x ⊗ 1` and `x ↦ x ⊗ x`, and
the labels of the other circles are kept.

See more: plamenevskaya-transverse-knots-khovanov p.7
See more: rasmussen-slice-genus p.15
Convention: the labels `1` and `x` are the source's `v₊` and `v₋`; a curl is named by the dart at which its loop leaves the crossing counterclockwise, and it is positive, the source's left-hand curl, when this dart is on the under strand. -/
def curlMap (_hd : D.edge d = D.rot d) (_hu : D.isOver d = false) :
    (EnhancedState (D.resolve d.1 true) → R) →ₗ[R] (EnhancedState D → R) :=
  (splitOff R D d.1 d true - splitOff R D d.1 d false ∘ₗ basepointMap R D (D.edgeOf d)) ∘ₗ
    resolveIncl R D d.1 true

end Published3.Khovanov
