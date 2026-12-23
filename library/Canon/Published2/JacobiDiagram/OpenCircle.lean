import Canon.Lemmas.Jacobi.CloseStrands
import Canon.Lemmas.Links2.JacobiDiagram.CutCircle

/-!
# Opening a circle of the skeleton

Closing an interval of a skeleton into a circle gives a map between the spaces of Jacobi diagrams
on the two skeletons.  If all other components are circles, as for the closure of a long knot, this
map is an isomorphism.  Its inverse cuts the circle at any place.

## Main definition

* `Published2.JacobiDiagram.openCircle k κ x`: the isomorphism from the diagrams with a circle at
  `x` to the diagrams with an interval at `x`.
-/

noncomputable section

namespace Published2.JacobiDiagram

open Jacobi Jacobi.TangleSpace

/-- **Opening a circle of the skeleton**: the isomorphism from the space of Jacobi diagrams on a
skeleton of circles to the space of Jacobi diagrams on the skeleton in which the circle `x` has
been cut open into an interval.  It sends the class of a diagram to the class of the same diagram,
the circle `x` being cut at any point that is not a vertex, and it is inverse to the map induced
by closing the interval `x` into a circle.

See more: cdm-vassiliev-book p.160
See more: bar-natan-le-thurston-wheels p.8
Convention: beside the circles there may be colours of free legs with link relations, which the sources trade for circles; every component of a diagram has a leg; `2` is invertible in the ring of coefficients, where the sources have a field of characteristic zero. -/
def openCircle (k : Type*) [CommRing k] [Invertible (2 : k)] {S : Type} [DecidableEq S]
    (κ : S → SiteKind) (x : S) (hx : κ x = SiteKind.circle)
    (hκ : ∀ t, t ≠ x → κ t = SiteKind.circle ∨ κ t = SiteKind.circledAsterisk) :
    TangleSpace k κ ≃ₗ[k] TangleSpace k (Function.update κ x SiteKind.interval) :=
  LinearEquiv.ofLinearMap
    (cutCircle hx (Function.update_self x _ κ) hκ fun _ ht => Function.update_of_ne ht _ κ)
    (closeStrands k (Function.update κ x SiteKind.interval) κ fun t => by
      by_cases ht : t = x
      · subst ht
        exact Or.inr ⟨Function.update_self t _ κ, hx⟩
      · exact Or.inl (Function.update_of_ne ht _ κ).symm)
    (hom_ext fun D => by
      rw [LinearMap.comp_apply, closeStrands_of, cutCircle_of, LinearMap.id_apply])
    (hom_ext fun D => by
      rw [LinearMap.comp_apply, cutCircle_of, closeStrands_of, LinearMap.id_apply])

end Published2.JacobiDiagram

end
