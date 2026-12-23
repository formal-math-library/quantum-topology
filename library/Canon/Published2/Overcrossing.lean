/-
The overcrossings of a component of a link in Euclidean 3-space.
-/
import Canon.Diagram.Projection

/-!
# Overcrossings of a link

A link in `ℝ³` is seen from above.  Going along one of its components, one passes now and then over
another branch of the link; these places are the overcrossings of the component.

## Main definitions

* `Published2.Overcrossing.overcrossings L i`: the parameters of the overcrossings of the `i`-th
  component of `L`.
-/

open scoped Manifold

namespace Published2.Overcrossing

variable {n : ℕ}

/-- The **overcrossings** of the `i`-th component of a link `L` in `ℝ³`: the parameters `s` of one
period, `0 ≤ s < 2π`, for which some point of the link, of this or of another component, has the
same vertical projection as the point `L i s` and lies below it.

See more: cdm-vassiliev-book p.21
See more: scharlemann-thin-position p.3
Convention: the vertical direction is the third coordinate axis, the link is seen from above, and the overcrossing branch is named by its parameter; the projection of the link need not be generic. -/
def overcrossings
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) (i : Fin n) :
    Set ℝ :=
  {s ∈ Set.Ico 0 (2 * Real.pi) |
    ∃ j t, Diagram.vertProj (L j t) = Diagram.vertProj (L i s) ∧ L j t 2 < L i s 2}

end Published2.Overcrossing
