/-
Handle slides of oriented framed links.
-/
import Canon.Kirby.HandleSlide

/-!
# Handle slides of oriented framed links

A handle slide replaces a component `L_i` of a framed link by its band sum with a push-off of
another component `L_j`.  When the components carry orientations, or colours, one has to follow
them through the move: the new component takes the place of `L_i` and keeps the orientation of
`L_i`, and the band sum then runs along `L_j` in one of its two directions, according to whether
the orientations of `L_i` and `L_j` match along the band.

## Main definition

* `Published2.KirbyMoves.IsOrientedHandleSlide e i j L L'`: the oriented framed link `L'` arises
  from `L` by sliding the component `i` over the component `j`.
-/

open scoped Manifold

namespace Published2.KirbyMoves

variable {m n : ℕ}

/-- The oriented framed link `L'` in the 3-sphere arises from the oriented framed link `L` by
**sliding the component `L_i` over the component `L_j`**, where `e` says which component of `L`
becomes which component of `L'`.  Up to an isotopy of oriented links, `L'` is `L` with `L_i`
replaced by a band sum of `L_i` and a push-off of `L_j` along its framing.  All components keep
their orientations: the new component runs along `L_i` in the direction of `L_i`, while it may
follow `L_j` in either direction.

See more: gompf-scharlemann-thompson-property-2r p.3
See more: le-murakami-ohtsuki p.11
See more: bbc-spin-modular-categories p.20
Convention: handle addition and handle subtraction are both allowed; the isotopy respects the numbers and the orientations of the components. -/
def IsOrientedHandleSlide (e : Fin m ≃ Fin n) (i j : Fin m)
    (L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m)
    (L' : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) : Prop :=
  ∃ N : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n,
    Kirby.IsHandleSlideAt e i j L N ∧
    Kirby.Codirected (N.toLink.component (e i)) (L.toLink.component i) ∧
    N.toLink.IsotopicB L'.toLink ∧ N.framing = L'.framing

end Published2.KirbyMoves
