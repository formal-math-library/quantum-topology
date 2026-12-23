/-
The writhe of an oriented framed link.
-/
import Canon.Knot.IntFramed
import Canon.Knot.LinkingNumber

/-!
# The writhe of an oriented framed link

The writhe of a link diagram is the sum of the signs of its crossings.  It depends only on the
framed oriented link that the diagram presents: it is the sum of the framings of the components and
of twice the linking numbers of the pairs of components, that is, the sum of all entries of the
linking matrix.

## Main definition

* `Published2.FramedLink.writhe L σ`: the writhe of the framed link `L` with the orientation `σ`.
-/

open scoped Manifold
open Metric

noncomputable section

namespace Published2.FramedLink

variable {n : ℕ}

/-- The *writhe* of the framed link `L` of the 3-sphere with the orientation `σ`.  The components of
`L` are parametrised, and the `i`-th component is oriented by its parametrisation if `σ i = 1` and
against it if `σ i = -1`.  With `b` the linking matrix of `L`, which has the framings on the
diagonal, the writhe is `∑ i, ∑ j, σ i * σ j * b i j`: the sum of the framings and of twice the
linking numbers of the pairs of components so oriented.

See more: lmv-knots-links-branes p.18
Convention: the framings are integers and the orientation is given by signs relative to the parametrisation; the source's case is `σ = 1`. -/
def writhe (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    (σ : Fin n → ℤˣ) : ℤ :=
  ∑ i, ∑ j, σ i * σ j * L.toLink.linkingMatrix L.framing i j

end Published2.FramedLink
