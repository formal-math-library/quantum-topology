/-
Surgery on a space along 2-spheres: cutting along the spheres and capping off by balls.
-/
import Canon.Manifold3.CutAlong
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Surgery along 2-spheres

Disjoint 2-spheres in a 3-manifold `M` are removed by surgery: `M` is cut along the spheres, and
every sphere in the boundary of the result that comes from the cut is capped off by a ball. This
undoes connected sums, and it is how a 3-manifold is decomposed into prime ones.

As for the cut along a surface (`Manifold3.IsCutAlong`) the spheres are given by the subset of `M`
that they form, and surgery is a relation between this subset and the spaces that result.

## Main definition

* `Published3.IsSphereSurgery S N`: the space `N` is obtained by surgery along the 2-spheres that
  form the set `S`.
-/

open Metric Set Topology

namespace Published3

variable {M : Type*} [TopologicalSpace M]

/-- The space `N` is obtained from the 3-dimensional space `M` by **surgery along 2-spheres**, the
components of the subset `S` of `M`: `M` is cut along `S`, and the new boundary spheres are capped
off by 3-balls.

In detail, there are a subset `X` of `M`, which is `M` cut along `S` (`Manifold3.IsCutAlong`), and
closed embeddings into `N` of `X` and of a disjoint union of finitely many closed balls. Together
they cover `N`. The part that they have in common consists of the boundary spheres of the balls on
the one hand and of the frontier of `X` in `M` on the other hand, which is where `M` was cut. So
`S` is a disjoint union of finitely many 2-spheres, each with a product neighbourhood, and there
are two balls for each sphere, one on either side.

See more: bcgp-non-semisimple-tqft p.4
See more: detcherry-kalfagianni-yang-tv-volume p.19
See more: detcherry-kalfagianni-yang-tv-volume p.4
Convention: the spheres are given by their union `S`; they have product neighbourhoods as in `Manifold3.IsCutAlong`; `N` is any space homeomorphic to the result. Stated for every space `M`; only near `S` it has to be a 3-manifold. -/
def IsSphereSurgery (S : Set M) (N : Type*) [TopologicalSpace N] : Prop :=
  ∃ (X : Set M) (n : ℕ) (j : X → N)
    (b : Fin n × closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 → N),
    Manifold3.IsCutAlong S X ∧ IsClosedEmbedding j ∧ IsClosedEmbedding b ∧
      range j ∪ range b = univ ∧
      range j ∩ range b = b '' {p | ‖(p.2 : EuclideanSpace ℝ (Fin 3))‖ = 1} ∧
      range j ∩ range b = j '' (Subtype.val ⁻¹' frontier X)

end Published3
