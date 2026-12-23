import Canon.Cluster.Scattering.Consistent
import Mathlib.Algebra.BigOperators.Finprod

/-!
# Wall crossings of scattering diagrams and their products

Three notions of Gross, Hacking, Keel and Kontsevich for scattering diagrams: the automorphism that
belongs to a crossing of a wall, the product of the automorphisms of several crossings in the order
of time, and the product of the functions of the walls through a point, by which equivalent
diagrams are recognised. The automorphisms are those of the quantum torus, with a quantum parameter
`q`, as in the work of Davison and Mandel; for `q = 1` they are the classical ones.

## Main definitions

* `Published3.Cluster.wallAutomorphism`: the automorphism of a crossing of a wall.
* `Published3.Cluster.crossingProduct`: the ordered product of a list of crossings.
* `Published3.Cluster.wallProductAt`: the product of the functions of the walls through a point.
-/

namespace Published3.Cluster

open _root_.Cluster

variable {ι : Type*} [Fintype ι] {ex : Finset ι} {B : Matrix ι ex ℤ} {k : Type*} [CommRing k]

/-- The **wall-crossing automorphism** of the wall `W`, with normal `n` and function `f`, for a path
that crosses the wall with a velocity on which `n` has the sign `σ`. It multiplies every monomial
`z ^ m` by a power series in the monomial `X` of exponent `p*(n)`, which depends on the height
`s = ⟨n, m⟩` alone. For the quantum parameter `1` the series is `f ^ (-σ s)`. In general the factors
`f (X)` of the power are replaced by `f (q ^ (-1) X), f (q ^ (-3) X), …` for `s > 0`, and by
`f (q X), f (q ^ 3 X), …` for `s < 0`, where `z ^ m * X = q ^ s • z ^ (m + p*(n))`.

The automorphism is given by the images of the monomials: the coefficient of the image of `z ^ m` at
`ν` is that of `z ^ (m + p*(ν))`.

See more: ghkk-canonical-bases-cluster p.19
See more: ghkk-canonical-bases-cluster p.21
See more: Davison, Mandel, Strong positivity for quantum theta bases of quantum cluster algebras (2021), Section 2
Convention: fixed data with all multipliers `1`, so that `n` generates its ray in `N°`; the sign `σ` is that of the velocity on `n`, so the exponent `ε` of the source is `-σ`; the sign `0`, of a path that touches the wall, is not used. -/
noncomputable def wallAutomorphism [DecidableEq ι] (W : Wall B k) (q : kˣ) (σ : SignType) :
    (ι → ℤ) → MvPowerSeries ex k :=
  W.crossing q σ

/-- The **path-ordered product** of a finite sequence of wall crossings: the composite of their
wall-crossing automorphisms, the first crossing being applied first. A crossing is a wall together
with the sign of the velocity of the path on the normal of the wall.

See more: ghkk-canonical-bases-cluster p.21
Convention: the automorphisms are those of `Published3.Cluster.wallAutomorphism`, with a quantum parameter `q`, given by the images of the monomials. -/
noncomputable def crossingProduct [DecidableEq ι] (q : kˣ) (l : List (Wall B k × SignType)) :
    (ι → ℤ) → MvPowerSeries ex k :=
  l.foldl (fun Θ x => crossingComp B (wallAutomorphism x.1 q x.2) Θ) fun _ => 1

/-- The **product of the functions of all walls through the point** `x` of a scattering diagram, to
the order `N`: the finitely many walls that are non-trivial to the order `N` are counted. For a
general point `x` all these walls have the same normal, and the product is, up to terms of degree
greater than `N`, the function of the element `g_x` of the source. Two diagrams are equivalent when
these products agree at all general points and to all orders.

See more: ghkk-canonical-bases-cluster p.21
Convention: the functions are power series in the monomial of exponent `p*(n)`, for the normal `n` of the wall; at a point on walls with different normals, which is not general, the same formula is used and has no meaning. -/
noncomputable def wallProductAt (𝔇 : ScatteringDiagram B k) (N : ℕ) (x : ι → ℝ) : PowerSeries k :=
  ∏ᶠ W ∈ {W | W ∈ 𝔇.walls ∧ W.NontrivialAt N ∧ x ∈ W.support}, W.series

end Published3.Cluster
