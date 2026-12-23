/-
The diagonals of a power of a space that belong to crossingless matchings, and Khovanov's model of
the (n, n) Springer fibre.
-/
import Canon.Khovanov.ArcAlgebra.Closure
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Group.BallSphere

/-!
# The diagonals of crossingless matchings

A crossingless matching `a` of `2 n` points singles out the sequences of `2 n` points of a space
`X` that agree at the two ends of every arc of `a`. For the two-sphere these subspaces are products
of `n` spheres; their union over all crossingless matchings is Khovanov's topological model of the
`(n, n)` Springer fibre.

## Main definitions

* `Published3.matchingDiagonal X a`: the diagonal `S_a` of a matching `a`.
* `Published3.matchingDiagonals X B`: the union of the diagonals of the matchings in `B`.
* `Published3.sphereDiagonals n`: the union `S̃` over all matchings, for the two-sphere.
* `Published3.matchingAntidiagonal X a`, `Published3.sphereAntidiagonals n`: the same with antipodal
  points at the two ends of every arc.
-/

namespace Published3

open KhovanovArc

variable {n : ℕ}

/-- The **diagonal** `S_a` of a crossingless matching `a` of `2 n` points: the sequences
`(x₀, …, x₂ₙ₋₁)` of points of `X` with `xᵢ = xⱼ` whenever `i` and `j` are the ends of an arc of `a`.

See more: khovanov-crossingless-matchings-cohomology p.3
Convention: the two-sphere of the source is any type `X`; the points are numbered from `0`. -/
def matchingDiagonal (X : Type*) (a : Matching n) : Set (Fin (2 * n) → X) :=
  {x | ∀ i, x (a.partner i) = x i}

/-- The **union of the diagonals** `S_b` over the crossingless matchings `b` of a set `B`. For the
matchings `b < a` of a total order it is the space `S_{<a}`, for those with `b ≤ a` it is `S_{≤a}`.

See more: khovanov-crossingless-matchings-cohomology p.7
Convention: the set `B` of matchings is arbitrary; the two-sphere is any type `X`. -/
def matchingDiagonals (X : Type*) (B : Set (Matching n)) : Set (Fin (2 * n) → X) :=
  ⋃ b ∈ B, matchingDiagonal X b

/-- **Khovanov's space** `S̃`: the union, in the product of `2 n` two-spheres, of the diagonals of
all crossingless matchings of `2 n` points.

See more: khovanov-crossingless-matchings-cohomology p.3
Convention: the two-sphere is the unit sphere of three-dimensional Euclidean space; `S̃` has the topology of a subspace of the product. -/
def sphereDiagonals (n : ℕ) :
    Set (Fin (2 * n) → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
  matchingDiagonals _ (Set.univ : Set (Matching n))

/-- The **antidiagonal** of a crossingless matching `a` of `2 n` points: the sequences
`(x₀, …, x₂ₙ₋₁)` of points of `X` with `xⱼ = -xᵢ`, antipodal points, whenever `i` and `j` are the
ends of an arc of `a`.

See more: S. M. Wehrli, A remark on the topology of (n,n) Springer varieties
See more: abouzaid-smith-khovanov-homology-floer p.29
Convention: `X` is any type with an involution `x ↦ -x`, in the source the projective line with `z ↦ -1/z̄`, that is, the two-sphere with its antipodal map; the orientation is not recorded: it is that of the coordinates of odd number, which are free. -/
def matchingAntidiagonal (X : Type*) [InvolutiveNeg X] (a : Matching n) : Set (Fin (2 * n) → X) :=
  {x | ∀ i, x (a.partner i) = -x i}

/-- The **union of the antidiagonals** of all crossingless matchings of `2 n` points, in the product
of `2 n` two-spheres.

See more: abouzaid-smith-khovanov-homology-floer p.29
Convention: the projective line is the unit sphere of three-dimensional Euclidean space, with the antipodal map `x ↦ -x`; the union has the topology of a subspace of the product. -/
def sphereAntidiagonals (n : ℕ) :
    Set (Fin (2 * n) → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
  ⋃ a : Matching n, matchingAntidiagonal _ a

end Published3
