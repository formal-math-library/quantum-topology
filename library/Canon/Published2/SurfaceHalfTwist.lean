/-
Half twists of a surface that turn a piece of it by half a turn.
-/
import Canon.Published2.DehnTwist.Band

/-!
# Half twists of a surface

Let disjoint annular bands cut a piece off a surface, and let the piece have a symmetry of order two
that turns each of its boundary circles by half a turn.  The half twist is this symmetry on the
piece, it undoes the turn across the bands, and it fixes the rest of the surface.

* For a disc with two marked points, which the symmetry exchanges, it is the half twist about the
  curve that surrounds the two points.
* A row of handles can be turned like this: the handles in the row change places, the first with the
  last.  The `n`-th power of the half twist turns the row by `n` half turns.

The square of a half twist is the product of the Dehn twists along the bands.

## Main definition

* `Published2.SurfaceHalfTwist.IsHalfTwist b f X F`: the homeomorphism `F` is the half twist along
  the bands `b` that turns the piece `X`.
-/

open scoped Manifold ContDiff
open Set Published2.DehnTwist

namespace Published2.SurfaceHalfTwist

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S]

/-- The homeomorphism `F` of the connected surface `S` is a **half twist** along the disjoint
annular bands `b 0, …, b n`, which turns by half a turn the closed piece `X` that they cut off.

The piece meets each band in its upper boundary circle, and these circles are the boundary of the
piece.  On the piece `F` has order two.  The circle at height `t` of a band is turned by the angle
`π f(t)`, where the angle function `f` rises from `0` to `1`: so the boundary circles of the piece
are turned by half a turn, and the lower boundary circles of the bands are fixed.  Every point off
the piece and the bands is fixed.

Original citation: Farb, Margalit, A Primer on Mapping Class Groups.
See more: standard notion (Margalit, McCammond, Geometric presentations for the pure braid group,
arXiv:math/0603204, Definition 1.1; Lentner, Mierach, Schweigert, Sommerhäuser, Hochschild
Cohomology, Modular Tensor Categories, and Mapping Class Groups I, arXiv:2003.06527, for the half
twist about a curve around two marked points)
Convention: the piece is any one with a symmetry that turns its boundary circles by half a turn, so it may have handles and several boundary circles; the direction of the turn is that of the parametrisations of the bands; marked points play no role here. -/
structure IsHalfTwist {n : ℕ} (b : Fin (n + 1) → AnnularBand I S) (f : Profile) (X : Set S)
    (F : S ≃ₜ S) : Prop where
  /-- The surface is connected. -/
  connected : ConnectedSpace S
  /-- The bands are disjoint. -/
  disjoint : Pairwise fun i j => Disjoint (range (b i)) (range (b j))
  /-- A band meets the piece in its upper boundary circle. -/
  mem_iff : ∀ i z t, b i (z, t) ∈ X ↔ t = 1
  /-- The boundary of the piece consists of upper boundary circles of the bands. -/
  frontier_subset : frontier X ⊆ ⋃ i, range fun z => b i (z, 1)
  /-- The circle at height `t` of a band is turned by the angle `π f(t)`. -/
  apply_band : ∀ i z t, F (b i (z, t)) = b i (z * Circle.exp (Real.pi * f t), t)
  /-- On the piece the homeomorphism has order two. -/
  apply_apply : ∀ x ∈ X, F (F x) = x
  /-- The points off the piece and the bands are fixed. -/
  apply_eq_self : ∀ x ∉ X, (∀ i, x ∉ range (b i)) → F x = x

end Published2.SurfaceHalfTwist
