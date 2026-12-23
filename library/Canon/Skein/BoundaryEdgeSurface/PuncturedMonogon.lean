/-
Punctured monogons: the disc with holes and one boundary edge on its outer circle.
-/
import Canon.Skein.BoundaryEdgeSurface
import Mathlib.Analysis.Complex.Basic

/-!
# Punctured monogons

The disc with `n` holes `D(n)` is the closed unit disc with `n` pairwise disjoint open discs
removed.  The `n`-th punctured monogon `m_n = (D(n), {a})` is the marked surface whose surface is
`D(n)` and whose only boundary edge `a` is an arc of the outer boundary circle; `m_0` is the
monogon, a disc with one boundary edge, and `m_1` is an annulus with one boundary edge.

The model of `D(n)` is a subset of the complex plane.  A marked surface, in the sense of
`Skein.BoundaryEdgeSurface`, is an `n`-th punctured monogon when its surface is homeomorphic to
such a model, for some position of the holes, by a homeomorphism that carries its boundary edge
into the unit circle.

## Main definitions

* `Skein.IsHoleConfiguration c r`: the closed discs with centres `c i` and radii `r i` are
  holes in the unit disc: they have positive radii, lie in the open unit disc and are pairwise
  disjoint.
* `Skein.discWithHoles c r`: the closed unit disc without the open discs with centres `c i` and
  radii `r i`.
* `Skein.BoundaryEdgeSurface.IsPuncturedMonogon M n`: the marked surface `M` is an `n`-th
  punctured monogon.
-/

open Metric
open scoped Manifold ContDiff

namespace Skein

/-- The family of closed discs of the complex plane with centres `c i` and radii `r i` is a
configuration of holes in the unit disc: each radius is positive, each closed disc lies in the
open unit disc, and two different closed discs of the family are disjoint. -/
def IsHoleConfiguration {ι : Type*} (c : ι → ℂ) (r : ι → ℝ) : Prop :=
  (∀ i, 0 < r i ∧ closedBall (c i) (r i) ⊆ ball 0 1) ∧
    Pairwise fun i j => Disjoint (closedBall (c i) (r i)) (closedBall (c j) (r j))

/-- The closed unit disc of the complex plane without the open discs with centres `c i` and
radii `r i`. -/
def discWithHoles {ι : Type*} (c : ι → ℂ) (r : ι → ℝ) : Set ℂ :=
  closedBall 0 1 \ ⋃ i, ball (c i) (r i)

namespace BoundaryEdgeSurface

variable {S : Type*} [TopologicalSpace S] [T2Space S] [CompactSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] {A : Set (Set S)}

/-- The marked surface `M`, with surface `S` and set `A` of boundary edges, is an `n`-th
**punctured monogon** `m_n = (D(n), {a})`.  It has exactly one boundary edge, and there are a
configuration of `n` holes in the unit disc and a homeomorphism from `S` onto the closed unit
disc without these `n` open discs, the disc with `n` holes `D(n)`, which carries the boundary
edge into the unit circle, the outer boundary circle of `D(n)`.  For `n = 0` the surface is
homeomorphic to the closed disc.

See more: korinman-stated-skein-survey p.3
See more: costantino-le-stated-skein p.44
See more: korinman-stated-skein-survey p.3
Convention: the n removed open discs have pairwise disjoint closures that lie in the open unit disc, so that D(n) has n + 1 boundary circles; a marked surface is an n-th punctured monogon when some homeomorphism of its surface onto such a D(n) carries its only boundary edge into the outer circle. -/
def IsPuncturedMonogon (M : BoundaryEdgeSurface S A) (n : ℕ) : Prop :=
  (∃ a, A = {a}) ∧ ∃ (c : Fin n → ℂ) (r : Fin n → ℝ) (h : S ≃ₜ discWithHoles c r),
    IsHoleConfiguration c r ∧ ∀ (a : A) (t : unitInterval), ‖(h (M.param a t) : ℂ)‖ = 1

end BoundaryEdgeSurface

end Skein
