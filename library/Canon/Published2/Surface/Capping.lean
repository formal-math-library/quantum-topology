/-
Capping the boundary circles of a surface with discs.
-/
import Mathlib.Analysis.Complex.Basic

/-!
# Capping boundary circles

A disc can be glued to each boundary circle of a surface `S`.  The result, the capped surface `Y`,
contains `S` and one closed disc for every circle, and `S` is what is left of `Y` when the open
discs are removed.

## Main definitions

* `Published2.Surface.IsCapping e D`: the inclusion `e : S → Y` and the discs `D i` exhibit `Y` as
  the surface `S` with discs glued to boundary circles.
* `Published2.Surface.cappedCircle e D i`: the boundary circle of `S` to which the disc `D i` is
  glued.
-/

open Metric Set Topology

namespace Published2.Surface

/-- The map `e : S → Y` and the discs `D i` exhibit `Y` as obtained from the surface `S` by
**capping boundary circles**, that is, by gluing a disc to each of them: `e` embeds `S` as a closed
subset of `Y`, the closed discs `D i '' closedBall 0 1` are disjoint and do not accumulate, and `S`
is the complement of the open discs `D i '' ball 0 1`.  The disc `D i` has the centre `D i 0`.

See more: kirillov-balsam-turaev-viro-extended-tqft p.22
See more: korkmaz-low-dimensional-homology p.4
Convention: stated for topological spaces, the surfaces being the case of interest; each disc is the unit disc in a copy of the plane that is open in `Y`, as a disc in a surface is; the boundary circles that get no disc stay in the boundary of `Y`. -/
structure IsCapping {ι S Y : Type*} [TopologicalSpace S] [TopologicalSpace Y] (e : S → Y)
    (D : ι → ℂ → Y) : Prop where
  /-- The surface is a closed part of the capped surface. -/
  isClosedEmbedding : IsClosedEmbedding e
  /-- The discs lie in open copies of the plane. -/
  isOpenEmbedding : ∀ i, IsOpenEmbedding (D i)
  /-- The closed discs are disjoint. -/
  disjoint : Pairwise fun i j => Disjoint (D i '' closedBall 0 1) (D j '' closedBall 0 1)
  /-- The closed discs do not accumulate, which is automatic for finitely many. -/
  locallyFinite : LocallyFinite fun i => D i '' closedBall 0 1
  /-- The surface is what is left when the open discs are removed. -/
  range_eq : range e = (⋃ i, D i '' ball 0 1)ᶜ

/-- The **capped circle** number `i`: the boundary circle of `S` to which the disc `D i` is glued.

See more: standard textbooks -/
def cappedCircle {ι S Y : Type*} (e : S → Y) (D : ι → ℂ → Y) (i : ι) : Set S :=
  e ⁻¹' (D i '' sphere 0 1)

end Published2.Surface
