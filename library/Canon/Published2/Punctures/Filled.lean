import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Topology.Constructions
import Mathlib.Topology.Maps.Basic
import Mathlib.Topology.Sets.Opens

/-!
# Filling in the punctures of a space

A puncture of a surface `X` is an end of `X` that looks like a disc without its centre: there is a
coordinate `z` with `0 < ‖z‖ < 1` around the puncture, and the value `z = 0` is missing.  The
punctures are filled in by gluing a disc onto each of these ends, which adds the missing centres.

The coordinates take values in a normed space `E`: the complex plane for a Riemann surface, the
real plane for a surface, and `ℝⁿ` for a manifold of dimension `n`.

## Main definitions

* `Published2.Punctures E X ι`: punctures of `X` indexed by `ι`, with coordinates around them.
* `Published2.Punctures.Filled P`: the space `X` with the punctures filled in.
* `Published2.Punctures.inclusion P`: the inclusion of `X` in it.
* `Published2.Punctures.disc P i`: the disc glued onto the end at the puncture `i`.
* `Published2.Punctures.point P i`: the point added at the puncture `i`, the centre of this disc.
-/

open Metric TopologicalSpace Topology

namespace Published2

/-- The open unit ball of `E` without its centre. -/
def puncturedBall (E : Type*) [NormedAddCommGroup E] : Opens E :=
  ⟨{v | v ≠ 0 ∧ ‖v‖ < 1}, isOpen_ne.inter (isOpen_lt continuous_norm continuous_const)⟩

/-- *Punctures* of the space `X`, indexed by `ι`, with a coordinate around each of them.  The
coordinate around the puncture `i` identifies the open unit ball of `E` without its centre with an
open subset of `X`; the subsets for different punctures are disjoint.  The centre is missing in
`X`: the points whose coordinate `v` satisfies `0 < ‖v‖ ≤ r` form a closed subset of `X` for each
`r < 1`.

See more: standard textbooks
Convention: a coordinate around each puncture is part of the data; there may be any number of punctures, and the dimension is that of `E`, two for a surface. -/
structure Punctures (E X ι : Type*) [NormedAddCommGroup E] [TopologicalSpace X] where
  /-- The point of `X` with a given coordinate at a puncture. -/
  chart : ι → puncturedBall E → X
  /-- The coordinates identify the punctured ball with an open subset of `X`. -/
  isOpenEmbedding_chart : ∀ i, IsOpenEmbedding (chart i)
  /-- The neighbourhoods of different punctures are disjoint. -/
  disjoint_range_chart : Pairwise fun i j => Disjoint (Set.range (chart i)) (Set.range (chart j))
  /-- The centre is missing in `X`. -/
  isClosed_image_chart : ∀ i, ∀ r < 1, IsClosed (chart i '' {v | ‖v.1‖ ≤ r})

namespace Punctures

variable {E X ι : Type*} [NormedAddCommGroup E] [TopologicalSpace X] (P : Punctures E X ι)

/-- The space `X` with its punctures filled in: a disc is glued onto the end at each puncture.  It
is the quotient space of the disjoint union of `X` and of one open unit ball for each puncture, in
which a point `v ≠ 0` of the ball for the puncture `i` is identified with the point of `X` whose
coordinate at this puncture is `v`.

See more: standard textbooks -/
abbrev Filled : Type _ :=
  Quot fun a b : X ⊕ (_ : ι) × ball (0 : E) 1 => ∃ (i : ι) (v : puncturedBall E),
    a = Sum.inl (P.chart i v) ∧ b = Sum.inr ⟨i, v.1, mem_ball_zero_iff.2 v.2.2⟩

/-- The inclusion of `X` in the space with the punctures filled in.

See more: standard textbooks -/
def inclusion (x : X) : P.Filled :=
  Quot.mk _ (Sum.inl x)

/-- The disc glued onto the end at the puncture `i`, in the space with the punctures filled in: the
coordinate around the puncture, extended over its centre.

See more: standard textbooks -/
def disc (i : ι) (v : ball (0 : E) 1) : P.Filled :=
  Quot.mk _ (Sum.inr ⟨i, v⟩)

/-- The point added at the puncture `i`: the centre of the disc glued onto the end there.

See more: standard textbooks -/
def point (i : ι) : P.Filled :=
  P.disc i ⟨0, mem_ball_self one_pos⟩

end Punctures

end Published2
