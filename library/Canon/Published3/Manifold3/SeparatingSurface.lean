/-
Two-sided surfaces that separate a 3-manifold.
-/
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Maps.Basic

/-!
# The sides of a separating surface

A two-sided surface `S` in a 3-manifold `M`, such as a bicollared torus, is separating if `M` falls
into two pieces with `S` for their common boundary.  As elsewhere, a surface is a subset of a
topological space.

## Main definition

* `Published3.SeparatesInto S A B`: the surface `S` separates `M` into the sides `A` and `B`.
-/

namespace Published3

open Set

variable {M : Type*} [TopologicalSpace M]

/-- The two-sided surface `S` **separates** the 3-manifold `M` **into the sides** `A` and `B`: the
sides are closed, they cover `M` and meet exactly in `S`, and `S` has a product neighbourhood that
passes from `A` to `B`.  This is an open embedding `c` of `S × ℝ` in `M` with `c (x, 0) = x` that
maps the points of height at most `0` into `A` and those of height at least `0` into `B`.

When `M` and `S` are connected, the two sides without `S` are the components of `M ∖ S`.

See more: standard notion (separating surface)
Convention: the sides contain `S` and come in an order, so that `S` also separates `M` into `B` and `A`; the surface is two-sided by definition; stated for a subset of any space, the usual case being a closed surface in a 3-manifold. -/
def SeparatesInto (S A B : Set M) : Prop :=
  IsClosed A ∧ IsClosed B ∧ A ∪ B = univ ∧ A ∩ B = S ∧
    ∃ c : S × ℝ → M, Topology.IsOpenEmbedding c ∧ (∀ x : S, c (x, 0) = x) ∧
      (∀ p : S × ℝ, p.2 ≤ 0 → c p ∈ A) ∧ ∀ p : S × ℝ, 0 ≤ p.2 → c p ∈ B

end Published3
