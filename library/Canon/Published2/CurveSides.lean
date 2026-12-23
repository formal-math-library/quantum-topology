/-
The two sides of a separating curve on a surface.
-/
import Mathlib.Analysis.Complex.Circle

/-!
# The sides of a separating curve

A separating simple closed curve cuts a connected surface into two regions, one on each side of
the curve.

## Main definition

* `Published2.CurveSides.AreSides C U V`: the regions `U` and `V` are the two sides of the curve
  `C`.
-/

open Topology

namespace Published2.CurveSides

variable {X : Type*} [TopologicalSpace X]

/-- The subsets `U` and `V` of a surface `X` are the *two sides* of the simple closed curve `C`:
they are disjoint connected open sets whose union is the complement of `C`, and some open annulus
with the core `C`, a collar of the curve, has its upper half in `U` and its lower half in `V`.

By the last condition `C` is a two-sided simple closed curve; it separates the surface, and its
complement has the two components `U` and `V`.

See more: standard textbooks
Convention: the curve is an unoriented subset of the interior of the surface, so neither side is preferred: if `U` and `V` are the sides, then so are `V` and `U`. -/
structure AreSides (C U V : Set X) : Prop where
  /-- The first region is open. -/
  isOpen_left : IsOpen U
  /-- The second region is open. -/
  isOpen_right : IsOpen V
  /-- The first region is connected. -/
  isConnected_left : IsConnected U
  /-- The second region is connected. -/
  isConnected_right : IsConnected V
  /-- The regions are disjoint. -/
  disjoint : Disjoint U V
  /-- The regions make up the complement of the curve. -/
  union_eq : U ∪ V = Cᶜ
  /-- The regions lie on different sides of a collar of the curve. -/
  exists_collar : ∃ f : Circle × ℝ → X, IsOpenEmbedding f ∧ f '' {p | p.2 = 0} = C ∧
    f '' {p | 0 < p.2} ⊆ U ∧ f '' {p | p.2 < 0} ⊆ V

end Published2.CurveSides
