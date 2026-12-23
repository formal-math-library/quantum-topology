/-
Collars of a subset of a space.
-/
import Mathlib.Topology.Homeomorph.Defs
import Mathlib.Topology.UnitInterval

/-!
# Collars

The boundary `B` of a manifold `X` has a one-sided product neighbourhood `B × [0, 1]` in `X`, a
collar, with `B` as its level zero.  Cutting off the collar up to the level one leaves a smaller
copy of `X`.

## Main definition

* `Published2.HalfCollar.IsCollar B c`: the map `c : B × [0, 1] → X` is a collar of the subset `B`
  of the space `X`.
-/

open Topology unitInterval

namespace Published2.HalfCollar

/-- The map `c : B × [0, 1] → X` is a **collar** of the subset `B` of the space `X`, for instance of
the boundary of a manifold: it is an embedding, the level zero is `B` itself, that is, `c (x, 0) =
x`, and the part `B × [0, 1)` below the level one has an open image.

Original citation: Rourke, Sanderson, Introduction to Piecewise-Linear Topology.
See more: Friedl, Algebraic topology I-VI, Theorem 44.5, properties (1)-(3); Friedl, Nagel, Orson,
Powell, A survey of the foundations of four-manifold theory in the topological category,
arXiv:1910.07372, 2.1; Ananthakrishna, Conway, Ergen, Kosanović, Kremer, Nonino, Powell, Ray,
Ruppik, Topological manifolds
Convention: topological version, with continuous embeddings in place of piecewise linear ones; any subset of any space. -/
structure IsCollar {X : Type*} [TopologicalSpace X] (B : Set X) (c : B × I → X) : Prop where
  isEmbedding : IsEmbedding c
  apply_zero : ∀ x, c (x, 0) = x
  isOpen_image : IsOpen (c '' {p | p.2 < 1})

end Published2.HalfCollar
