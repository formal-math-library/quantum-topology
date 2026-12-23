import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.UnitInterval

/-!
# Cofibrations and NDR pairs

A continuous map is a cofibration when homotopies can be extended along it.  For a closed subset `A`
of a space `X` this can be told from `X` alone: the inclusion of `A` is a cofibration exactly when
`A` is the zero set of a function `u` on `X` and a deformation of `X`, fixed on `A`, carries the
neighbourhood `u < 1` into `A`.

## Main definitions

* `Published2.Cofibration.IsCofibration i`: the map `i` has the homotopy extension property.
* `Published2.Cofibration.IsNDRPair A`: the pair `(X, A)` is a neighbourhood deformation retract
  pair.
-/

universe u v

open unitInterval

namespace Published2.Cofibration

variable {A : Type u} {X : Type v} [TopologicalSpace A] [TopologicalSpace X]

/-- The continuous map `i : A → X` is a **cofibration**, that is, it has the homotopy extension
property: if `H` is a homotopy of maps from `A` to a space `Y` that starts at the composite of `i`
with a map `f : X → Y`, then `H` is the restriction along `i` of a homotopy of maps from `X` to `Y`
that starts at `f`.

Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.140.
See more: May, A Concise Course in Algebraic Topology, Ch. 6 §1; Cohen, Bundles, Homotopy, and
Manifolds, Definition 7.6; Miller, Lectures on Algebraic Topology, Definition 44.1
Convention: any topological spaces; the spaces `Y` range over the larger one of the two universes in which `A` and `X` lie. -/
def IsCofibration (i : C(A, X)) : Prop :=
  ∀ (Y : Type (max u v)) [TopologicalSpace Y] (f : C(X, Y)) (H : C(A × I, Y)),
    (∀ a, H (a, 0) = f (i a)) →
      ∃ K : C(X × I, Y), (∀ x, K (x, 0) = f x) ∧ ∀ a t, K (i a, t) = H (a, t)

/-- The pair `(X, A)` of a space `X` and a subset `A` is an **NDR pair**, a neighbourhood
deformation retract: there are continuous maps `u : X → [0, 1]` and `h : X × [0, 1] → X` such that

* `A` is the zero set of `u`;
* `h (x, 0) = x` for all `x`, and `h (a, t) = a` for all `a` in `A` and all `t`;
* `h (x, 1)` lies in `A` for all `x` with `u x < 1`.

Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.141.
See more: May, A Concise Course in Algebraic Topology, Ch. 6 §4
Convention: stated for any topological space `X`, where a standard treatment takes `X` compactly generated. -/
def IsNDRPair (A : Set X) : Prop :=
  ∃ (u : C(X, I)) (h : C(X × I, X)),
    A = u ⁻¹' {0} ∧
    (∀ x, h (x, 0) = x) ∧
    (∀ a ∈ A, ∀ t, h (a, t) = a) ∧
    ∀ x, u x < 1 → h (x, 1) ∈ A

end Published2.Cofibration
