import Canon.Bordism.Higher.TangentSpace
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries

/-!
# Continuous families of submanifolds of a euclidean space

The `d`-dimensional submanifolds of an open set `U` of a finite-dimensional real vector space `V`
that are closed in `U`, compact or not, form a space `Ψ_d(U)`, in which a submanifold may escape to
the end of `U` and vanish. This file says what a continuous map to this space is: a family of
submanifolds `M p`, for `p` in a topological space `P`, whose total space is closed in `P × U` and
which near each of its points is cut out by equations that depend continuously on `p`.

A tangential structure is a map `ξ` from a space `Y` to the subspaces of `V`; a `ξ`-structure on a
submanifold is a continuous map from it to `Y` which `ξ` takes to the Gauss map. A submanifold with
a `ξ`-structure is recorded by the graph of this map, a subset of `V × Y`, and the continuous
families of such graphs are the continuous maps to the space `Ψ_ξ(U)` of manifolds with structure.

## Main definitions

* `Published2.ManifoldSpace.IsContinuousFamily n d U M`: the sets `M p` are a continuous family of
  `d`-dimensional submanifolds of `U`, with control of derivatives up to the order `n`.
* `Published2.ManifoldSpace.IsStructuredFamily n d U ξ W`: the sets `W p` are a continuous family of
  (graphs of) `d`-dimensional submanifolds of `U` with a `ξ`-structure.
-/

open Set HigherBord
open scoped ContDiff Topology

namespace Published2.ManifoldSpace

variable {P V Y : Type*} [TopologicalSpace P] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [TopologicalSpace Y]

/-- The sets `M p`, for `p` in the topological space `P`, form a **continuous family of
`d`-dimensional submanifolds** of `U`, closed in `U` and perhaps not compact: they lie in `U`, their
total space is closed in `P × U`, and near each point `x` of a member `M p` the members are cut out
by `dim V - d` smooth equations, regular at `x`, which together with their derivatives up to the
order `n` depend continuously on the parameter. This is a continuous map from `P` to the space
`Ψ_d(U)` of submanifolds. Members may move off to the end of `U` and vanish, but not vanish or
appear inside `U`.

See more: bokstedt-madsen-cobordism-category-waldhausen p.8
See more: schommer-pries-invertible-tft p.19
Convention: V is finite-dimensional and U open. The order n of the derivatives is 1 in the first source, which controls points and tangent planes, and ∞ for the `C^∞` topology; n = 0, without control of tangent planes, is a default. Parameters form any space, not only a manifold as in the second source. -/
structure IsContinuousFamily (n : ℕ∞) (d : ℕ) (U : Set V) (M : P → Set V) : Prop where
  /-- The members lie in `U`. -/
  subset (p : P) : M p ⊆ U
  /-- The total space is closed in `P × U`. -/
  mem_of_mem_closure : ∀ z ∈ closure {z : P × V | z.2 ∈ M z.1}, z.2 ∈ U → z.2 ∈ M z.1
  /-- Near each point of each member the members are the zero sets of regular equations that vary
  continuously with the parameter. -/
  exists_equation (p : P) : ∀ x ∈ M p, ∃ (c : ℕ) (f : P → V → Fin c → ℝ),
    c + d = Module.finrank ℝ V ∧ (∀ q, ContDiff ℝ ∞ (f q)) ∧
      Function.Surjective (fderiv ℝ (f p) x) ∧
        ∃ N ∈ 𝓝 (p, x), (∀ z ∈ N, z.2 ∈ M z.1 ↔ f z.1 z.2 = 0) ∧
          ∀ k : ℕ, k ≤ n → ContinuousOn (fun z : P × V => iteratedFDeriv ℝ k (f z.1) z.2) N

/-- The sets `W p ⊆ V × Y`, for `p` in the topological space `P`, form a **continuous family of
`d`-dimensional submanifolds of `U` with a `ξ`-structure**, for a map `ξ` from the space `Y` to the
linear subspaces of `V`. Each `W p` is the graph of a function to `Y` on a submanifold of `U`; the
submanifolds form a continuous family; the value of the function depends continuously on the
parameter and the point; and `ξ` takes it to the tangent space of the submanifold at the point. So
the functions are lifts of the Gauss maps along `ξ`, and the family is a continuous map from `P` to
the space of submanifolds with such lifts.

See more: schommer-pries-invertible-tft p.21
Convention: a submanifold with its structure is the graph of the structure; tangent planes of U are subspaces of V, so the source's space over the Grassmann bundle is U × Y, with ξ a continuous map to the d-planes of V; families over any space are continuous, with derivatives controlled up to the order n. -/
structure IsStructuredFamily (n : ℕ∞) (d : ℕ) (U : Set V) (ξ : Y → Submodule ℝ V)
    (W : P → Set (V × Y)) : Prop where
  /-- There is one value of the structure at each point. -/
  eq_of_mem {p : P} {x : V} {y y' : Y} : (x, y) ∈ W p → (x, y') ∈ W p → y = y'
  /-- The submanifolds form a continuous family. -/
  isContinuousFamily : IsContinuousFamily n d U fun p => Prod.fst '' W p
  /-- The structure is continuous in the parameter and the point. -/
  eventually_mem {p : P} {x : V} {y : Y} : (x, y) ∈ W p → ∀ O ∈ 𝓝 y,
    ∀ᶠ z : P × V in 𝓝 (p, x), ∀ y', (z.2, y') ∈ W z.1 → y' ∈ O
  /-- The structure lifts the Gauss map. -/
  tangentSpace_eq {p : P} {x : V} {y : Y} : (x, y) ∈ W p →
    tangentSpace (Prod.fst '' W p) x = ξ y

end Published2.ManifoldSpace
