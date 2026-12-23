/-
Saddle functions and continuous families of them.
-/
import Mathlib.Analysis.Convex.Basic
import Mathlib.Order.SaddlePoint
import Mathlib.Topology.ContinuousOn
import Mathlib.Topology.Order.Real

/-!
# Saddle functions and their continuous families

A function `K(u, v)` of two vectors is a saddle function when it is concave in `u` for every `v` and
convex in `v` for every `u`. A point `(a, b)` is a saddle point of it when
`K(u, b) ≤ K(a, b) ≤ K(a, v)` for all `u` and `v`. This file defines saddle functions with values in
`[-∞, ∞]`, and continuous families of saddle functions with a saddle point that moves continuously.

## Main definitions

* `Published2.SaddleFamily.IsSaddleFunctionOn C D K`: the function `K` is a saddle function on
  `C × D`.
* `Published2.SaddleFamily.IsSaddleFamily C D K c`: the functions `K θ` are a continuous family of
  saddle functions on `C × D` with the saddle points `c θ`.

## See more

* [R. T. Rockafellar, *Convex Analysis*][rockafellar1970]
-/

open Set

namespace Published2.SaddleFamily

/-- The function `K`, of a vector `u` in the convex set `C` and a vector `v` in the convex set `D`,
is a **saddle function**: it is concave in `u` for every fixed `v`, and convex in `v` for every
fixed `u`.  The values lie in `[-∞, ∞]`.  Such a function is convex when the points on and above its
graph, those at infinite height left out, form a convex set, and it is concave when the points on
and below its graph do.

Original citation: Rockafellar, Convex Analysis.
See more: Rockafellar, A general correspondence between dual minimax problems and convex programs,
Section 2, before (2.6)
Convention: the function is concave in the first variable and convex in the second; the opposite case is the one of `-K`. -/
structure IsSaddleFunctionOn {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F]
    [Module ℝ F] (C : Set E) (D : Set F) (K : E → F → EReal) : Prop where
  /-- The domain of the first variable is convex. -/
  convex_left : Convex ℝ C
  /-- The domain of the second variable is convex. -/
  convex_right : Convex ℝ D
  /-- The function is concave in the first variable. -/
  convex_hypograph : ∀ v ∈ D, Convex ℝ {p : E × ℝ | p.1 ∈ C ∧ (p.2 : EReal) ≤ K p.1 v}
  /-- The function is convex in the second variable. -/
  convex_epigraph : ∀ u ∈ C, Convex ℝ {p : F × ℝ | p.1 ∈ D ∧ K u p.1 ≤ (p.2 : EReal)}

/-- The functions `K_θ` are a **continuous family of saddle functions** on `C × D` with the saddle
points `c_θ = (a_θ, b_θ)`.  Each `K_θ` is a saddle function, and `c_θ` is a point of `C × D` with
`K_θ(u, b_θ) ≤ K_θ(a_θ, b_θ) ≤ K_θ(a_θ, v)` for all `u ∈ C` and `v ∈ D`.  The value `K_θ(u, v)` is
jointly continuous in `θ`, `u ∈ C` and `v ∈ D`, and `c_θ` depends continuously on `θ`.

Original citation: Rockafellar, Convex Analysis.
See more: Seung, Convergence of gradient descent-ascent analyzed as a Newtonian dynamical system with
dissipation, arXiv:1903.02536
Convention: continuity of the family is joint continuity, so each function of a family is continuous on `C × D`, which a single saddle function need not be. -/
structure IsSaddleFamily {Θ E F : Type*} [TopologicalSpace Θ] [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] (C : Set E) (D : Set F)
    (K : Θ → E → F → EReal) (c : Θ → E × F) : Prop where
  /-- The functions are saddle functions. -/
  isSaddleFunctionOn : ∀ θ, IsSaddleFunctionOn C D (K θ)
  /-- The functions are jointly continuous. -/
  continuousOn : ContinuousOn (fun p : Θ × E × F => K p.1 p.2.1 p.2.2) (univ ×ˢ C ×ˢ D)
  /-- The distinguished point lies in the domain. -/
  mem : ∀ θ, c θ ∈ C ×ˢ D
  /-- The distinguished point is a saddle point. -/
  isSaddlePointOn : ∀ θ, IsSaddlePointOn D C (fun v u => K θ u v) (c θ).2 (c θ).1
  /-- The distinguished point moves continuously. -/
  continuous : Continuous c

end Published2.SaddleFamily
