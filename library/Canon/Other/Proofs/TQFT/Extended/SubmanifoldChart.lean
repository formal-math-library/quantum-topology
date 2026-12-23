import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.TangentCone.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Defs

/-!
# Charts, tangent frames and push-forward data for submanifolds of normed spaces

A subset of a normed space `V` is a smooth `d`-dimensional submanifold when near each of its
points it is parametrised by an open subset of `ℝ^d`, smoothly and with a smooth retraction from
an open subset of `V`. The space `V` may be infinite-dimensional.

## Main definitions

* `SubmanifoldChart d S`: a smooth parametrisation of a piece of `S` with a smooth retraction.
* `IsSubmanifold d S`: `S` is a smooth `d`-dimensional submanifold.
* `IsTangentFrame S p v`: `v` is a linearly independent family of tangent vectors of `S` at `p`.
* `SignedSubmanifold.Retractable V V'`: a smooth map with a smooth left inverse.
-/

open Set Topology
open scoped ContDiff

namespace Canon

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {d : ℕ}

/-- A smooth parametrisation of a piece of `S`: smooth maps between an open subset of `ℝ^d` and
an open subset of `V` which restrict to inverse bijections of the former with the part of `S` in
the latter.

-/
structure SubmanifoldChart (d : ℕ) (S : Set V) where
  /-- The open set of parameters. -/
  domain : Set (Fin d → ℝ)
  /-- The open subset of `V` in which `S` is parametrised. -/
  source : Set V
  /-- The parametrisation. -/
  param : (Fin d → ℝ) → V
  /-- The retraction onto the parameters. -/
  coord : V → Fin d → ℝ
  isOpen_domain : IsOpen domain
  isOpen_source : IsOpen source
  contDiffOn_param : ContDiffOn ℝ ∞ param domain
  contDiffOn_coord : ContDiffOn ℝ ∞ coord source
  param_mem : ∀ x ∈ domain, param x ∈ S ∩ source
  coord_mem : ∀ p ∈ source, coord p ∈ domain
  coord_param : ∀ x ∈ domain, coord (param x) = x
  param_coord : ∀ p ∈ S ∩ source, param (coord p) = p

/-- `S` is a smooth `d`-dimensional submanifold of the normed space `V`: every point of `S` has a
neighbourhood in which `S` is smoothly parametrised by an open subset of `ℝ^d`, with a smooth
retraction onto the parameters. No closedness is asked.



-/
def IsSubmanifold (d : ℕ) (S : Set V) : Prop :=
  ∀ p ∈ S, ∃ c : SubmanifoldChart d S, p ∈ c.source

/-- `v` is a tangent frame of `S` at `p`: `p` is in `S` and the vectors of `v` are linearly
independent and lie in the span of the tangent cone of `S` at `p`. On a `d`-dimensional
submanifold these `v : Fin d → V` are the bases of the tangent space.

-/
def IsTangentFrame (S : Set V) (p : V) (v : Fin d → V) : Prop :=
  p ∈ S ∧ LinearIndependent ℝ v ∧ ∀ i, v i ∈ Submodule.span ℝ (tangentConeAt ℝ S p)

/-- A smooth map on an open set with a smooth left inverse on an open set: what is needed to
push submanifolds forward.

-/
structure SignedSubmanifold.Retractable (V V' : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup V'] [NormedSpace ℝ V'] where
  /-- The map. -/
  toFun : V → V'
  /-- The left inverse. -/
  invFun : V' → V
  /-- The open set on which the map is used. -/
  source : Set V
  /-- An open neighbourhood of the image. -/
  target : Set V'
  isOpen_source : IsOpen source
  isOpen_target : IsOpen target
  contDiffOn_toFun : ContDiffOn ℝ ∞ toFun source
  contDiffOn_invFun : ContDiffOn ℝ ∞ invFun target
  map_source : ∀ x ∈ source, toFun x ∈ target
  left_inv : ∀ x ∈ source, invFun (toFun x) = x

end Canon
