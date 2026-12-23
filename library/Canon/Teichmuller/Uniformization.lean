/-
Hyperbolic surfaces as quotients of the upper half-plane by Fuchsian groups, and hyperbolic
structures given by a developing map.
-/
import Mathlib.Analysis.Complex.UpperHalfPlane.ProperAction
import Mathlib.Topology.Covering.Basic
import Mathlib.Topology.IsLocalHomeomorph

/-!
# Uniformised hyperbolic surfaces

By the uniformisation theorem a hyperbolic surface `S` without boundary, with its complete
metric, is the quotient `ℍ / Δ` of the upper half-plane by a discrete group `Δ` of Möbius
transformations with real coefficients, a Fuchsian group; the quotient map `p : ℍ → S` is the
universal covering of `S`, and the metric of `S` is the one for which `p` is a local isometry.
Conversely the pair `(Δ, p)` determines the metric, so a hyperbolic metric on `S`, a
representative of a point of the Teichmüller space of `S`, can be handled through `p` alone.

A hyperbolic structure that need not be complete, on a surface that may have boundary, is seen
through a developing map: a map `dev : X → ℍ` from a covering space `X` of `S`, with projection
`π : X → S`, which is injective near every point and changes by a Möbius transformation, the
holonomy, under every covering transformation.  The complete structure of a uniformised surface
is the case `X = ℍ`, `π = p`, `dev = id`.

## Main definitions

* `Teichmuller.IsUniformization Δ p`: the map `p` presents the space `S` as the quotient of the
  upper half-plane by the discrete group `Δ`, acting freely.
* `Teichmuller.IsDevelopment π dev`: the map `dev` is a developing map of a hyperbolic structure
  of `S` on its covering space `X` with projection `π`.
-/

open UpperHalfPlane Topology
open scoped MatrixGroups

namespace Teichmuller

variable {S : Type*} [TopologicalSpace S]

/-- The map `p` uniformises the space `S` by the Fuchsian group `Δ`: the group `Δ` is a discrete
subgroup of `SL(2, ℝ)`, which acts on the hyperbolic plane `ℍ` by Möbius transformations, no
element other than `±1` fixing a point, and `p` is the quotient map of this action,
`S = ℍ / Δ`.  In detail, `p` is a quotient map, two points of `ℍ` have the same image exactly
when an element of `Δ` carries one to the other, and `p` is a local homeomorphism.  The last
condition says that `Δ` acts freely, which for a discrete group means that its image in
`PSL(2, ℝ)` has no torsion; then `S` is a surface, `p` is its universal covering and `Δ` its
group of covering transformations, and `S` inherits from `ℍ` a complete hyperbolic metric, for
which `p` is a local isometry.

The group is any discrete subgroup of `SL(2, ℝ)`, acting through `PSL(2, ℝ)`, and the quotient
is a topological space: no complex structure is given on `S`, which receives its structure from
`p`. -/
def IsUniformization (Δ : Subgroup SL(2, ℝ)) (p : ℍ → S) : Prop :=
  DiscreteTopology Δ ∧ IsQuotientMap p ∧ IsLocalHomeomorph p ∧
    ∀ z w : ℍ, p z = p w ↔ ∃ g ∈ Δ, g • z = w

variable {X : Type*} [TopologicalSpace X]

/-- The map `dev : X → ℍ` is a developing map of a hyperbolic structure on the space `S`, seen on
the covering space `X` of `S` with projection `π`.  In detail: `π` is a covering map; `dev` is
continuous and injective near every point, so that the local inverses of `π` followed by `dev`
are charts of `S` in the hyperbolic plane; and any two points of `X` with the same image in `S`
are exchanged by a homeomorphism `φ` of `X` that commutes with `π`, a covering transformation,
along which the developing map changes by a Möbius transformation: `dev (φ c) = g • dev c` for a
matrix `g` of `SL(2, ℝ)` and all `c`.  So the charts of `S` differ by Möbius transformations,
and the matrices `g` are the holonomy of the structure.

The covering transformations are asked to exchange the points of each fibre, as they do on the
universal covering.  For the complete structure of a uniformised surface the covering space is
the upper half-plane, the developing map is the identity and `π` is the uniformising
projection. -/
def IsDevelopment (π : X → S) (dev : X → ℍ) : Prop :=
  IsCoveringMap π ∧ Continuous dev ∧ (∀ a : X, ∃ U ∈ 𝓝 a, Set.InjOn dev U) ∧
    ∀ a b : X, π a = π b → ∃ (φ : X ≃ₜ X) (g : SL(2, ℝ)),
      φ a = b ∧ (∀ c, π (φ c) = π c) ∧ ∀ c, dev (φ c) = g • dev c

end Teichmuller
