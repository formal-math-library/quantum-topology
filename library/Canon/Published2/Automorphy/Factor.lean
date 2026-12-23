/-
Automorphy factors of a group acting on a manifold, automorphic maps, the slash action and
Poincaré series.
-/
import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
import Mathlib.Geometry.Manifold.ContMDiff.Defs
import Mathlib.GroupTheory.Coset.Defs
import Mathlib.Topology.Algebra.InfiniteSum.Defs

/-!
# Automorphy factors

Let a group `G` act on a manifold `D`.  An automorphy factor lets `G` act on the trivial bundle
`D × V` over this action, by `g (x, v) = (g x, J(g, x) v)`.  The sections that are invariant under
this action are the automorphic maps, and they are the fixed points of an action of `G` on all maps
from `D` to `V`, the slash action.  Summing a map over the slash action gives an automorphic map.

## Main definitions

* `Published2.Automorphy.IsFactor I J`: `J` is an automorphy factor.
* `Published2.Automorphy.IsUnitaryFactor I J`: `J` is an automorphy factor whose values preserve
  the norm.
* `Published2.Automorphy.IsAutomorphic J r`: the map `r` is automorphic for `J`.
* `Published2.Automorphy.slash J g r`: the slash action of `g` on the map `r`.
* `Published2.Automorphy.poincareSeries J G₀ h`: the Poincaré series of the map `h`, which the
  subgroup `G₀` leaves invariant.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Published2.Automorphy

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners 𝕜 E H)
  {D : Type*} [TopologicalSpace D] [ChartedSpace H D]
  {G : Type*} [Group G] [MulAction G D]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace 𝕜 V]

/-- A function `J` from `G × D` to the invertible operators of `V` is an **automorphy factor** for
the action of the group `G` on the manifold `D` if `J(g, x)` depends smoothly on `x` for every `g`
in `G` and the cocycle condition `J(g h, x) = J(g, h x) J(h, x)` holds.

Original citation: Milne (2017), Modular Functions and Modular Forms (Elliptic Modular Curves), p.59.
See more: clay-harmonic-analysis-trace-formula p.574 ; Goresky, Pardon, Chern classes of automorphic
vector bundles, arXiv:math/9804117, §5.6; Sutherland, 18.786 Number Theory II, Lecture 6, Definition
6.1
Convention: the scalars are `ℝ` for smooth factors and `ℂ` for holomorphic ones; `G` is an abstract group, so that smoothness is asked in the point alone. -/
def IsFactor (J : G → D → V ≃L[𝕜] V) : Prop :=
  (∀ g, ContMDiff I 𝓘(𝕜, V →L[𝕜] V) ∞ fun x => (J g x : V →L[𝕜] V)) ∧
    ∀ (g h : G) (x : D) (v : V), J (g * h) x v = J g (h • x) (J h x v)

/-- An automorphy factor is **unitary** if all its values preserve the norm of `V`.

See more: standard textbooks -/
def IsUnitaryFactor (J : G → D → V ≃L[𝕜] V) : Prop :=
  IsFactor I J ∧ ∀ (g : G) (x : D) (v : V), ‖J g x v‖ = ‖v‖

/-- The map `r` from `D` to `V` is **automorphic** for the automorphy factor `J` of `G`:
`r(g x) = J(g, x) r(x)` for all `g` in `G` and `x` in `D`.

Original citation: Milne (2017), Modular Functions and Modular Forms (Elliptic Modular Curves), p.60.
See more: clay-harmonic-analysis-trace-formula p.574 ; Goresky, Pardon, Chern classes of automorphic
vector bundles, arXiv:math/9804117, §5.6; Sutherland, 18.786 Number Theory II, Lecture 6, Definition
6.1
Convention: this is the transformation law alone, without smoothness or growth conditions. -/
def IsAutomorphic (J : G → D → V ≃L[𝕜] V) (r : D → V) : Prop :=
  ∀ (g : G) (x : D), r (g • x) = J g x (r x)

/-- The **slash action** of `g` on the map `r` from `D` to `V` for the automorphy factor `J`: the
map `x ↦ J(g, x)⁻¹ r(g x)`.

See more: zagier-elliptic-modular-forms-123 p.13 -/
def slash (J : G → D → V ≃L[𝕜] V) (g : G) (r : D → V) (x : D) : V :=
  (J g x).symm (r (g • x))

/-- The **Poincaré series** of the map `h` from `D` to `V` for the automorphy factor `J` of `G` and
a subgroup `G₀` of `G` that leaves `h` invariant: the map `x ↦ ∑ J(g, x)⁻¹ h(g x)`, the sum over one
element `g` of each coset `G₀ g` in `G`.

Original citation: Milne (2017), Modular Functions and Modular Forms (Elliptic Modular Curves), p.61.
See more: zagier-elliptic-modular-forms-123 p.13 ; Foth, Bohr-Sommerfeld tori and relative Poincaré
series on a complex hyperbolic space, arXiv:math/9910183, §1.1, (4); Žunar, On the non-vanishing of
Poincaré series on irreducible bounded symmetric domains, arXiv:2501.06876, §1
Convention: invariant means fixed by the slash action of `G₀`, and then any element of the coset gives the same term; for the trivial subgroup the sum is over all of `G`; it is unordered, and `0` where it does not converge. -/
def poincareSeries (J : G → D → V ≃L[𝕜] V) (G₀ : Subgroup G) (h : D → V) (x : D) : V :=
  ∑' q : Quotient (QuotientGroup.rightRel G₀), slash J q.out h x

end Published2.Automorphy
