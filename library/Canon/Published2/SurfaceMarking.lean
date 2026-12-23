/-
Marked closed surfaces, and the classes of the surface group which simple closed curves carry.
-/
import Canon.AlgebraicGeometry.CharacterVariety.Basic
import Canon.FundamentalGroup.FreeLoop
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Marked closed surfaces

The fundamental group of a closed orientable surface of genus `g` is isomorphic to the group
`SurfaceGroup g` with the standard generators and one relator.  A marking of the surface is the
choice of such an isomorphism.  It gives names to the closed curves on the surface: free homotopy
classes of closed curves are conjugacy classes of the surface group.

## Main definitions

* `Published2.MarkedClosedSurface g`: the marked closed surfaces of genus `g ≥ 2`.
* `Published2.MarkedClosedSurface.Carries X γ c`: the simple closed curve `γ` on the marked surface
  `X` represents the nontrivial conjugacy class `c` of the surface group.
-/

open scoped Manifold ContDiff

universe u

namespace Published2

/-- A **marked closed surface** of genus `g`, where `g` is at least two: a connected closed smooth
surface with a base point and a *marking*, an isomorphism from the group
`⟨a_i, b_i | ⁅a_0, b_0⁆ ⋯ ⁅a_(g-1), b_(g-1)⁆⟩` to the fundamental group of the surface at the base
point.  In other words, a standard system of generators of the fundamental group is chosen.

Original citation: Imayoshi, Taniguchi, An Introduction to Teichmüller Spaces.
See more: Lyubich, Conformal Geometry and Dynamics of Quadratic Polynomials, vol I-II
Convention: the surface is a smooth manifold without a chosen orientation or complex structure; products in the fundamental group are those of Mathlib, where `x * y` runs along `y` first. -/
structure MarkedClosedSurface (g : ℕ) where
  /-- The genus is at least two. -/
  two_le : 2 ≤ g
  /-- The points of the surface. -/
  carrier : Type u
  [topologicalSpace : TopologicalSpace carrier]
  [t2Space : T2Space carrier]
  [compactSpace : CompactSpace carrier]
  [connectedSpace : ConnectedSpace carrier]
  [chartedSpace : ChartedSpace (EuclideanSpace ℝ (Fin 2)) carrier]
  [isManifold : IsManifold (𝓡 2) ∞ carrier]
  /-- The base point. -/
  basePoint : carrier
  /-- The marking. -/
  marking : SurfaceGroup g ≃* FundamentalGroup carrier basePoint

namespace MarkedClosedSurface

variable {g : ℕ} (X : MarkedClosedSurface.{u} g)

instance : TopologicalSpace X.carrier := X.topologicalSpace

instance : T2Space X.carrier := X.t2Space

instance : CompactSpace X.carrier := X.compactSpace

instance : ConnectedSpace X.carrier := X.connectedSpace

instance : ChartedSpace (EuclideanSpace ℝ (Fin 2)) X.carrier := X.chartedSpace

instance : IsManifold (𝓡 2) ∞ X.carrier := X.isManifold

/-- The simple closed curve `γ` on the marked closed surface `X` **carries** the nontrivial
conjugacy class `c` of the surface group: the elements of `c` are those which the marking sends to
the loops freely homotopic to `γ`.  So every simple closed curve which is not contractible carries
exactly one class, which depends on the curve only up to free homotopy.

Original citation: Farb, Margalit, A Primer on Mapping Class Groups.
See more: Martelli, An Introduction to Geometric Topology, arXiv:1610.02592, Exercise 4.1.12; Lyubich,
Conformal Geometry and Dynamics of Quadratic Polynomials, vol I-II
Convention: the curve is a topological embedding of the unit circle, with the counterclockwise direction; the same curve run through backwards carries the class of the inverses. -/
structure Carries (γ : C(Circle, X.carrier)) (c : ConjClasses (SurfaceGroup g)) : Prop where
  /-- The curve is simple. -/
  isEmbedding : Topology.IsEmbedding γ
  /-- The class is not trivial. -/
  ne_one : c ≠ 1
  /-- The class consists of the elements which represent the curve. -/
  carrier_eq : c.carrier = {w | FundamentalGroup.RepresentsLoop (X.marking w) γ}

end MarkedClosedSurface

end Published2
