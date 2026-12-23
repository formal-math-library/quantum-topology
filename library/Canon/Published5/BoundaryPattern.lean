/-
Boundary patterns of 3-manifolds, and when they are useful.
-/
import Canon.Manifold3.EssentialDisc
import Canon.MarkedSurface.Skein
import Mathlib.Data.Set.Card

/-!
# Useful boundary patterns

When a 3-manifold is cut along surfaces one after the other, the boundaries of the earlier surfaces
draw a graph on the boundary of what is left.  Such a graph is a boundary pattern: it consists of
simple closed curves and of graphs with vertices of valence three.  Johannson calls a pattern useful
if the boundary of every disc of the manifold that crosses the pattern at most three times also
bounds a disc in the boundary of the manifold which the pattern meets in the simplest way, in a
cone.

Patterns and curves are subsets of a surface `S`; for a pattern of the 3-manifold `X` the surface
is its boundary `TopManifold.boundary 3 X`.

## Main definitions

* `Published5.IsBoundaryPattern P`: the subset `P` of a surface consists of disjoint simple closed
  curves and trivalent graphs.
* `Published5.IsTrivialSide P C E`: the curve `C` bounds the disc `E`, which `P` meets in a cone.
* `Published5.IsUseful P`: the boundary pattern `P` of a 3-manifold is useful.
-/

open Set Topology

namespace Published5

variable {S X : Type*} [TopologicalSpace S] [TopologicalSpace X]

/-- The subset `P` of the surface `S` is a **boundary pattern**: it is compact, and in a planar
chart at each of its points it is either a line or a star of three rays.  So `P` is made of finitely
many disjoint pieces, each a simple closed curve or a finite graph all of whose vertices have
valence three.  For a boundary pattern of a 3-manifold `M` the surface `S` is the boundary of `M`.

See more: lackenby-algorithms-3-manifold-theory p.28
Convention: the curves are finite in number and the graphs are finite; the pattern is recorded as a subset of `S`, without a choice of edges; stated for every topological space `S`. -/
def IsBoundaryPattern (P : Set S) : Prop :=
  IsCompact P ∧ ∀ x ∈ P, MarkedSurface.PlanarAt P x {z | z.im = 0} ∨
    ∃ dirs : Finset ℂ, dirs.card = 3 ∧ (∀ u ∈ dirs, ‖u‖ = 1) ∧
      MarkedSurface.PlanarAt P x (MarkedSurface.star dirs)

/-- The set `E` is a **trivial side** of the curve `C` with respect to the pattern `P` on the
surface `S`: it is an embedded closed disc with boundary circle `C`, and `P` meets `E` in the cone
over the points of `P` on `C`.  The disc can thus be mapped onto the unit disc in such a way that
the points of `P` in it are those on finitely many radii.  If no point of `C` is in `P`, no point of
`E` is.

Original citation: Johannson, Homotopy Equivalences of 3-Manifolds with Boundaries.
See more: Davis and Edmonds, Euler characteristics of generalized Haken manifolds, arXiv:1402.7096, §3.1
(useful boundary-patterns).
Convention: the cone has its apex at an inner point of the disc and is taken in some parametrisation of the disc by the unit disc; the cone over no point is empty; `P` and `C` may be any subsets of a topological space. -/
def IsTrivialSide (P C E : Set S) : Prop :=
  ∃ (e : Metric.closedBall (0 : ℂ) 1 → S) (dirs : Finset ℂ), IsEmbedding e ∧ range e = E ∧
    e '' {z | ‖(z : ℂ)‖ = 1} = C ∧ (∀ u ∈ dirs, ‖u‖ = 1) ∧
      e ⁻¹' P = {z : Metric.closedBall (0 : ℂ) 1 | (z : ℂ) ∈ MarkedSurface.star dirs}

/-- The boundary pattern `P` of the 3-manifold `X` is **useful**: for every properly embedded disc
`D` whose boundary crosses `P` in at most three points, away from the vertices of `P`, the boundary
of `D` has a trivial side in the boundary of `X`.

Original citation: Johannson, Homotopy Equivalences of 3-Manifolds with Boundaries.
See more: Davis and Edmonds, Euler characteristics of generalized Haken manifolds, arXiv:1402.7096, §3.1
(useful boundary-patterns).
Convention: the usual faces are the regions into which `P` divides the boundary of `X`, and all of them belong to the pattern; discs whose boundary crosses `P` only once, which the usual patterns do not have, are asked for too; discs are topologically embedded; stated for every topological space `X`. -/
def IsUseful (P : Set (TopManifold.boundary 3 X)) : Prop :=
  IsBoundaryPattern P ∧ ∀ D : Set X, Manifold3.IsProperDisc D →
    MarkedSurface.Transverse ∅ P (Subtype.val ⁻¹' D) → (P ∩ Subtype.val ⁻¹' D).encard ≤ 3 →
      ∃ E, IsTrivialSide P (Subtype.val ⁻¹' D) E

end Published5
