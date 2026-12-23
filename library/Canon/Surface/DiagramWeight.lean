/-
The weight of a simple diagram on a surface with respect to the edges of an ideal triangulation.
-/
import Canon.Surface.Intersection
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# The weight of a simple diagram

Let `𝒞` be the set of the edges of an ideal triangulation of a surface of finite type: finitely
many disjoint lines properly embedded in the surface.  A simple diagram `S` of the surface has a
geometric intersection number `i(S, c)` with each edge `c`, and the sum of these numbers over the
edges is the weight of `S` (Abdiel and Frohman).

## Main definitions

* `Surface.diagramWeight 𝒞 S`: the weight of `S` with respect to `𝒞`, with values in `ℕ∞`.
-/

namespace Surface

/-- The *weight* of a subset `S` of a topological space `X` with respect to a finite set `𝒞` of
subsets of `X`: the sum, over the members `c` of `𝒞`, of the geometric intersection numbers
`i(S, c)` (`Surface.geometricIntersection`), each the least number of common points of `c` and a
set isotopic to `S` by an isotopy of `X` with compact support.  In the source `S` is a simple
diagram of a surface of finite type and `𝒞` is the set of the edges of an ideal triangulation of
the surface.

See more: abdiel-frohman-frobenius p.10
See more: abdiel-frohman-frobenius p.10
Convention: `S` and the members of `𝒞` may be any subsets of any space; the value is taken in `ℕ∞`, and it is `⊤` exactly when one of the intersection numbers is, a case which the source's simple diagrams and edges do not present. -/
noncomputable def diagramWeight {X : Type*} [TopologicalSpace X] (𝒞 : Finset (Set X))
    (S : Set X) : ℕ∞ :=
  ∑ c ∈ 𝒞, geometricIntersection S c

end Surface
