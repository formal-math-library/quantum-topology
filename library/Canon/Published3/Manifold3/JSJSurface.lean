/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Manifold3.TorusDecomposition

/-!
# The union of the JSJ tori

A compact, orientable, irreducible 3-manifold with empty or toroidal boundary can be cut along
disjoint incompressible tori into Seifert fibred and atoroidal pieces.  If no torus is superfluous,
then these are the JSJ tori of the manifold, which are unique up to isotopy.

## Main definition

* `Published3.IsJSJSurface I F`: the set `F` is the union of the JSJ tori of the manifold.
-/

namespace Published3

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The subset `F` of the 3-manifold `M` is the **union of the JSJ tori** of `M`: disjoint
incompressible tori `T₁, …, T_k` that cut `M` into pieces each of which is Seifert fibred or
atoroidal, and none of the tori can be left out.  It is empty if `M` itself is Seifert fibred or
atoroidal.

See more: afw-3-manifold-groups p.10
Convention: the family of tori is minimal for inclusion, the source's for the number of tori; both are unique up to isotopy in a compact orientable irreducible M with empty or toroidal boundary, the source's setting. -/
def IsJSJSurface (F : Set M) : Prop :=
  ∃ 𝒯 : Set (Set M), Minimal (Manifold3.IsTorusDecomposition I) 𝒯 ∧ ⋃₀ 𝒯 = F

end Published3
