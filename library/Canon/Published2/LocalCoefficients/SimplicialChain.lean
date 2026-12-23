import Canon.Published2.LocalCoefficients.LocalSystem
import Canon.Triangulation.Simplex
import Canon.Triangulation.TwistedBoundary
import Mathlib.Data.DFinsupp.Defs

/-!
# Simplicial chains with local coefficients

Let `T` be a triangulation of a space `X` with ordered vertices, and `L` a system of local
coefficients on `X`.  A simplicial chain with coefficients in `L` is a formal sum of simplices of
`T`, each with a coefficient in the fibre of `L` over its first vertex.

## Main definition

* `Published2.LocalCoefficients.SimplicialChain L T n`: the simplicial `n`-chains.
-/

universe u v w

namespace Published2.LocalCoefficients

variable {R : Type v} [CommRing R] {X : Type u} [TopologicalSpace X] (L : LocalSystem.{u, v, w} R X)
  (T : TriangulationB X)

/-- The module of the **simplicial chains with local coefficients** of a triangulated space: an
`n`-chain is a formal sum of `n`-simplices of the triangulation, with the coefficient of a simplex
in the fibre of `L` over its first vertex.

See more: Kwasik, Sun, Local Coefficients Revisited, arXiv:1801.01148, Section 2, (1), and Section 3.2
(after Steenrod, 1943); Friedman, Singular intersection homology -/
abbrev SimplicialChain (n : ℕ) : Type w :=
  Π₀ s : T.Simplex n, L.obj ⟨T.vertex (s.vertex 0)⟩

end Published2.LocalCoefficients
