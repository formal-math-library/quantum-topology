/-
The genus of a compact surface with boundary.
-/
import Canon.Surface.Basic

/-!
# The genus of a surface with boundary

A compact connected orientable surface whose boundary consists of circles becomes a closed surface
when a disc is glued onto each boundary circle, and the genus of that closed surface is called the
genus of the surface with boundary.  So the disc, the annulus and the pair of pants have genus
zero, and a torus with any number of holes has genus one.

## Main definition

* `Surface.borderedGenus M`: the genus of the compact surface with boundary `M`.

The surfaces are described by `Surface.IsOfType`: the space `M` has genus `g` and `k` boundary
circles when it is homeomorphic to a closed surface of genus `g` from which `k` open discs with
pairwise disjoint closures are removed.
-/

namespace Surface

/-- The **genus** of a compact connected orientable surface `M` with boundary: the number `g`
such that, for some `k`, the space `M` is homeomorphic to a closed orientable surface of genus
`g` with `k` open discs removed, the closures of the discs being pairwise disjoint
(`Surface.IsOfType M g k 0`).  Such an `M` has `k` boundary circles, and gluing a disc back onto
each of them gives the closed surface whose genus is counted; for `k = 0` this is the genus of a
closed surface.  The number `g` is determined by `M`, and it is taken as the least element of the
set of all such numbers.

See more: kock-frobenius-algebras-2d-tqft-notes p.14
Convention: the surface is orientable and carries no orientation, on which the genus does not depend; a space that is not a compact connected orientable surface with boundary circles in the sense above gets the value `0`. -/
noncomputable def borderedGenus (M : Type*) [TopologicalSpace M] : ℕ :=
  sInf {g | ∃ k, IsOfType M g k 0}

end Surface
