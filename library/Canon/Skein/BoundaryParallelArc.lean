/-
The submodule of the skein module of a marked surface spanned by the links with an arc parallel
to the boundary.
-/
import Canon.Skein.MarkedSkein

/-!
# The boundary-parallel-arc submodule

For a marked surface `(F, B)`, Przytycki and Sikora write `S'(F, B)` for the submodule of the
Kauffman bracket skein module `S(F, B)` spanned by the classes of the links that contain an arc
parallel to the boundary of `F`.  It is a two-sided ideal of the skein algebra, and the quotient
by it is their reduced skein algebra.

## Main definitions

* `Skein.boundaryParallelArcSubmodule o B R A`: the submodule `S'(F, B)` of
  `Skein.MarkedSkeinModule o B R A`.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F]
  [ChartedSpace H F] [IsManifold I ∞ F]

/-- The **boundary-parallel-arc submodule** `S'(F, B)` of the Kauffman bracket skein module
`S(F, B)` of the marked surface `(F, B)`, over the commutative ring `R` at the unit `A`: the
`R`-linear span of the classes of the links of `(F, B)` that have at least one arc parallel to
the boundary of `F`.  It is the submodule `Skein.boundaryParallelSubmodule o B R A` of
`Skein.MarkedSkeinModule o B R A`.  An arc of a link is parallel to the boundary when it can be
moved into the boundary, its ends kept fixed, without meeting the rest of the link: a disc lies
between the arc and the boundary and meets the link only in the arc.  The arc of the boundary
on the other side of the disc may pass through marked points.

See more: przytycki-sikora-skein-algebras-surfaces p.2
See more: przytycki-sikora-skein-algebras-surfaces p.12
Convention: links are in the source's first model, ends over marked points; an arc is parallel to the boundary when a disc lies between it and the wall ∂F × ℝ and meets the link only in the arc; the arc of the wall may pass over marked points, above or below the ends of the link there. -/
def boundaryParallelArcSubmodule (o : Manifold.Orientation I F) (B : Set F) (R : Type*)
    [CommRing R] (A : Rˣ) : Submodule R (MarkedSkeinModule o B R A) :=
  boundaryParallelSubmodule o B R A

end Skein
