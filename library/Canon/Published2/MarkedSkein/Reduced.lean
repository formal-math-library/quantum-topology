/-
Links with an arc parallel to the boundary, and the projection onto the reduced skein algebra.
-/
import Canon.Skein.ReducedSkein

/-!
# Links with an arc parallel to the boundary, and the reduction map

The reduced skein algebra of a marked surface `(F, B)` is the quotient of its Kauffman bracket
skein algebra by the links with an arc parallel to the boundary of `F`.  This file names the
condition on links and the quotient map.

## Main definitions

* `Published2.MarkedSkein.HasBoundaryParallelArc L`: the link `L` of `(F, B)` has an arc parallel
  to the boundary.
* `Published2.MarkedSkein.reduction o B R A`: the projection of the skein algebra of `(F, B)` onto
  its reduced skein algebra.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Published2.MarkedSkein

open Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F] {B : Set F}

/-- The link `L` of the marked surface `(F, B)` **contains an arc parallel to the boundary**: with
its ends fixed, one of its arcs can be pushed into the boundary of the thickened surface without
touching the rest of `L`.  That is, between one edge of the band of the arc and a path in the wall
`∂F × ℝ` there lies a disc which meets `L` in that edge alone.  The path in the wall may pass over
marked points, above or below the ends of `L` there.

See more: przytycki-sikora-skein-algebras-surfaces p.2
Convention: the isotopy which carries the arc into the boundary is given by the disc that the arc sweeps out; links have their ends over the marked points, as in the source's first model. -/
def HasBoundaryParallelArc (L : MarkedLink I B) : Prop :=
  L.HasBoundaryParallelArc

variable [FiniteDimensional ℝ E] [IsManifold I ∞ F]

/-- The **projection of the skein algebra onto the reduced skein algebra** of the marked surface
`(F, B)`: the homomorphism of algebras `S(F, B) → RS(F, B) = S(F, B) / S'(F, B)` that sends an
element to its class modulo the two-sided ideal `S'(F, B)` spanned by the links with an arc
parallel to the boundary.

See more: przytycki-sikora-skein-algebras-surfaces p.2
See more: przytycki-sikora-skein-algebras-surfaces p.3 -/
def reduction (o : Manifold.Orientation I F) (B : Set F) (R : Type*) [CommRing R] (A : Rˣ) :
    MarkedSkeinModule o B R A →ₐ[R] ReducedSkeinAlgebra o B R A :=
  ReducedSkeinAlgebra.proj o B R A

end Published2.MarkedSkein
