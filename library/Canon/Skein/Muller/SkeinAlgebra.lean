/-
The skein algebra of a marked surface, as an algebra.
-/
import Canon.Skein.MullerAlgebra
import Mathlib.Algebra.Category.AlgCat.Basic

/-!
# The skein algebra of a marked surface

The skein module of a marked surface with the superposition product is an associative algebra
over the ground ring, with the class of the empty link as unit: the skein algebra of the marked
surface.

## Main definitions

* `Skein.mullerSkeinAlgebra o P R q`: the skein algebra of the marked surface `(S, P)`, an
  object of the category of `R`-algebras: the skein module `Skein.MullerSkein o P R q` with the
  product `Skein.MullerSkein.mul` and the class of the empty link as unit.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  (o : Manifold.Orientation I S) (P : Set S) (R : Type*) [CommRing R] (q : Rˣ)

/-- The skein algebra of the marked surface `(S, P)` over the commutative ring `R` at the unit
`q`: the skein module `Skein.MullerSkein o P R q` with the superposition product
`Skein.MullerSkein.mul`, for which the product of the classes of two links is the class of the
first placed over the second, and with the class of the empty link as unit.  It is an
associative algebra over `R`, given here as an object of the category of `R`-algebras; its
elements are those of the skein module.

See more: muller-skein-cluster-marked-surfaces p.12
Convention: the first factor crosses over the second, as in the source; the ground ring is any commutative ring R with a unit q, the source's being the Laurent polynomials in q^(1/2) over the integers; S is any oriented manifold and P any subset, as for the skein module. -/
def mullerSkeinAlgebra : AlgCat R :=
  AlgCat.of R (MullerSkein o P R q)

end Skein
