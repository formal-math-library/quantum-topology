/-
The reduced Kauffman bracket skein algebra of a marked surface.
-/
import Canon.Skein.MarkedSkein
import Canon.Lemmas.Skein.BoundaryParallel
import Mathlib.Algebra.Category.AlgCat.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# The reduced skein algebra of a marked surface

In the skein algebra of a marked surface `(F, B)` the classes of the links with an arc parallel
to the boundary span a submodule `S'(F, B)` which is a two-sided ideal.  The reduced skein
algebra of `(F, B)` is the quotient of the skein algebra by this ideal.

## Main definitions

* `Skein.boundaryParallelIdeal o B R A`: the submodule `S'(F, B)`, as an ideal.
* `Skein.ReducedSkeinAlgebra o B R A`: the reduced skein algebra, an algebra over `R`.
* `Skein.ReducedSkeinAlgebra.proj o B R A`: the quotient map from the skein algebra.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F]
  [ChartedSpace H F] [IsManifold I ∞ F] (o : Manifold.Orientation I F) (B : Set F) (R : Type*)
  [CommRing R] (A : Rˣ)

/-- The submodule `S'(F, B)` of the skein algebra of the marked surface `(F, B)` spanned by the
classes of the links with an arc parallel to the boundary, regarded as an ideal: it has the same
elements as `Skein.boundaryParallelSubmodule o B R A`, and it is stable under multiplication on
the left by every element of the skein algebra. -/
def boundaryParallelIdeal : Ideal (MarkedSkeinModule o B R A) where
  __ := (boundaryParallelSubmodule o B R A).toAddSubmonoid
  smul_mem' x _ hy := mul_mem_boundaryParallelSubmodule_left o R A x hy

/-- The ideal `S'(F, B)` is two-sided: it is also stable under multiplication on the right. -/
instance : (boundaryParallelIdeal o B R A).IsTwoSided :=
  ⟨fun y hx => mul_mem_boundaryParallelSubmodule_right o R A hx y⟩

/-- The reduced Kauffman bracket skein algebra `RS(F, B)` of the marked surface `(F, B)`, with
`F` oriented, over the commutative ring `R` at the unit `A`, as an algebra over `R`: the quotient
of the skein algebra `S(F, B)` by its two-sided ideal `S'(F, B)`, the submodule spanned by the
classes of the links that have an arc parallel to the boundary of the surface, with the ring
structure and the `R`-algebra structure of a quotient by a two-sided ideal.  The product of the
classes of two links is the class of their stack, the second link on top of the first.  When
`B` is empty no link has such an arc, and the reduced skein algebra is the skein algebra itself.

See more: przytycki-sikora-skein-algebras-surfaces p.2 -/
def ReducedSkeinAlgebra : AlgCat R :=
  AlgCat.of R (MarkedSkeinModule o B R A ⧸ boundaryParallelIdeal o B R A)

namespace ReducedSkeinAlgebra

/-- The quotient map from the skein algebra of a marked surface onto its reduced skein algebra,
as a homomorphism of algebras over the ground ring. -/
def proj : MarkedSkeinModule o B R A →ₐ[R] ReducedSkeinAlgebra o B R A :=
  Ideal.Quotient.mkₐ R (boundaryParallelIdeal o B R A)

end ReducedSkeinAlgebra

end Skein
