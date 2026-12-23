import Canon.CategoryTheory.Dagger.Basic
import Mathlib.CategoryTheory.Preadditive.Basic
import Mathlib.RingTheory.Idempotents

/-!
# Projection-valued measures in a dagger category

A projection-valued measure with finitely many values on an object of a dagger category in which
morphisms can be added gives the projections of a measurement, one for each outcome. For
finite-dimensional Hilbert spaces these are von Neumann's projective measurements: if the state `ψ`
is measured, the outcome `i` has the probability `⟪ψ, P i ψ⟫`, and it leaves the state proportional
to `P i ψ`.

## Main definitions

* `Published.DaggerCategory.IsProjectionValuedMeasure P`: the endomorphisms `P i` form a
  projection-valued measure.
-/

universe v u

namespace Published.DaggerCategory

open CategoryTheory

variable {C : Type u} [Category.{v} C] [Preadditive C] [DaggerCategory C]

/-- The endomorphisms `P i` of an object `A` of a dagger category, for `i` in a finite set, are a
**projection-valued measure** on `A`, a complete set of orthogonal projections: each of them is
idempotent and its own adjoint, the composite of two different ones is zero, and their sum is the
identity.

See more: Heunen, Vicary, Categorical Quantum Mechanics: An Introduction (lecture notes), Definition
0.61 (§0.3.3); Landsman, Lecture Notes on C-star-Algebras, Hilbert C-star-modules, and Quantum
Mechanics, arXiv:math-ph/9807030, Definition 4.2.2; de Wolf, Quantum Computing: Lecture Notes,
arXiv:1907.09415
Convention: the object may lie in any preadditive dagger category, in place of a Hilbert space; that different projections have composite zero is then a condition of its own, while for Hilbert spaces it follows from the others. -/
structure IsProjectionValuedMeasure {ι : Type*} [Fintype ι] {A : C} (P : ι → End A) : Prop
    extends CompleteOrthogonalIdempotents P where
  /-- Each projection is its own adjoint. -/
  isSelfAdjointHom (i : ι) : IsSelfAdjointHom (P i)

end Published.DaggerCategory
