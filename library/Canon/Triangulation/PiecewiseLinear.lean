/-
Triangulations that give a space the same piecewise-linear structure.
-/
import Canon.Triangulation.Basic
import Mathlib.Analysis.Convex.Basic
import Mathlib.LinearAlgebra.AffineSpace.AffineMap

/-!
# Piecewise-linearly equivalent triangulations

Two triangulations of a space are compared through the homeomorphism between their
realisations that the two homeomorphisms onto the space compose to. They give the space
the same piecewise-linear structure when this homeomorphism and its inverse are piecewise
linear, affine on each of finitely many convex pieces; the triangulations then have a common
subdivision.

## Main definitions

* `TriangulationB.IsPLEquivalent T T'`: the triangulations `T` and `T'` of a space give it the
  same piecewise-linear structure.
-/

namespace TriangulationB

variable {X : Type*} [TopologicalSpace X]

/-- The triangulations `T` and `T'` of the space `X` give it the same piecewise-linear
structure: the homeomorphism from the realisation of `T` to the realisation of `T'` that
carries a point to the point with the same image in `X` is piecewise linear, and so is its
inverse. Here a map between realisations is piecewise linear when finitely many convex sets
of the ambient space of coordinates cover the realisation and the map agrees on each of them
with an affine map between the ambient spaces. -/
def IsPLEquivalent (T T' : TriangulationB X) : Prop :=
  (∃ (ι : Type) (_ : Finite ι) (P : ι → Set (Fin T.numVertices → ℝ))
      (a : ι → (Fin T.numVertices → ℝ) →ᵃ[ℝ] (Fin T'.numVertices → ℝ)),
      (∀ j, Convex ℝ (P j)) ∧
        (∀ x : T.complex.stdRealization, ∃ j, (x : Fin T.numVertices → ℝ) ∈ P j) ∧
        ∀ (j : ι) (x : T.complex.stdRealization), (x : Fin T.numVertices → ℝ) ∈ P j →
          (T'.toHomeomorph.symm (T.toHomeomorph x) : Fin T'.numVertices → ℝ) = a j x) ∧
    ∃ (ι : Type) (_ : Finite ι) (P : ι → Set (Fin T'.numVertices → ℝ))
      (a : ι → (Fin T'.numVertices → ℝ) →ᵃ[ℝ] (Fin T.numVertices → ℝ)),
      (∀ j, Convex ℝ (P j)) ∧
        (∀ x : T'.complex.stdRealization, ∃ j, (x : Fin T'.numVertices → ℝ) ∈ P j) ∧
        ∀ (j : ι) (x : T'.complex.stdRealization), (x : Fin T'.numVertices → ℝ) ∈ P j →
          (T.toHomeomorph.symm (T'.toHomeomorph x) : Fin T.numVertices → ℝ) = a j x

end TriangulationB
