import Canon.KnotContact.DGA
import Canon.Published2.KnotDGA.BraidRepresentation

/-!
# The grading of the knot DGA and the matrices of its generators

* `Published2.KnotDGA.grading R ι`: the grading of the algebra of the knot DGA.
* `Published2.KnotDGA.matrixB n μ V` and `Published2.KnotDGA.hatMatrixB n μ U`: the matrices `B` and
  `B̂`.
* `Published2.KnotDGA.generatorMatrix R g`: the matrices `C`, `D`, `E` and `F`.
-/

noncomputable section

namespace Published2.KnotDGA

open KnotContact

/-- The grading of the algebra of the knot DGA: the elements of degree `k` are the combinations of
the products of generators whose degrees add up to `k`.

See more: ng-knot-braid-invariants p.13
See more: ng-framed-knot-contact p.8
Convention: the degrees of `KnotContact.Generator.degree`, which are natural numbers. -/
def grading (R : Type*) [CommRing R] (ι : Type*) : ℕ → Submodule R (FreeAlgebra R (Generator ι)) :=
  NgDGA.homog R Generator.degree

variable {R : Type*} [CommRing R] (n : ℕ)

/-- The matrix `B` of the generators `b` of the framed knot DGA on `n` strands: it has `b i j` above
the diagonal, `-V μ b i j` below it and zero on it, for any `μ` and `V` in the coefficients.

See more: Ng, A topological introduction to knot contact homology (2014), Appendix
Convention: the weights of Ng's survey, as in `KnotContact.differential`. -/
def matrixB (μ V : R) : Matrix (Fin n) (Fin n) (FreeAlgebra R (Generator (Fin n))) := fun i j =>
  if h : i = j then 0 else (if i < j then 1 else -(V * μ)) • FreeAlgebra.ι R (.b ⟨(i, j), h⟩)

/-- The matrix `B̂` of the generators `b` of the framed knot DGA on `n` strands: it has `U b i j`
above the diagonal, `-μ b i j` below it and zero on it, for any `μ` and `U` in the coefficients.

See more: Ng, A topological introduction to knot contact homology (2014), Appendix
Convention: the weights of Ng's survey, as in `KnotContact.differential`. -/
def hatMatrixB (μ U : R) : Matrix (Fin n) (Fin n) (FreeAlgebra R (Generator (Fin n))) := fun i j =>
  if h : i = j then 0 else (if i < j then U else -μ) • FreeAlgebra.ι R (.b ⟨(i, j), h⟩)

/-- The matrix of a family of generators that has one member for each pair of strands: `C`, `D`, `E`
and `F` for the families `c`, `d`, `e` and `f`.

See more: ng-knot-braid-invariants p.13
See more: eens-knot-contact-homology p.5 -/
def generatorMatrix (R : Type*) [CommRing R] {ι : Type*} (g : ι → ι → Generator ι) :
    Matrix ι ι (FreeAlgebra R (Generator ι)) := fun i j => FreeAlgebra.ι R (g i j)

end Published2.KnotDGA
