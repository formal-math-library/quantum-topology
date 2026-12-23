import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# The order of a finitely presented module

Let `M` be a module over a commutative ring `R` with a finite presentation
`R^r --P--> R^s → M → 0`, where `P` is a matrix with `s` rows and `r` columns. The `s × s` minors
of `P` generate the zeroth elementary ideal (Fitting ideal) of `M`, which does not depend on the
presentation. An *order* of `M` is a greatest common divisor of these minors, that is, a
generator of the smallest principal ideal containing the zeroth elementary ideal. Over a unique
factorisation domain an order exists, and it is always unique up to multiplication by a unit.
Orders of Alexander modules are Alexander polynomials.

## Main definitions

* `Module.IsPresentationMatrix R M P`: `M` is the cokernel of `P : R^r → R^s`.
* `Module.DvdMinors R M d`: `d` divides every maximal minor of every presentation matrix of `M`.
* `Module.IsOrderB R M d`: `d` is an order of `M`.
-/

namespace Module

variable (R : Type*) [CommRing R] (M : Type*) [AddCommGroup M] [Module R M]

/-- The matrix `P`, with `s` rows and `r` columns, is a presentation matrix of the module `M`:
there is a surjective linear map `R^s → M` whose kernel is the image of `P : R^r → R^s`, so that
`R^r --P--> R^s → M → 0` is exact. -/
def IsPresentationMatrix {s r : ℕ} (P : Matrix (Fin s) (Fin r) R) : Prop :=
  ∃ p : (Fin s → R) →ₗ[R] M, Function.Surjective p ∧ LinearMap.ker p = LinearMap.range P.mulVecLin

/-- The element `d` divides every maximal minor of every presentation matrix of `M`: for a
presentation matrix `P` with `s` rows and any choice `c` of `s` distinct columns of `P`, `d`
divides the determinant of the square matrix formed by these columns. -/
def DvdMinors (d : R) : Prop :=
  ∀ (s r : ℕ) (P : Matrix (Fin s) (Fin r) R), IsPresentationMatrix R M P →
    ∀ c : Fin s ↪ Fin r, d ∣ (P.submatrix id c).det

/-- The element `d` of `R` is an *order* of the `R`-module `M`: it is a greatest common divisor of
the `s × s` minors of the presentation matrices `R^r → R^s` of `M`. Equivalently, `d` generates
the smallest principal ideal containing the zeroth elementary ideal of `M`. All presentation
matrices are taken together; they have the same ideal of maximal minors, so one of them suffices
to find an order. Two orders of `M` differ by a unit when `R` is a domain. A presentation with
fewer relations than generators has no maximal minors, and then, as for every module whose
maximal minors all vanish, the order is `0`; this is also the value for modules without any
finite presentation, which the sources do not consider.

See more: friedl-vidussi-twisted-alexander-fibered p.11
See more: friedl-vidussi-survey-twisted-alexander p.5
Convention: the greatest common divisor is taken over the maximal minors of all presentation matrices of `M` at once, which generate the same ideal for each presentation matrix; the order is `0` when there are no maximal minors or `M` has no finite presentation. -/
def IsOrderB (d : R) : Prop :=
  DvdMinors R M d ∧ ∀ e : R, DvdMinors R M e → e ∣ d

end Module
