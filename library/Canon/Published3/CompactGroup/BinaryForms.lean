import Canon.FockGoncharov.HigherTeichmuller.PrincipalHom
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# Binary forms and the irreducible representations of `SU(2)`

A `2 × 2` matrix acts on the binary forms of degree `n`, the homogeneous polynomials of degree `n`
in two variables, by linear substitution. In the basis of monomials this is a matrix with `n + 1`
rows and columns, which depends multiplicatively on the given one: the `n`-th symmetric power. On
the matrices of `SU(2)` it is the irreducible representation of dimension `n + 1`.

## Main definitions

* `Published3.binaryFormMatrix n`: the matrix of the substitution, for any commutative ring.
* `Published3.binaryFormRep n`: the representation of `SU(2)` on the binary forms of degree `n`.
-/

namespace Published3

open Matrix

/-- The `n`-th symmetric power of a `2 × 2` matrix `g`: the matrix of the linear substitution by `g`
in the binary forms of degree `n`, in the basis of the monomials `X₀ ^ (n - i) * X₁ ^ i` for
`i = 0, …, n`. The substitution puts `g 0 j * X₀ + g 1 j * X₁` for the variable `X j`.

See more: clay-harmonic-analysis-trace-formula p.677
Convention: the coefficients lie in any commutative ring, and `g` need not be invertible; the source fixes no basis, and another one gives conjugate matrices. -/
noncomputable def binaryFormMatrix {R : Type*} [CommRing R] (n : ℕ) :
    Matrix (Fin 2) (Fin 2) R →* Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
  FockGoncharov.formMatrix (n + 1)

/-- The irreducible representation `V_n` of `SU(2)` of dimension `n + 1`: the action on the binary
forms of degree `n` by linear substitution, written in the basis of monomials.

See more: roberts-classical-6j-symbols p.4
Convention: `SU(2)` acts on the linear forms as on `ℂ²`, so `V_1` is the standard representation; the basis is that of the monomials `X₀ ^ (n - i) * X₁ ^ i` for `i = 0, …, n`, not normalised. -/
noncomputable def binaryFormRep (n : ℕ) :
    specialUnitaryGroup (Fin 2) ℂ →* Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  (binaryFormMatrix n).comp (specialUnitaryGroup (Fin 2) ℂ).subtype

end Published3
