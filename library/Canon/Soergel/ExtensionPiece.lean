import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Data.Finsupp.Weight
import Mathlib.LinearAlgebra.TensorProduct.Basic

/-!
# The grading of a module with adjoined y-variables

Polynomial variables of internal degree `-2` and homological degree `2` adjoined to a bigraded
module give a bigraded module: `Soergel.extensionPiece`.
-/

open TensorProduct

noncomputable section

namespace Soergel

variable {k : Type} [CommRing k] {ι : Type} {V : Type} [AddCommGroup V] [Module k V]

/-- The part of bidegree `(a, b)` of `k[y] ⊗ V` for a family `P` of submodules of `V` indexed by
two integers: the span of the elements `y ^ m ⊗ v` with `v` of bidegree
`(a + 2 |m|, b - 2 |m|)`. A variable `y` thus has bidegree `(-2, 2)`.

See more: hogancamp-mellit-torus-link-homology p.4
Convention: each variable has bidegree (-2, 2), as p.4 prints deg y = (-2, 0, 2), the Hochschild degree 0 left out: internal degree first, homological degree second, raised by the differential; other sources use other signs. `P` is any family of submodules. -/
def extensionPiece (P : ℤ → ℤ → Submodule k V) (a b : ℤ) :
    Submodule k (MvPolynomial ι k ⊗[k] V) :=
  Submodule.span k {t | ∃ (m : ι →₀ ℕ) (v : V),
    v ∈ P (a + 2 * m.degree) (b - 2 * m.degree) ∧ MvPolynomial.monomial m (1 : k) ⊗ₜ[k] v = t}

end Soergel
