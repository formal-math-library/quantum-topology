/-
The normalized invariant form on the real span of the simple roots.
-/
import Canon.QuantumGroup.CartanDatum
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.Order.ConditionallyCompleteLattice.Indexed

/-!
# The normalized invariant form

Let `C` be the Cartan datum of a simple Lie algebra, with Cartan matrix `a` and symmetrizers
`d`.  The real span `h*_ℝ = ℝΠ` of the simple roots `α_i` is realised as `I → ℝ`: a vector holds
the coefficients on the simple roots.  The bilinear form with `(α_i, α_j) = d i * a i j` is
symmetric, invariant under the Weyl group and positive definite; divided by the least
symmetrizer it gives the short roots the square length `2`.

## Main definitions

* `QuantumGroup.CartanDatum.normalizedForm`: the normalized invariant form on `ℝΠ`.
-/

namespace QuantumGroup

namespace CartanDatum

variable {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I)

/-- The normalized invariant form `(·, ·)` on the real span `h*_ℝ = ℝΠ` of the simple roots of
a simple Lie algebra with Cartan datum `C`: the symmetric bilinear form, invariant under the
Weyl group and positive definite, in which the short roots have square length `2`.  It is the
bilinear form on `I → ℝ` with Gram matrix `(α_i, α_j) = d i * a i j / m` on the simple roots,
where `m` is the least of the symmetrizers `d i`; the number attached to a root `α` is
`d_α = (α, α) / 2`.

See more: habiro-le-unified-simple-lie p.36
Convention: an element of `ℝΠ` is the vector of its real coefficients on the simple roots; the form is given by its Gram matrix for every Cartan datum on a finite index set, and it is positive definite exactly when the datum is of finite type; for an indecomposable datum of finite type, the datum of a simple Lie algebra, the short roots are the conjugates under the Weyl group of the simple roots with the least symmetrizer. -/
noncomputable def normalizedForm : LinearMap.BilinForm ℝ (I → ℝ) :=
  Matrix.toBilin'
    (Matrix.of fun i j => (C.d i : ℝ) * (C.cartan i j : ℝ) / ((⨅ k, C.d k : ℕ) : ℝ))

end CartanDatum

end QuantumGroup
