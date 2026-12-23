import Canon.Other.Proofs.Skein.Marked.QuantumAlgebra
import Mathlib.LinearAlgebra.Basis.Defs

/-!
# Positive bases over `ℤ[q^(±1)]`

A basis of an algebra over `ℤ[q^(±1)]` is positive when its structure constants are Laurent
polynomials in `q` with non-negative coefficients.

## Main definitions

* `Canon.MarkedSurface.IsQPositiveBasis`.
-/

noncomputable section

namespace Canon.MarkedSurface

/-- A basis `b` of an algebra over `ℤ[q^(±1)]` is positive when every coefficient of every product
of two basis vectors in the basis `b` has non-negative integer coefficients as a Laurent
polynomial in `q`.
-/
def IsQPositiveBasis {κ A : Type*} [Semiring A] [Algebra qCoefficientRing A]
    (b : Module.Basis κ qCoefficientRing A) : Prop :=
  ∀ i j k, b.repr (b i * b j) k ∈ nonnegLaurent

end Canon.MarkedSurface

end
