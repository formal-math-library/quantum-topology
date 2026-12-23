/-
Cartan matrices and reflections of braidings of diagonal type.
-/
import Canon.RingTheory.HopfAlgebra.Nichols.ArithmeticRootSystem
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Reflection

/-!
# Reflections of diagonal braidings

A braiding of diagonal type with the matrix `q` has a generalised Cartan matrix, whose entries bound
the braided adjoint action in the Nichols algebra.  Its rows define the simple reflections of
`ℤ^I`, and these change the braiding to that of a second Nichols algebra.  The braidings joined by
such steps are the objects of the Weyl groupoid.

## Main definitions

* `Published3.DiagonalBraiding.bicharacter q`: the bicharacter on `ℤ^I` with the values `qᵢⱼ`.
* `Published3.DiagonalBraiding.cartanMatrix q`: the generalised Cartan matrix of `q`.
* `Published3.DiagonalBraiding.reflection q i`: the simple reflection at `i`.
* `Published3.DiagonalBraiding.reflect q i`: the matrix of the reflected braiding.
-/

namespace Published3.DiagonalBraiding

variable {I k : Type*} [Field k]

/-- The **bicharacter** of a matrix `q` of units: the bimultiplicative map on `ℤ^I` with the value
`qᵢⱼ` at the basis vectors `αᵢ` and `αⱼ`.

See more: standard textbooks -/
def bicharacter [Fintype I] (q : I → I → kˣ) (v w : I → ℤ) : kˣ :=
  (Matrix.of q).bicharacter v w

variable [DecidableEq I]

/-- The **generalised Cartan matrix** of a braiding of diagonal type with the matrix `q`: it has the
entries `2` on the diagonal, and for `i ≠ j` the number `-aᵢⱼ` is the least `m` such that
`1 + qᵢᵢ + ⋯ + qᵢᵢ ^ m = 0` or `qᵢᵢ ^ m qᵢⱼ qⱼᵢ = 1`.

Convention: `aᵢⱼ = 0` if there is no such `m`.

See more: standard textbooks -/
noncomputable def cartanMatrix (q : I → I → kˣ) : Matrix I I ℤ :=
  .of fun i j => if i = j then 2 else -(sInf {m : ℕ | (Matrix.of q).IsCartanRoot i j m} : ℕ)

variable [Fintype I]

/-- The **simple reflection** `sᵢ` of a braiding of diagonal type with the generalised Cartan matrix
`a`: the automorphism of `ℤ^I` that sends the basis vector `αⱼ` to `αⱼ - aᵢⱼ αᵢ`.

See more: standard textbooks -/
noncomputable def reflection (q : I → I → kˣ) (i : I) : (I → ℤ) ≃ₗ[ℤ] (I → ℤ) :=
  Module.reflection (x := Pi.single i 1)
    (f := LinearMap.proj i ∘ₗ (cartanMatrix q).mulVecLin) (by simp [cartanMatrix])

/-- The matrix of the **reflected braiding** at `i`: the values of the bicharacter of `q` at the
images of the basis vectors under the reflection `sᵢ`.

See more: standard textbooks -/
noncomputable def reflect (q : I → I → kˣ) (i j l : I) : kˣ :=
  bicharacter q (reflection q i (Pi.single j 1)) (reflection q i (Pi.single l 1))

end Published3.DiagonalBraiding
