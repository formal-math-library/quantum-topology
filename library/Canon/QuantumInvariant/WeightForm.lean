/-
Simple Cartan data, the index of connection, the invariant form on weights and the sum of the
positive roots.
-/
import Canon.RootSystem.Highest
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Data.Finsupp.Fintype
import Mathlib.Algebra.BigOperators.Finprod

/-!
# Weights of a simple Cartan datum in coordinates

Let `C` be a Cartan datum on a finite index type `I`, with Cartan matrix `a i j` and symmetrizers
`d i`.  As in `Canon.RootSystem.Basic`, a weight is the integer vector of its coordinates in the
fundamental weights, `x i = ⟨x, α_i^∨⟩`; the simple root `α_j` has the coordinates `i ↦ a i j`.

## Main definitions

* `QuantumGroup.CartanDatum.IsSimple`: `C` is the Cartan datum of a simple Lie algebra of finite
  dimension, with the short roots of square length `2`.
* `QuantumGroup.CartanDatum.index`: the determinant `D` of the Cartan matrix.
* `QuantumGroup.CartanDatum.weightForm`: the invariant form on the weight lattice, a rational
  number; `QuantumGroup.CartanDatum.scaledWeightForm` is its integer numerator.
* `QuantumGroup.CartanDatum.twoRho`: the sum of the positive roots, in the root lattice.
-/

open Matrix

namespace QuantumGroup

namespace CartanDatum

variable {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I)

/-- The Cartan datum `C` is that of a finite-dimensional simple complex Lie algebra, with the
invariant form normalised as in the source: `C` is of finite type and indecomposable, and some
symmetrizer is `1`, so that the form `(α_i, α_j) = d i * a i j` gives the short roots the square
length `2`. These are the data of the simple complex Lie algebras, by
`Checks.SimpleLieRoots.isSimple_iff`.

See more: habiro-le-unified-simple-lie p.36
Convention: the Lie algebra enters through its Cartan matrix and symmetrizers, the data from which the quantized enveloping algebra is built. -/
def IsSimple : Prop :=
  C.IsFiniteType ∧ C.IsIndecomposable ∧ ∃ i, C.d i = 1

/-- The determinant `D` of the Cartan matrix.  For a Cartan datum of finite type it is the index
of the root lattice `Y` in the weight lattice `X`, the order of the group `X / Y`.

See more: habiro-le-unified-simple-lie p.91
Convention: `D` is taken to be the determinant of the Cartan matrix, which the source states is equal to the order of `X / Y`; this is done for every Cartan datum, and outside finite type, where `X / Y` may be infinite, the determinant is only a default value, which may be zero or negative. -/
def index : ℤ :=
  C.cartan.det

/-- The integer `x ⬝ᵥ (diag d * adj) *ᵥ y`, where `adj` is the adjugate of the Cartan matrix:
`scaledWeightForm x y = ∑ i j, x i * d i * adj i j * y j`.  With `D` the determinant of the
Cartan matrix, it is `D` times the value at the weights `x`, `y` of the form with
`(α_i, α_j) = d i * a i j`, whose Gram matrix on the fundamental weights is `diag d * a⁻¹`.  It
is the numerator of `weightForm`, and the integer exponent `D (x, y)` of a `D`-th root of `v`
in the scalars `v ^ (x, y)`. -/
def scaledWeightForm (x y : I → ℤ) : ℤ :=
  x ⬝ᵥ (Matrix.diagonal (fun i => (C.d i : ℤ)) * C.cartan.adjugate) *ᵥ y

/-- The invariant form `(x, y)` on the weight lattice for which the short roots have the square
length `2`, in the coordinates of the fundamental weights.  It is the form with the Gram matrix
`diag d * a⁻¹` on the fundamental weights, for which `(α_i, α_j) = d i * a i j` and
`(ϖ_i, α_j) = δ i j * d i`, divided by the least of the symmetrizers.  For an indecomposable
datum of finite type the short roots are the conjugates under the Weyl group of the simple
roots with the least symmetrizer, so they have the square length `2`.  For a datum with a
symmetrizer equal to `1`, as all simple data are, `d i` is half the square length of `α_i`
and `(x, y)` is `scaledWeightForm x y / D`.

See more: habiro-le-unified-simple-lie p.36
See more: sawin-roots-of-unity p.5
Convention: a weight is the integer vector of its coordinates in the fundamental weights; the form with (α_i, α_j) = d i * a i j is divided by the least symmetrizer, so that the shortest simple roots have square length 2 for any choice of symmetrizers; the value is 0 if the Cartan matrix is singular. -/
noncomputable def weightForm (x y : I → ℤ) : ℚ :=
  C.scaledWeightForm x y / (C.index * ⨅ i, C.d i)

/-- The sum `2ρ` of the positive roots of a Cartan datum, an element of the root lattice: its
coefficient on the simple root `α_i` is the sum of the coefficients on `α_i` of the positive
roots.  For a datum of finite type it is twice the Weyl vector `ρ`, the sum of the fundamental
weights: its image in the weight lattice has all its coordinates `⟨2ρ, α_i^∨⟩` equal to `2`,
and `(2ρ, α_i) = 2 * d i`.

See more: garoufalidis-le-q-holonomic p.32
See more: kuperberg-noninvolutory-hopf p.29
Convention: a root is given by its coefficients on the simple roots; the value is `0` for a datum with infinitely many positive roots, which is not of finite type. -/
noncomputable def twoRho : I →₀ ℤ :=
  Finsupp.equivFunOnFinite.symm (∑ᶠ β ∈ C.positiveRoots, β)

end CartanDatum

end QuantumGroup
