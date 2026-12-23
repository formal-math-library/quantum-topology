import Canon.RingTheory.FrobeniusPerronDim
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.RingTheory.TensorProduct.Free

/-!
# Regular elements of a `ℤ₊`-ring

For a ring `A` with a `ℤ`-basis `b`, an element of the real scalar extension `ℝ ⊗[ℤ] A` is
regular (`IsRegularElementZPlusRing b R`) when every element of `A` acts on it from the left
through its Frobenius–Perron dimension and its coordinates in the basis `1 ⊗ b i` are positive.
-/

open Module
open scoped TensorProduct

variable {ι A : Type*} [Ring A]

/-- An element `R` of `ℝ ⊗[ℤ] A`, for a ring `A` with `ℤ`-basis `b`, is a **regular element**
when

* `(1 ⊗ x) * R = FPdim b x • R` for every `x : A`, and
* every coordinate of `R` in the basis `1 ⊗ b i` of `ℝ ⊗[ℤ] A` is positive.

The source asks this of a transitive unital `ℤ₊`-ring of finite rank, where such an element
exists and is unique up to a positive factor.

Convention: the real scalar extension is `ℝ ⊗[ℤ] A`, scalars on the left; product and scaling are taken there, the Frobenius–Perron dimension being real valued; stated for every ring with a `ℤ`-basis, where `FPdim b` keeps its convention for basis elements without a largest non-negative eigenvalue.

See more: egno-tensor-categories p.71
See more: egno-tensor-categories p.70
See more: egno-tensor-categories p.71 -/
def IsRegularElementZPlusRing (b : Basis ι ℤ A) (R : ℝ ⊗[ℤ] A) : Prop :=
  (∀ x : A, (1 : ℝ) ⊗ₜ[ℤ] x * R = ZPlusRingB.FPdim b x • R) ∧
    ∀ i, 0 < (Algebra.TensorProduct.basis ℝ b).repr R i
