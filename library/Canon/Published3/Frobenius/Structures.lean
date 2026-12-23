import Canon.Lemmas.Frobenius.GroundRing
import Canon.RingTheory.Frobenius.Separable

/-!
# The ground ring and the matrices as Frobenius algebras

Let `k` be a commutative ring.

* `Published3.Frobenius.groundRing l`: for a unit `l` of `k`, the algebra `k` with the counit
  `x ↦ l⁻¹ x`.
* `Published3.Frobenius.matrix k n`: the algebra of square matrices with the trace as counit.
-/

open scoped TensorProduct

namespace Published3.Frobenius

variable {k : Type*} [CommRing k]

/-- The **one-dimensional Frobenius algebra** `S_l` of a unit `l` of the commutative ring `k`: the
algebra `k` with the counit `x ↦ l⁻¹ x`. Its Frobenius element is `l (1 ⊗ 1)`.

See more: standard textbooks
See more: sawin-direct-sum-indecomposable-tqft p.6
Convention: the parameter `l` is the inverse of the value of the counit at `1`. -/
def groundRing (l : kˣ) : Algebra.FrobeniusStructure k k where
  counit := ((l⁻¹ : kˣ) : k) • LinearMap.id
  copairing := (l : k) • ((1 : k) ⊗ₜ[k] (1 : k))
  isBimoduleCentral w := by simpa using
    (_root_.Frobenius.isSymmetricFrobeniusTriple_groundRing l⁻¹).frobenius.central w
  lid_rTensor_copairing := by simp
  rid_lTensor_copairing := by simp

open _root_.Frobenius.MatrixWitness in
variable (k) in
/-- The **matrix algebra as a Frobenius algebra**: the counit is the trace, and the Frobenius
element is the sum of `E i j ⊗ E j i` over all pairs of indices, where `E i j` is the matrix with
the single nonzero entry `1` in row `i` and column `j`.

See more: kock-frobenius-algebras-2d-tqft-notes p.24
See more: schommer-pries-thesis-2d-extended-tqft p.260 -/
def matrix (n : Type*) [Fintype n] [DecidableEq n] :
    Algebra.FrobeniusStructure k (Matrix n n k) where
  counit := Matrix.traceLinearMap n k k
  copairing := ∑ i, ∑ j, Matrix.single i j (1 : k) ⊗ₜ[k] Matrix.single j i (1 : k)
  isBimoduleCentral := copairing_central
  lid_rTensor_copairing := lid_rTensor_trace_copairing
  rid_lTensor_copairing := rid_lTensor_trace_copairing

end Published3.Frobenius
