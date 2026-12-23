import Canon.RingTheory.ZPlusRing.Basic
import Canon.RingTheory.FrobeniusPerronDim.Regular

/-!
# Frobenius–Perron numbers of bundled `ℤ₊`-rings

The dimension function itself, `ZPlusRingB.FPdim`, and the dimension `ZPlusRingB.FPdimRing` of a
fusion ring are defined in `Canon.RingTheory.FrobeniusPerronDim` for a ring with a basis; for a
bundled ring `R` they are read at `R.basis`.  Two further notions are named here.

* `ZPlusRing.frobeniusPerronDimBasis R i`: the number `λᵢ` attached to the basis element `bᵢ`.
* `FusionRing.canonicalRegularElement R`: the element of `ℝ ⊗ A` whose coordinate at each basis
  element is the dimension of that element.
-/

noncomputable section

open scoped TensorProduct

namespace ZPlusRing

variable {ι A : Type*} [Ring A]

/-- The number `λᵢ` attached to the basis element `bᵢ`: the largest non-negative real eigenvalue
of the endomorphism `x ↦ bᵢ x` of `ℝ ⊗ A`, which has the matrix of left multiplication by `bᵢ`
in the basis.

For a unital based ring of finite rank, the setting of the source, the matrix has non-negative
entries, so the eigenvalue exists.

Convention: defined for every `ℤ₊`-ring, with the value `0` when there is no largest non-negative eigenvalue, which does not happen in finite non-zero rank.

See more: rowell-stong-wang-classification-mtc p.46
See more: rowell-stong-wang-classification-mtc p.46 -/
def frobeniusPerronDimBasis (R : ZPlusRing ι A) (i : ι) : ℝ :=
  ZPlusRingB.perronEigenvalue (R.basis i)

end ZPlusRing

namespace FusionRing

variable {ι A : Type*} [Ring A]

/-- The canonical regular element of a fusion ring: the element of the real scalar extension
whose coordinate at each basis element `X` is the Frobenius–Perron dimension of `X`.  It is the
regular element with coordinate `1` at the unit.

Convention: the real scalar extension is written `ℝ ⊗[ℤ] A`, with the scalars on the left.

See more: standard textbooks
See more: egno-tensor-categories p.72 -/
def canonicalRegularElement [Fintype ι] (R : FusionRing ι A) : ℝ ⊗[ℤ] A :=
  ∑ i, ZPlusRingB.FPdim R.basis (R.basis i) ⊗ₜ[ℤ] R.basis i

end FusionRing

end
