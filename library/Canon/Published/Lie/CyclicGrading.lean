import Mathlib.Algebra.Lie.Graded
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.BilinearMap

/-!
# Gradings of a Lie algebra by the integers modulo `N`

An automorphism of finite order `N` of a Lie algebra decomposes it into eigenspaces, which are
indexed by the integers modulo `N`: the element `x` has degree `j` when the automorphism multiplies
it by the `j`-th power of a fixed primitive root of unity. The bracket adds the degrees, and for an
invariant bilinear form, such as the Killing form, elements are orthogonal unless their degrees add
up to zero.

## Main definition

* `Published.Lie.IsCyclicGrading B 𝓛`: the subspaces `𝓛 j` form a grading by the integers modulo
  `N` that is compatible with the bilinear form `B`.
-/

namespace Published.Lie

variable {K L : Type*} [CommRing K] [LieRing L] [LieAlgebra K L]

/-- A family `𝓛` of subspaces of a Lie algebra, indexed by the integers modulo `N`, is a *grading
by the integers modulo `N`* that is compatible with the bilinear form `B` when the Lie algebra is
the direct sum of these subspaces, the bracket of elements of the degrees `i` and `j` has degree
`i + j`, and elements of the degrees `i` and `j` are orthogonal for `B` unless `i + j = 0`.

See more: standard textbooks
Convention: for `N = 0` these are gradings by the integers. -/
structure IsCyclicGrading {N : ℕ} (B : LinearMap.BilinForm K L) (𝓛 : ZMod N → Submodule K L) :
    Prop where
  /-- The subspaces make the Lie algebra a graded Lie algebra. -/
  graded : Nonempty (GradedLieAlgebra 𝓛)
  /-- Elements of the degrees `i` and `j` are orthogonal unless `i + j = 0`. -/
  orthogonal : ∀ ⦃i j⦄, i + j ≠ 0 → ∀ x ∈ 𝓛 i, ∀ y ∈ 𝓛 j, B x y = 0

end Published.Lie
