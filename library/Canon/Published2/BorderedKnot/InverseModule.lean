import Canon.Published2.BorderedKnot.IdempotentState
import Mathlib.Algebra.Module.ZMod
import Mathlib.LinearAlgebra.Dual.Defs

/-!
# The inverse of the canonical type `DD` bimodule

The algebra `B₁ = B(m, k, S)` of a slice and its dual `B₂ = B(m, m + 1 - k, {1, …, m} \ S)` are
paired by the canonical type `DD` bimodule.  The inverse of this bimodule is a chain complex `Y` of
linear maps from `B₂` to `B₁`.  Its homology has a basis of the maps that take one idempotent of
`B₂` to the complementary idempotent of `B₁` and vanish on the other pure elements: the two algebras
are Koszul dual.

## Main definitions

* `Published2.BorderedKnot.inverseModule m k S`: the vector space `Y`.
* `Published2.BorderedKnot.inverseDifferential φ`: its differential.
-/

namespace Published2.BorderedKnot

open _root_.BorderedKnot SliceAlgebra

variable {m k : ℕ} {S : Finset ℕ}

/-- The vector space `Y` underlying the candidate for the inverse of the canonical type `DD`
bimodule.  It is spanned by the pairs `(a | b)` of a linear form `a` on the dual algebra and an
element `b` of the algebra such that the left idempotents of `a` and `b` are complementary.

See more: ozsvath-szabo-kauffman-states-bordered p.37
Convention: the pair `(a | b)` is the linear map `ξ ↦ a(ξ) b`; for the left idempotent `x` of `a`, `a(ξ x) = a(ξ)`. -/
noncomputable def inverseModule (m k : ℕ) (S : Finset ℕ) : Submodule SliceField
    (SliceAlgebra m (m + 1 - k) (Finset.Icc 1 m \ S) →ₗ[SliceField] SliceAlgebra m k S) :=
  Submodule.span SliceField {φ | ∃ (x : IdemState m k)
    (a : Module.Dual SliceField (SliceAlgebra m (m + 1 - k) (Finset.Icc 1 m \ S)))
    (b : SliceAlgebra m k S), (∀ ξ, a (ξ * idempotent (complement x)) = a ξ) ∧
      idempotent x * b = b ∧ φ = a.smulRight b}

/-- The differential of `Y`.  Besides the differentials of the two algebras it has the terms that
take `(a | b)` to `(R_i a | L_i b)`, to `(L_i a | R_i b)`, and to `(U_i a | C_i b)` or, where the
algebra has no generator `C_i`, to `(C_i a | U_i b)`.

See more: ozsvath-szabo-kauffman-states-bordered p.39
See more: ozsvath-szabo-kauffman-states-bordered p.37
Convention: the formula is applied to all linear maps `φ` between the two algebras; on `(a | b)`, the map `ξ ↦ a(ξ) b`, it is the differential of the source, where `x a` is the form `ξ ↦ a(ξ x)`. -/
noncomputable def inverseDifferential
    (φ : SliceAlgebra m (m + 1 - k) (Finset.Icc 1 m \ S) →ₗ[SliceField] SliceAlgebra m k S) :
    SliceAlgebra m (m + 1 - k) (Finset.Icc 1 m \ S) →ₗ[SliceField] SliceAlgebra m k S :=
  AddMonoidHom.toZModLinearMap 2
    { toFun ξ := differential (φ ξ) + φ (differential ξ) +
        ∑ i ∈ Finset.Icc 1 m,
          (leftShift i * φ (ξ * rightShift i) + rightShift i * φ (ξ * leftShift i)) +
        ∑ i ∈ Finset.Icc 1 m ∩ S, genC i * φ (ξ * varU i) +
        ∑ i ∈ Finset.Icc 1 m \ S, varU i * φ (ξ * genC i)
      map_zero' := by simp
      map_add' ξ η := by
        simp only [map_add, add_mul, mul_add, Finset.sum_add_distrib]
        abel }

end Published2.BorderedKnot
