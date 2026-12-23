import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.Algebra.Star.Basic
import Mathlib.Analysis.Complex.Basic

/-!
# The standard left inverse of the canonical endomorphism

## Main definition

* `Published2.CuntzEndomorphism.leftInverse v`
-/

namespace Published2.CuntzEndomorphism

/-- The **standard left inverse** `x ↦ n⁻¹ ∑ i, star (v i) * x * v i` of the canonical endomorphism
`x ↦ ∑ i, v i * x * star (v i)` of a Cuntz family `v` with `n` members in a complex star algebra.

See more: standard notion (Conti, Hong and Szymański, Endomorphisms of the Cuntz algebras, arXiv:1102.4875,
Section 2 (after Doplicher and Roberts, 1989))
Convention: the formula is written for every finite family `v`; it is a left inverse for a Cuntz family that is not empty. -/
noncomputable def leftInverse {ι A : Type*} [Fintype ι] [Semiring A] [StarRing A] [Algebra ℂ A]
    (v : ι → A) : A →ₗ[ℂ] A :=
  (Fintype.card ι : ℂ)⁻¹ • ∑ i, LinearMap.mulLeftRight ℂ (star (v i), v i)

end Published2.CuntzEndomorphism
