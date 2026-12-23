/-
The Cayley transform of complex structures.
-/
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Algebra.Ring.Defs

/-!
# The Cayley transform of complex structures

Let `i` be a complex structure of a real vector space, that is an endomorphism whose square is minus
the identity. The complex structures `J` for which `J + i` is invertible correspond to the
endomorphisms `μ` that anticommute with `i` and for which `1 + μ` is invertible: `μ` is the Cayley
transform of `J`, and the structure `i` itself corresponds to `μ = 0`. So the complex structures
near `i` have coordinates in a vector space.

The endomorphisms here are the elements of an arbitrary ring, such as that of all real linear
endomorphisms of a vector space, or of the continuous ones of a normed space.

## Main definitions

* `Published2.CayleyTransform.cayley i J`: the Cayley transform of `J`;
* `Published2.CayleyTransform.inverseCayley i μ`: the complex structure with Cayley transform `μ`.
-/

namespace Published2.CayleyTransform

variable {A : Type*} [Ring A]

/-- The **Cayley transform** `(J + i)⁻¹ (i - J)` of the endomorphism `J` relative to the complex
structure `i`.

See more: standard textbooks
Convention: endomorphisms are elements of a ring `A`. The sign is the one for which `J` is `(1 + μ) i (1 + μ)⁻¹` for the transform `μ`. The transform is meant where `J + i` is invertible; elsewhere it is zero. -/
noncomputable def cayley (i J : A) : A := Ring.inverse (J + i) * (i - J)

/-- The **inverse Cayley transform** `(1 + μ) i (1 + μ)⁻¹`: the complex structure whose Cayley
transform relative to `i` is the endomorphism `μ`.

See more: standard textbooks
Convention: endomorphisms are elements of a ring `A`. The inverse transform is meant where `1 + μ` is invertible; elsewhere it is zero. -/
noncomputable def inverseCayley (i μ : A) : A := (1 + μ) * i * Ring.inverse (1 + μ)

end Published2.CayleyTransform
