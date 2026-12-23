import Canon.TensorCat.GlobalDim
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.Galois.Notation

/-!
# Signatures of totally real algebraic numbers and of fusion categories

The field `Q̄` of algebraic numbers is `algebraicClosure ℚ ℂ`, the algebraic closure of `ℚ`
inside `ℂ`.  An automorphism `σ` of it sends a nonzero totally real algebraic number to a
positive or to a negative real number; the sign is the signature of the number at `σ`.  The
global dimension of a fusion category is totally positive, so its positive square root is
totally real, and its signatures are those of the category.

## Main definitions

* `algebraicSignature σ α`: the sign of `σ α`, as an element of `ℤˣ`.
* `TensorCat.dimensionSignature σ C`: the signature at `σ` of the positive square root of the
  global dimension of the fusion category `C` over `ℂ`.
-/

universe v u

open Classical in
/-- The signature of an algebraic number `α` at an automorphism `σ` of the field
`Q̄ = algebraicClosure ℚ ℂ` of algebraic numbers: `1` if the real number `σ α` is positive and
`-1` if it is negative.  It is meant for `α` nonzero and totally real, when `σ α` is a nonzero
real number for every `σ`.

Convention: outside the source's domain (`α` nonzero and totally real) the value is `-1` exactly when `α` is algebraic and the real part of `σ α` is negative, and `1` otherwise, in particular for `α = 0` and for transcendental `α`.

See more: nrwz-higher-central-charges p.12 -/
noncomputable def algebraicSignature
    (σ : Gal(algebraicClosure ℚ ℂ/ℚ)) (α : ℂ) : ℤˣ :=
  if ∃ h : α ∈ algebraicClosure ℚ ℂ, ((σ ⟨α, h⟩ : algebraicClosure ℚ ℂ) : ℂ).re < 0
  then -1 else 1

namespace TensorCat

open CategoryTheory MonoidalCategory

/-- The categorical dimension signature of a fusion category `C` over `ℂ` at an automorphism
`σ` of the field of algebraic numbers: the sign of `σ (√dim C)`, where `√dim C` is the
positive real square root of the global dimension `TensorCat.globalDim ℂ C`.  The global
dimension is a totally positive algebraic number, so `√dim C` is totally real and not zero,
and the sign is that of a nonzero real number.

Convention: no braiding, pivotal structure or non-degeneracy enters. For a category that is not fusion, where `globalDim` is its default `0`, the value is `1`; for a fusion category `globalDim ℂ C` is a positive real number, so taking its real part loses nothing.

See more: nrwz-higher-central-charges p.12 -/
noncomputable def dimensionSignature (σ : Gal(algebraicClosure ℚ ℂ/ℚ))
    (C : Type u) [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
    [RightRigidCategory C] : ℤˣ :=
  algebraicSignature σ ((Real.sqrt (globalDim ℂ C).re : ℝ) : ℂ)

end TensorCat
