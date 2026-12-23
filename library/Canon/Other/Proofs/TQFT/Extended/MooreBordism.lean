import Canon.Other.Proofs.TQFT.Extended.Cylinder
import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# Signed point sets and Moore bordisms in a Hilbert space

The objects of the extended bordism bicategory are compact zero-dimensional submanifolds of the
Hilbert space `ℓ²` with signs in `ε`, and its 1-morphisms are Moore bordisms: one-dimensional
signed submanifolds of `ℝ × ℓ²` with a length `L ≥ 0`, which are cylinders near and beyond the
two ends of `[0, L]`.

## Main definitions

* `BordismPoints ε`: compact zero-dimensional signed submanifolds of `ℓ²`.
* `MooreBordism X Y`: bordisms from `X` to `Y`.
-/

open Set

noncomputable section

namespace Canon

/-- The Hilbert space `ℓ²` of square-summable real sequences, the ambient space of the extended
bordism bicategory; it stands for `ℝ^∞`. -/
abbrev BordismAmbient : Type := lp (fun _ : ℕ ↦ ℝ) 2

variable {ε : Type*} [InvolutiveNeg ε]

/-- A compact zero-dimensional manifold with a sign in `ε` at each point, embedded in `ℓ²`: an
object of the extended bordism bicategory. For `ε = ℤˣ` these are oriented compact
zero-manifolds, for a one-point `ε` compact zero-manifolds.



-/
@[ext]
structure BordismPoints (ε : Type*) [InvolutiveNeg ε] where
  /-- The signed points. -/
  toSubmanifold : SignedSubmanifold ε 0 BordismAmbient
  isCompact : IsCompact toSubmanifold.carrier

/-- A bordism between compact signed zero-manifolds: a one-dimensional signed submanifold of
`ℝ × ℓ²` with a length `L ≥ 0`, compact over `[0, L]`, which is the cylinder on the source over
`(-∞, δ)` and the cylinder on the target over `(L - δ, ∞)` for some `δ > 0`. This is a compact
1-bordism with a product collar attached at each end.



-/
@[ext]
structure MooreBordism (X Y : BordismPoints ε) where
  /-- The length. -/
  length : ℝ
  /-- The signed curve, prolonged by cylinders beyond both ends. -/
  toSubmanifold : SignedSubmanifold ε 1 (ℝ × BordismAmbient)
  length_nonneg : 0 ≤ length
  isCompact_slab : IsCompact (toSubmanifold.carrier ∩ Icc 0 length ×ˢ univ)
  exists_collar : ∃ δ > 0,
    SignedSubmanifold.AgreeOn (Iio δ ×ˢ univ) toSubmanifold X.toSubmanifold.cylinder ∧
      SignedSubmanifold.AgreeOn (Ioi (length - δ) ×ˢ univ) toSubmanifold Y.toSubmanifold.cylinder

end Canon
