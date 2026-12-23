/-
Complex conjugation as an isometry of hyperbolic 3-space.
-/
import Canon.Hyperbolic.UpperHalfSpace

/-!
# Complex conjugation of hyperbolic 3-space

## Main definitions

* `Published2.Hyperbolic.conjugation`: the isometry `(z, t) ↦ (conj z, t)` of the upper half-space.
-/

namespace Published2.Hyperbolic

open ComplexConjugate
open _root_.Hyperbolic

/-- The extension of complex conjugation to hyperbolic 3-space: the isometry `(z, t) ↦ (conj z, t)`
of the upper half-space, which is the reflection in the geodesic plane above the real axis. It
reverses the orientation.

See more: purcell-hyperbolic-knot-theory p.49 -/
noncomputable def conjugation : UpperHalfSpace ≃ᵢ UpperHalfSpace where
  toFun p := .mk (conj p.z) p.t p.t_pos
  invFun p := .mk (conj p.z) p.t p.t_pos
  left_inv p := UpperHalfSpace.ext (Complex.conj_conj p.z) rfl
  right_inv p := UpperHalfSpace.ext (Complex.conj_conj p.z) rfl
  isometry_toFun := .of_dist_eq fun p q => by
    show UpperHalfSpace.hyperbolicDist _ _ = UpperHalfSpace.hyperbolicDist _ _
    simp only [UpperHalfSpace.hyperbolicDist, UpperHalfSpace.mk_z, UpperHalfSpace.mk_t, ← map_sub,
      Complex.normSq_conj]

end Published2.Hyperbolic
