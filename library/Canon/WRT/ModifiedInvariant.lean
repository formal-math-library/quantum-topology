/-
The modified invariant of Witten, Reshetikhin and Turaev of an integral homology sphere.
-/
import Canon.WRT.Unified
import Canon.HabiroRing.Taylor
import Canon.Lemmas.HabiroRing.Basic
import Canon.Lemmas.WRT.ExpRoot

/-!
# The modified invariant of Witten, Reshetikhin and Turaev

A unified invariant `J` of an oriented integral homology sphere `(M, o)` is an element of the
Habiro ring `ℤ[q]^`.  Its expansion in powers of `q - 1` is the Ohtsuki series
`1 + λ₁ (q - 1) + ⋯`.  The normalised element is `q^{-λ₁} J`, and the modified invariant at a
level `r ≥ 1` is the value of the normalised element at `ζ_r = exp (2 π i / r)`.

## Main definitions

* `WRT.IsModifiedInvariant.root r`: the root of unity `ζ_r = exp (2 π i / r)`.
* `WRT.IsModifiedInvariant.normalize J`: the element `q^{-λ₁} J`, for the coefficient `λ₁` of
  `q - 1` in the expansion of `J`.
* `WRT.IsModifiedInvariant.ofElement r J`: the value of the normalised element at `ζ_r`.
* `WRT.IsModifiedInvariant r M o z`: the number `z` is the modified invariant at level `r` of the
  oriented integral homology sphere `(M, o)`.
-/

open scoped Manifold ContDiff

namespace WRT

namespace IsModifiedInvariant

/-- The root of unity `ζ_r = exp (2 π i / r)`, of order `r` for `r ≥ 1`. -/
noncomputable def root (r : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / r)

/-- The normalised element `q^{-λ₁} J` of the Habiro ring, where `λ₁` is the coefficient of
`q - 1` in the expansion `ι₁(J)` of `J` in powers of `q - 1`; the variable `q` is a unit of the
Habiro ring. -/
noncomputable def normalize (J : HabiroRingB) : HabiroRingB :=
  ((HabiroRingB.isUnit_ofPolynomial_X.unit ^
      (-PowerSeries.coeff 1 (HabiroRingB.taylor (1 : ℤ) IsOfFinOrder.one J)) : HabiroRingBˣ) :
    HabiroRingB) * J

/-- The value at `q = ζ_r` of the normalised element of `J`. -/
noncomputable def ofElement (r : ℕ) (J : HabiroRingB) : ℂ :=
  HabiroRingB.eval (root r) (Complex.isOfFinOrder_exp_two_pi_mul_I_div r) (normalize J)

end IsModifiedInvariant

/-- The complex number `z` is the modified invariant `τ̃_r(M)` of Witten, Reshetikhin and Turaev
of the oriented integral homology sphere `(M, o)` at the integer `r ≥ 1`: there is a unified
invariant `J` of `(M, o)` such that `z` is the evaluation at `ζ_r = exp (2 π i / r)` of the
normalised element `q^{-λ₁} J`.  Here `λ₁`, six times the Casson invariant, is the coefficient
of `q - 1` in the Ohtsuki series of `(M, o)`, which is the expansion of `J` in powers of
`q - 1`.

See more: habiro-unified-wrt p.47
See more: habiro-unified-wrt p.47
Convention: a relation between the oriented homology sphere and the number, since the unified invariant is one (`WRT.IsUnifiedInvariant`), its existence being a theorem; `λ₁` is read from the expansion of the unified invariant at `q = 1`, which is an Ohtsuki series of `(M, o)`; only levels `r ≥ 1` occur; `M` is smooth, `o` an argument. -/
def IsModifiedInvariant (r : ℕ) (M : Type*) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    (o : Manifold.Orientation (𝓡 3) M) (z : ℂ) : Prop :=
  0 < r ∧ ∃ J : HabiroRingB, IsUnifiedInvariant M o J ∧ z = IsModifiedInvariant.ofElement r J

end WRT
