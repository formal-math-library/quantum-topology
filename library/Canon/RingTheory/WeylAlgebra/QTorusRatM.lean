import Mathlib.Algebra.SkewMonoidAlgebra.Basic
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Algebra.Ring.Action.Basic

open Polynomial

noncomputable section

/-- Le's ring `T̃`: the Laurent polynomials `∑ₖ aₖ(M) Lᵏ` in `L` with coefficients `aₖ(M)` in
`R(M)`, the field of fractions of `R[M]`, with `aₖ = 0` for almost every `k` (the finite support of
Mathlib's `SkewMonoidAlgebra`). The product is `a(M) Lᵏ · b(M) Lˡ = a(M) b(t^{2k} M) L^{k+l}` on
monomials, extended additively; the ring structure is `QTorusRatM.instRing`, and the map
`b(M) ↦ b(t^{2k} M)` is `QTorusRatM.shift`.

`R` is a commutative domain, so that `R(M)` is truly a field of fractions, and `t` is a unit of `R`
(the parameter `t` enters only through the ring structure). The model is the print's
`R = ℂ[t^{±1}]` with `t` its variable (Le, pdf p. 2). Le and Tran (pp. 1–2) form the ring by
adding to `T` the inverses of all polynomials in `t` and `M`; this gives the same ring, since
`R(M)` already inverts the nonzero polynomials in `t`. At `t = 1` (more generally `t² = 1`) the
ring is commutative, which is why the test instance takes `R = ℂ[T;T⁻¹]` and `t = T`.

Not claimed here: that `T̃` is a principal left ideal domain, or that `T` embeds in `T̃` (Le, pdf
p. 3, printed there as known).

See more: Le, The colored Jones polynomial and the A-polynomial of knots
(le-colored-jones-a-polynomial), §0.1.4, pdf p. 3 (printed p. 3), the definition of `T̃`
(unnumbered).
Catalogue: qt-def-localised-quantum-torus-t-tilde. -/
def QTorusRatM (R : Type*) [CommRing R] [IsDomain R] (_t : Rˣ) : Type _ :=
  SkewMonoidAlgebra (FractionRing R[X]) (Multiplicative ℤ)

namespace QTorusRatM

variable (R : Type*) [CommRing R] (t : Rˣ)

/-- The shift of `R(M) = FractionRing R[X]` by which the product of `T̃` moves a coefficient past
`Lᵏ`: `Multiplicative.ofAdd k` acts by the ring automorphism `b(M) ↦ b(t^{2k} M)`. It is the
`k`-th power of the automorphism of `R[X]` substituting `t² X` for `X`, carried to the field of
fractions; `k ↦ shift R t (ofAdd k)` is a group homomorphism.

The shift needs no domain hypothesis on `R`, only that `t` is a unit. It is a plain definition
and not a global action on `FractionRing R[X]`, since `t` cannot be recovered from the types.

See more: Le, The colored Jones polynomial and the A-polynomial of knots
(le-colored-jones-a-polynomial), §0.1.1 and §0.1.4, pdf pp. 2–3 (printed pp. 2–3), `R := ℂ[t^{±1}]`
and the product formula of `T̃` (unnumbered).
Catalogue: qt-def-localised-quantum-torus-t-tilde-shift. -/
def shift : Multiplicative ℤ →* (FractionRing R[X] ≃+* FractionRing R[X]) :=
  letI : Invertible ((t : R) ^ 2) :=
    (t ^ 2).invertible.copy _ (by simp only [Units.val_pow_eq_pow_val])
  (IsFractionRing.ringEquivOfRingEquivHom R[X] (FractionRing R[X])).comp
    (zpowersHom (R[X] ≃+* R[X]) (algEquivCMulXAddC ((t : R) ^ 2) 0).toRingEquiv)

variable [IsDomain R]

/-- The ring structure of `T̃ = QTorusRatM R t`: the skew monoid algebra of `Multiplicative ℤ`
over `FractionRing R[X]`, for the action of `ofAdd k` by `shift R t (ofAdd k)`, that is
`b(M) ↦ b(t^{2k} M)`. So `a(M) Lᵏ · b(M) Lˡ = a(M) b(t^{2k} M) L^{k+l}` on monomials, extended
additively. Not claimed here: that the ring is a domain or a principal left ideal ring.

See more: Le, The colored Jones polynomial and the A-polynomial of knots
(le-colored-jones-a-polynomial), §0.1.4, pdf p. 3 (printed p. 3), the definition of `T̃`
(unnumbered).
Catalogue: qt-def-localised-quantum-torus-t-tilde. -/
instance instRing : Ring (QTorusRatM R t) :=
  letI : MulSemiringAction (Multiplicative ℤ) (FractionRing R[X]) :=
    MulSemiringAction.compHom (FractionRing R[X]) (shift R t)
  inferInstanceAs (Ring (SkewMonoidAlgebra (FractionRing R[X]) (Multiplicative ℤ)))

end QTorusRatM
