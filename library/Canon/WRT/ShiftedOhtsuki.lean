/-
The shifted Ohtsuki coefficients of an integral homology sphere.
-/
import Canon.HabiroRing.Taylor
import Canon.WRT.UnifiedSurgery
import Mathlib.RingTheory.PowerSeries.Binomial

/-!
# The shifted Ohtsuki coefficients

The unified invariant `J_M` of an integral homology sphere `M` is an element of the Habiro ring,
and its Taylor expansion at `q = 1` is a power series
`ι_1(J_M) = 1 + λ₁(M) ℏ + λ₂(M) ℏ² + ⋯` in `ℏ = q - 1` with integer coefficients, the Ohtsuki
series of `M`.  Habiro compares it with the power of `q` that has the same linear term:
`q ^ λ₁(M) = (1 + ℏ) ^ λ₁(M)`, a binomial series.  The difference begins in degree two, and its
coefficients are the shifted Ohtsuki coefficients `λ'ₖ(M) = λₖ(M) - binom(λ₁(M), k)`.

The unified invariant is given by a formula on a surgery link, `WRT.IsUnifiedSurgeryValue`, a
relation between the manifold and the element of the Habiro ring, and so the coefficients are
given by a relation as well.

## Main definitions

* `WRT.shiftedCoeff x k`: the coefficient of `ℏ ^ k` in `x - (1 + ℏ) ^ λ₁`, for a power series
  `x` with integer coefficients and its coefficient `λ₁` of `ℏ`.
* `WRT.IsShiftedOhtsukiCoeff k M o l`: the integer `l` is a shifted Ohtsuki coefficient `λ'ₖ` of
  the oriented integral homology sphere `(M, o)`.
-/

open scoped Manifold ContDiff

namespace WRT

/-- The coefficient of `ℏ ^ k` in the power series `x - (1 + ℏ) ^ λ₁`, where `x` is a power
series in `ℏ` with integer coefficients, `λ₁` is its coefficient of `ℏ`, and `(1 + ℏ) ^ λ₁` is
the binomial series `∑ₖ binom(λ₁, k) ℏᵏ` of the integer `λ₁`, which may be negative. -/
noncomputable def shiftedCoeff (x : PowerSeries ℤ) (k : ℕ) : ℤ :=
  PowerSeries.coeff k (x - PowerSeries.binomialSeries ℤ (PowerSeries.coeff 1 x))

/-- The integer `l` is a shifted Ohtsuki coefficient `λ'ₖ(M)` of the oriented integral homology
sphere `(M, o)`: there is a value `J` of the formula for the unified invariant `J_M` of `(M, o)`,
an element of the Habiro ring, such that `l` is the coefficient of `ℏ ^ k` in the power series
`ι_1(J - q ^ λ₁) = ι_1(J) - q ^ λ₁` in `ℏ = q - 1`.  Here `ι_1` is the Taylor expansion of the
Habiro ring at `q = 1`, the integer `λ₁` is the coefficient of `ℏ` in
`ι_1(J) = 1 + λ₁ ℏ + λ₂ ℏ² + ⋯`, the series that the source calls the Ohtsuki series of `M`, and
`q ^ λ₁ = (1 + ℏ) ^ λ₁` is the binomial series of `λ₁`.  So `l = λₖ - binom(λ₁, k)`, with the
generalised binomial coefficient.

The source takes `k ≥ 2`; for `k = 1` the coefficient is `0`.  That the element `J`, and with it
the coefficient, depends on the manifold alone is a theorem of Habiro; the definition does not
use it, and is a relation.

See more: habiro-unified-wrt p.46
Convention: a relation, as `WRT.IsUnifiedSurgeryValue` is: `l` is the coefficient given by a value `J` of the formula for `J_M`, and that it depends on `M` alone is a theorem; every `k` is allowed, the source has `k ≥ 2`; `q ^ λ₁(M)` is the binomial series `(1 + ℏ) ^ λ₁(M)`; `M` is smooth, `o` an argument. -/
def IsShiftedOhtsukiCoeff (k : ℕ) (M : Type*) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    (o : Manifold.Orientation (𝓡 3) M) (l : ℤ) : Prop :=
  ∃ J : HabiroRingB, IsUnifiedSurgeryValue M o J ∧
    l = shiftedCoeff (HabiroRingB.taylor (1 : ℤ) IsOfFinOrder.one J) k

end WRT
