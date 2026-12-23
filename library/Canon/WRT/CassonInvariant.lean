/-
The Casson invariant of an integral homology sphere, through its Ohtsuki series.
-/
import Canon.HabiroRing.Taylor
import Canon.WRT.UnifiedSurgery

/-!
# The Casson invariant through the Ohtsuki series

The Ohtsuki series of an integral homology sphere `M` is a power series
`τ^O(M) = 1 + ∑_{n ≥ 1} λₙ(M) (q - 1)ⁿ` with integer coefficients, and the Casson invariant of
`M` is the number `λ(M) = λ₁(M) / 6`.  Habiro obtains the series as the expansion `ι_1(J_M)` at
`q = 1` of the unified invariant `J_M` of `M`, an element of the Habiro ring.

The unified invariant is given by a formula on a surgery link, `WRT.IsUnifiedSurgeryValue`, a
relation between the manifold and the element of the Habiro ring, and so the Casson invariant is
given by a relation as well.

## Main definitions

* `WRT.IsCassonValue.coeff J`: one sixth of the coefficient of `q - 1` in the expansion at
  `q = 1` of an element `J` of the Habiro ring.
* `WRT.IsCassonValue M o l`: the rational number `l` is a value of the Casson invariant
  `λ(M) = λ₁(M) / 6` of the oriented integral homology sphere `(M, o)`.
-/

open scoped Manifold ContDiff

namespace WRT

/-- One sixth of the coefficient of `q - 1` in the expansion `ι_1(J)` of the element `J` of the
Habiro ring in powers of `q - 1`, as a rational number; `ι_1` is the Taylor expansion of the
Habiro ring at `q = 1`. -/
noncomputable def IsCassonValue.coeff (J : HabiroRingB) : ℚ :=
  ((PowerSeries.coeff 1 (HabiroRingB.taylor (1 : ℤ) IsOfFinOrder.one J) : ℤ) : ℚ) / 6

/-- The rational number `l` is a value of the Casson invariant `λ(M)` of the oriented integral
homology sphere `(M, o)`, as the Ohtsuki series gives it: there is a value `J` of the formula for
the unified invariant `J_M` of `(M, o)`, an element of the Habiro ring, such that `l` is one
sixth of the coefficient of `q - 1` in the power series
`ι_1(J) = 1 + λ₁ (q - 1) + λ₂ (q - 1)² + ⋯`; that is, `l = λ₁ / 6`.  Here `ι_1` is the Taylor
expansion of the Habiro ring at `q = 1`, and `ι_1(J_M)` is the series that the source calls the
Ohtsuki series `τ^O(M)` of `M`.

That the element `J`, and with it the number `l`, depends on the manifold alone is a theorem of
Habiro; the definition does not use it, and is a relation.

See more: habiro-unified-wrt p.42
See more: habiro-unified-wrt p.42
Convention: the Ohtsuki series is taken as the source has it, `τ^O(M) = ι_1(J_M)`, the expansion at `q = 1` of a value `J` of the formula for `J_M` (`WRT.IsUnifiedSurgeryValue`); a relation, as that is: that `l` depends on `M` alone is a theorem; `M` is smooth, `o` an argument. -/
def IsCassonValue (M : Type*) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] (o : Manifold.Orientation (𝓡 3) M) (l : ℚ) : Prop :=
  ∃ J : HabiroRingB, IsUnifiedSurgeryValue M o J ∧ l = IsCassonValue.coeff J

end WRT
