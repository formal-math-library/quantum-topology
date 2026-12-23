import Canon.Lemmas.HabiroRing.SeriesSum
import Canon.Lemmas.HabiroRing.ShiftedPochhammer

/-!
# The unified invariant of the Poincaré homology sphere

Habiro's unified invariant `J_M` of an integral homology sphere `M` is an element of the Habiro
ring `ℤ[q]^`.  For the Poincaré homology sphere `Σ(2, 3, 5)` it is given by the series

`∑_{n ≥ 0} qⁿ (1 - qⁿ⁺¹) (1 - qⁿ⁺²) ⋯ (1 - q²ⁿ⁺¹) / (1 - q)`,

whose term of index `n` is a polynomial divisible by `(q)_n`, so that the series converges in the
Habiro ring.

## Main definition

* `Published5.poincareSphereSeries`: the sum of this series.
-/

namespace Published5

open Polynomial

/-- The element `J_{Σ(2,3,5)} = ∑_{n ≥ 0} qⁿ (1 - qⁿ⁺¹) (1 - qⁿ⁺²) ⋯ (1 - q²ⁿ⁺¹) / (1 - q)` of the
Habiro ring, the unified invariant of Witten, Reshetikhin and Turaev of the Poincaré homology
sphere `Σ(2, 3, 5)`.  The term of index `n` is the polynomial
`qⁿ (1 + q + ⋯ + qⁿ) (1 - qⁿ⁺²) ⋯ (1 - q²ⁿ⁺¹)`.  It is divisible by `(q)_n`, so the class of the sum
modulo `(q)_m` is that of the sum of the terms of index less than `m`.

See more: habiro-unified-wrt p.61 -/
noncomputable def poincareSphereSeries : HabiroRingB :=
  HabiroRingB.seriesSum
    (fun n => HabiroRingB.ofPolynomial (X ^ n * HabiroRingB.shiftedPochhammer n)) fun n m h => by
      rw [HabiroRingB.proj_ofPolynomial, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
      exact Dvd.dvd.mul_left (HabiroRingB.qPochhammer_dvd_shiftedPochhammer h) _

end Published5
