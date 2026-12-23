import Canon.LMOV.Basic
import Mathlib.RingTheory.PowerSeries.Log

/-!
# The free energy of a link

The coloured invariants of a link with `k` components are the coefficients, in the Schur functions
of `k` families of variables, of a generating series `Z`.  The free energy of the link is the
logarithm of this series.

## Main definitions

* `Published2.LinkFreeEnergy.freeEnergy W`: the free energy `F = log Z`, a series in the power sums.
-/

open Homfly

namespace Published2.LinkFreeEnergy

/-- The **free energy** `F = log Z` of a link with `k` components, whose invariant coloured by the
tuple `A` of partitions is `W A`: the logarithm of the generating series
`Z = 1 + ∑_{A ≠ 0} W_A s_A(x)`, with `s_A(x) = ∏_α s_(A^α)(x^α)`.

It is a series in the power sums of the families `x^α`.  For a tuple `μ` of partitions, not all
empty, its coefficient `F_μ` at the product `p_μ(x) = ∏_α p_(μ^α)(x^α)` is the connected part of the
coefficients of `Z`.

See more: liu-peng-proof-labastida-marino p.11
Convention: the variable with the index `(α, m)` stands for `p_(m+1)(x^α)`; as in the source the constant term of `Z` is `1`, whatever the value of `W` at the empty tuple. -/
noncomputable def freeEnergy {k : ℕ} (W : (Fin k → YoungDiagram) → AQField) :
    MvPowerSeries (Fin k × ℕ) AQField :=
  (PowerSeries.log AQField).subst (LMOV.partitionFunction W - .C (W fun _ => ⊥))

end Published2.LinkFreeEnergy
