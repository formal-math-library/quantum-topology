import Mathlib.Algebra.Field.Defs
import Mathlib.RingTheory.PowerSeries.Basic

/-!
# The `q`-dilogarithm power series

`qDilogarithmSeries q` is the power series `L₂(x; q)` of Fock and Goncharov, a `q`-deformation of
the dilogarithm whose exponential is the quantum dilogarithm `Ψ_q`.
-/

/-- The `q`-dilogarithm power series `L₂(x; q)` with parameter `q` in a field `K`: the power
series in `x` with constant coefficient `0` whose coefficient of `x ^ n`, for `n ≥ 1`, is
`(-1) ^ (n + 1) / (n * (q ^ n - q ^ (-n)))`. The field `K` may be `ℂ`, for a complex parameter,
or a field of rational functions in `q`, for a formal one.

See more: fock-goncharov-cluster-ensembles p.34
Convention: the series is meant for `q` with `n * (q ^ n - q ^ (-n)) ≠ 0` in `K` for all `n ≥ 1`; a coefficient whose denominator vanishes is `0`, by the convention that division by zero gives zero. -/
noncomputable def qDilogarithmSeries {K : Type*} [Field K] (q : K) : PowerSeries K :=
  PowerSeries.mk fun n => if n = 0 then 0 else (-1) ^ (n + 1) / (n * (q ^ n - (q ^ n)⁻¹))
