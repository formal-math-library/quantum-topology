/-
The logarithm of the plethystic exponential.
-/
import Canon.KnotsQuivers.AdamsExponential

/-!
# The logarithm of the plethystic exponential

Over a field `K = ℚ(v i)` of rational functions the plethystic exponential of a power series `f` is
the exponential of `∑_{s ≥ 1} (1/s) ψ_s f`.  In the theory of Labastida, Mariño, Ooguri and Vafa
this sum is the free energy, `f` being the series of the functions whose integrality is conjectured.

## Main definition

* `Published3.logPlethysticExp v hv hgen f`: the series `∑_{s ≥ 1} (1/s) ψ_s f`.
-/

noncomputable section

namespace Published3

/-- **The logarithm of the plethystic exponential** `Exp f` over a field `K = ℚ(v i)` of rational
functions: the power series `∑_{s ≥ 1} (1/s) ψ_s f`, where `ψ_s` raises each variable `v i` of `K`
and each variable of the power series to the power `s`, and the constant term of `f` is left out.
It is the one series without constant term whose exponential is `Exp f`.

See more: liu-peng-proof-labastida-marino p.3
See more: krss-knots-quivers-correspondence p.7
Convention: `K` is a field of rational functions over `ℚ`: the `v i` are algebraically independent and generate it, as do the variables `q`, `t` or `a`, `q` of the sources; the constant term of `f` plays no part. -/
def logPlethysticExp {K σ ι : Type*} [Field K] [CharZero K] (v : ι → K)
    (hv : AlgebraicIndependent ℚ v) (hgen : Subfield.closure (Set.range v) = ⊤)
    (f : MvPowerSeries σ K) : MvPowerSeries σ K :=
  KnotsQuivers.adamsSum (KnotsQuivers.adamsOperation v hv hgen) f

end Published3
