/-
The formal parallel transport of the Knizhnik–Zamolodchikov connection along a path.
-/
import Canon.KZ.Holonomy

/-!
# The formal transport of the Knizhnik–Zamolodchikov connection

For elements `T_ab` of an algebra over the complex numbers the equation
`dI/ds = (ħ/2πi) ∑_{a<b} (z_a' - z_b') / (z_a - z_b) T_ab I` along a path `z` of `n` distinct
complex points is solved by iterated integrals, in each power of `ħ`. The solution that starts at
`1` is the parallel transport along the path.

## Main definitions

* `Published2.KZ.formalTransport`: the transport as a formal power series in `ħ`.
-/

namespace Published2.KZ

/-- The formal parallel transport of the Knizhnik–Zamolodchikov connection
`ω = (2πi)⁻¹ ∑_{a<b} T_ab d log (z_a - z_b)`, for elements `T_ab` of an algebra over the complex
numbers, along the path `γ` of `n` distinct complex points from the time `a` to the time `t`: the
power series in `ħ` that starts with `1` and has as coefficient of `ħ ^ k` the iterated integral
`∫_{a<s_1<⋯<s_k<t} ω(s_k) ⋯ ω(s_1)`, later times on the left.

See more: cdm-vassiliev-book p.278
See more: bar-natan-vassiliev-invariants p.21
Convention: the term of degree `k` of the source's series, with values in a completed graded algebra, is the coefficient of `ħ ^ k`. The elements `T_ab` are arbitrary; the infinitesimal braid relations make the transport depend only on the class of the path. Meant for piecewise smooth paths of distinct points. -/
noncomputable def formalTransport {n : ℕ} {A : Type*} [Ring A] [Algebra ℂ A]
    (T : {p : Fin n × Fin n // p.1 < p.2} → A) (γ : ℝ → Fin n → ℂ) (a t : ℝ) : PowerSeries A :=
  PowerSeries.mk fun k => (_root_.KZ.seriesTerm (_root_.KZ.pullbackCoeff n γ)
    (fun p => MulOpposite.op (T p)) a t k).unop

end Published2.KZ
