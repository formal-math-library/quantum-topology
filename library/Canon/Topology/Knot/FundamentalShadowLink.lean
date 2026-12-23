/-
The evaluations of the coloured Jones invariants of fundamental shadow links at roots of unity.
-/
import Canon.Lemmas.FurtherTheory.ShadowLinkRational

/-!
# Evaluations of the coloured Jones invariants

The coloured Jones invariant of a fundamental shadow link is a rational function of `q^{1/2}` with
rational coefficients, so it has a Laurent series at each root of unity.  The evaluation there is the
coefficient of the lowest term.
-/

noncomputable section

open QuantumGroup

namespace FundamentalShadowLink

variable {g : ℕ} (D : FundamentalShadowLink g)

/-- The evaluation `ev_n(J_b)` of `J_b` at `q_n = e^{2πi/n}`, that is at `A = e^{πi/(2n)}`: the
complex number that is the coefficient of the lowest term in the Laurent series of `J_b` in `q`
around `q_n`.  Here `J_b` is the element of `ℚ(t)`, `t = q^{1/2}`, with the values of
`FurtherTheory.coloredJonesInvariant`, and `t` is the branch with the value `e^{πi/n}` at `q_n`.

See more: costantino-6j-hyperbolic-volume p.3
See more: costantino-6j-hyperbolic-volume p.16
See more: costantino-6j-hyperbolic-volume p.15
Convention: the page has `J_b` as a function of `q^{1/2}`, here the branch near `q_n` with the value `e^{πi/n}`; `c` holds the doubled colours; the lowest coefficient of the zero function is `0`; meant for `n ≥ 1`. -/
def coloredJonesEval (n : ℕ) (c : ConnectedComponents D.link → ℕ) : ℂ :=
  meromorphicTrailingCoeffAt (fun q => RatFunc.eval (algebraMap ℚ ℂ) (sqrtNearRoot n q)
      (FurtherTheory.existsUnique_ratFunc_coloredJonesInvariant D c).choose)
    (Complex.exp (2 * Real.pi * Complex.I / n))

end FundamentalShadowLink
