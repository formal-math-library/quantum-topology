/-
Faddeev's quantum dilogarithm on the real line.
-/
import Canon.StateIntegral.Dilogarithm
import Canon.Lemmas.StateIntegral.PhiProduct
import Mathlib.Topology.ContinuousMap.Bounded.Basic

/-!
# The quantum dilogarithm as a bounded function on the line

For real `b ≠ 0` the function `Φ_b` is continuous of modulus one on the real line, so that `Φ_b(A)` is a
unitary operator for every self-adjoint `A`.

## Main definitions

* `Complex.faddeevPhiLine b`: the restriction of `Φ_b` to the line.
-/

open scoped BoundedContinuousFunction

noncomputable section

namespace Complex

/-- The restriction of Faddeev's quantum dilogarithm `Φ_b` to the real line, for real `b ≠ 0`, as
a bounded continuous function; it takes its values on the unit circle. It is even in `b`.

See more: standard textbooks
See more: garoufalidis-kashaev-evaluation-state-integrals p.14
See more: andersen-kashaev-tqft-quantum-teichmuller p.30 ; fock-goncharov-quantum-dilogarithm p.33
Convention: real arguments only, the values applied to self-adjoint operators in unitarity and pentagon; at a complex argument it is `Complex.faddeevPhi`, of which this is the restriction (recovered by analytic continuation); `b` is real, and for b = 0, outside the domain, it is the constant 1. -/
def faddeevPhiLine (b : ℝ) : ℝ →ᵇ ℂ :=
  if hb : b ≠ 0 then
    BoundedContinuousFunction.ofNormedAddCommGroup (fun x : ℝ => faddeevPhi b x)
      (by simpa only [faddeevPhi, abs_abs] using
        StateIntegral.continuous_faddeevPhi_real (abs_pos.2 hb)) 1
      (fun x => by simpa only [faddeevPhi, abs_abs] using
        (StateIntegral.norm_faddeevPhi_real (abs_pos.2 hb) x).le)
  else 1

end Complex
