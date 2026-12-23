/-
The generalised volume conjecture for fundamental shadow links.
-/
import Canon.Topology.Knot.FundamentalShadowLink
import Canon.Hyperbolic.LinkConeVolume
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Growth of the coloured Jones invariants of fundamental shadow links

Colours near half the level: the leading coefficients at `q = e^{2πi/n}` grow like the exponential
of the volume of a deformed hyperbolic structure on the complement.
-/

open Filter Real
open scoped Topology

namespace FundamentalShadowLink

/-- For a fundamental shadow link `L ⊂ N` with components `L_j` there is a neighbourhood `U` of
`0` such that for `a ∈ U` the volume of `(N \ L)_a` is finite and, for natural colours `b⁽ⁿ⁾` with
`b⁽ⁿ⁾_j / n → (1 + a_j)/2`, eventually `ev_n(J) ≠ 0` and `(2π/n) log |ev_n(J)|` tends to that
volume; `J` is the invariant of `b⁽ⁿ⁾`, whose doubled colours are `2 b⁽ⁿ⁾_j`.

First proved or stated (we believe): Costantino (2007), 6j-symbols, hyperbolic structures and the volume conjecture.
See more: costantino-6j-hyperbolic-volume p.16
Catalogue: qt-thm-w-costantino-s-generalised-volume-conjecture-for-f -/
theorem tendsto_log_coloredJonesLeadingAbs {g : ℕ} (D : FundamentalShadowLink g) :
    ∃ U ∈ 𝓝 (0 : ConnectedComponents D.link → ℝ), ∀ a ∈ U,
      Hyperbolic.deformedLinkVolume D.link a ≠ ⊤ ∧
      ∀ b : ℕ → ConnectedComponents D.link → ℕ,
        (∀ j, Tendsto (fun n : ℕ => (b n j : ℝ) / n) atTop (𝓝 ((1 + a j) / 2))) →
        (∀ᶠ n : ℕ in atTop, D.coloredJonesEval n (fun j => 2 * b n j) ≠ 0) ∧
          Tendsto (fun n : ℕ => 2 * π / n * log ‖D.coloredJonesEval n fun j => 2 * b n j‖)
            atTop (𝓝 (Hyperbolic.deformedLinkVolume D.link a).toReal) := by
  sorry

end FundamentalShadowLink
