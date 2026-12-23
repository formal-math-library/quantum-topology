/-
The exponential growth of quantum 6j-symbols at roots of unity.
-/
import Canon.RepresentationTheory.QuantumGroup.SixJ.Asymptotic
import Canon.Geometry.Hyperbolic.TruncatedTetrahedron.Volume
import Canon.TuraevViro.HalfIntegerAdmissible
import Canon.Hyperbolic.Lobachevsky
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
import Mathlib.Order.LiminfLimsup

/-!
# The growth of quantum 6j-symbols

* Colours proportional to a hyperbolic 6-tuple: the leading coefficients at `e^{2πi/n}` grow like
  the exponential of the volume of a truncated tetrahedron.
* At `e^{2πi/r}`, `r` odd: no symbol grows faster than the volume `v₈` of the regular ideal
  octahedron allows.
-/

open Filter Real UpperHalfSpace
open scoped Topology

namespace QuantumGroup

/-- The 6-tuples `θ` of positive numbers with a truncated tetrahedron `T(α)` of dihedral angles
`αᵢ = |2π(θᵢ - 1/2)|` are those of hyperbolic type; `T(α)` is hyperideal when no `θᵢ` is `1/2`, the
limit case of an edge at infinity, and it is unique up to isometry.  For `θ` of hyperbolic type and
admissible 6-tuples of half-integers `bⁿ` with `bⁿᵢ / n → θᵢ`, the value `|ev_n(bⁿ)|` is not `0`
for large `n`, so that the sum `S(bⁿ)` is not identically zero, and `(2π/n) log |ev_n(bⁿ)|` tends to
twice the volume of `T(α)`.

First proved or stated (we believe): Costantino (2007), 6j-symbols, hyperbolic structures and the volume conjecture.
See more: costantino-6j-hyperbolic-volume p.2
Convention: `ev_n` takes lowest coefficients in powers of `q - qₙ`, as on p.2; in powers of `t - e^{πi/n}`, `t² = q`, each gains a factor of modulus `2^k`, `k` the bounded order there, immaterial to the non-vanishing and the limit.
Catalogue: qt-thm-w-costantino-s-asymptotics-of-hyperbolic-type-quan -/
theorem tendsto_log_sixJLeadingAbs {θ : Fin 6 → ℝ} :
    (((∀ i, 0 < θ i) ∧ ∃ T, IsHyperidealAngleTuple θ T) ↔ IsHyperbolicAngleTuple θ) ∧
    (∀ T, IsHyperidealAngleTuple θ T → (T.IsHyperideal ↔ ∀ i, θ i ≠ 1 / 2)) ∧
    (∀ T T', IsHyperidealAngleTuple θ T → IsHyperidealAngleTuple θ T' → T.IsIsometric T') ∧
    (IsHyperbolicAngleTuple θ →
      ∀ b : ℕ → Fin 6 → ℚ, (∀ n, 2 ≤ n → IsAdmissibleSpinTuple (b n)) →
        (∀ i, Tendsto (fun n : ℕ => (b n i : ℝ) / n) atTop (𝓝 (θ i))) →
        (∀ᶠ n : ℕ in atTop, sixJLeadingAbs n (b n) ≠ 0) ∧
        ∀ T, IsHyperidealAngleTuple θ T →
          Tendsto (fun n : ℕ => 2 * π / n * log (sixJLeadingAbs n (b n))) atTop
            (𝓝 (2 * T.volume))) := by
  sorry

/-- At `q = e^{2πi/r}`, `r ≥ 3` odd, `(2π/r) log J_r ≤ v₈ + C log r / r` with one constant for
all `r`-admissible 6-tuples, where `J_r` is the absolute value of the `6j`-symbol without its
factor `2 sin (2π/r)` and `log 0 = -∞`; the same holds for the absolute value itself, and along
any sequence of 6-tuples the upper limit of `(2π/r) log J_r` is at most `v₈ = 8 Λ(π/4)`.

First proved or stated (we believe): Belletti, Detcherry, Kalfagianni, Yang (2018), Growth of quantum 6j-symbols and applications to the Volume Conjecture.
See more: bdky-growth-quantum-6j p.3
Catalogue: qt-thm-w-upper-bound-v-8-for-the-growth-of-quantum-6j-sym -/
theorem sixJMagnitude_growth_le :
    volRegularIdealOctahedron = 8 * Hyperbolic.lobachevsky (π / 4) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ (r : ℕ) (a : Fin 6 → ℕ), 3 ≤ r → Odd r →
      TuraevViro.HalfInteger.IsAdmissibleSixTuple r
        (a 0 / 2) (a 1 / 2) (a 2 / 2) (a 3 / 2) (a 4 / 2) (a 5 / 2) →
      ((2 * π / r : ℝ) : EReal) *
          ENNReal.log (ENNReal.ofReal (sixJMagnitude r a / (2 * sin (2 * π / r)))) ≤
          ((volRegularIdealOctahedron + C * (log r / r) : ℝ) : EReal) ∧
        ((2 * π / r : ℝ) : EReal) * ENNReal.log (ENNReal.ofReal (sixJMagnitude r a)) ≤
          ((volRegularIdealOctahedron + C * (log r / r) : ℝ) : EReal)) ∧
    ∀ a : ℕ → Fin 6 → ℕ,
      (∀ r, 3 ≤ r → Odd r → TuraevViro.HalfInteger.IsAdmissibleSixTuple r
        (a r 0 / 2) (a r 1 / 2) (a r 2 / 2) (a r 3 / 2) (a r 4 / 2) (a r 5 / 2)) →
      limsup (fun r : ℕ => ((2 * π / r : ℝ) : EReal) *
          ENNReal.log (ENNReal.ofReal (sixJMagnitude r (a r) / (2 * sin (2 * π / r)))))
        (atTop ⊓ 𝓟 {r | Odd r}) ≤
        (volRegularIdealOctahedron : EReal) := by
  sorry

end QuantumGroup
