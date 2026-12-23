/-
Statement of Ohtsuki's asymptotics of the quantum invariants of surgeries on the figure-eight knot.
-/
import Canon.Hyperbolic.ChernSimons
import Canon.Hyperbolic.Volume
import Canon.Kirby.Surgery
import Canon.Knot.FigureEight
import Canon.Knot.Sphere
import Canon.WRT.SO3
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Quantum invariants of integral surgeries on the figure-eight knot: statement

Ohtsuki found the asymptotics of the quantum `SO(3)` invariants `τ_r` at `q = exp (4πi/r)` of the
hyperbolic integral surgeries on the figure-eight knot.

* `WRT.ohtsuki_figureEightSurgery`: the asymptotics, the non-vanishing and the volume limit.
-/

open scoped Manifold ContDiff Real Topology ComplexConjugate

open Filter Asymptotics

namespace WRT

/-- **Ohtsuki's asymptotics for surgeries on the figure-eight knot.** Let `(M, oM)` be the result
of surgery with the integer slope `p` on the figure-eight knot in the 3-sphere.  It is hyperbolic
exactly when `5 ≤ |p|`; its invariants are defined at every odd `r ≥ 3`; and in the hyperbolic
case there are a number `w ≠ 0` and a representative `c` of its Chern–Simons invariant such that
the invariants `τ r` at `q = exp (4πi/r)`, `r` odd, with value
`1` on the 3-sphere, are `w r^(3/2) exp (r (Vol M + i c) / 4π) (1 + O(1/r))`; they are not zero
for large `r`, and `(4π/r) log ‖τ r‖` tends to the volume.

Catalogue: qt-thm-w-ohtsuki-s-asymptotics-of-quantum-invariants-for
Convention: q is Jones's variable t, a positive crossing being right-handed; WRT.IsSO3Value takes A = exp(πi/r), where t = A⁻⁴ = exp(-4πi/r), and has the value 2 sin(2π/r)/√r on the 3-sphere, so τ_r is the complex conjugate of its value divided by that number.
First proved or stated (we believe): Ohtsuki (2018), On the asymptotic expansion of the quantum SU(2) invariant at q = exp(4π√−1/N) for closed hyperbolic 3-manifolds obtained by integral surgery along the figure-eight knot (asymptotics); Thurston (1980), The geometry and topology of three-manifolds (criterion for hyperbolic surgeries). -/
theorem ohtsuki_figureEightSurgery
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (hK : K.IsotopicB Knot.figureEight.toSphere) (p : ℤ)
    {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] (oM : Manifold.Orientation (𝓡 3) M)
    (hM : Kirby.IsSurgery ⟨K, fun _ => p⟩ M oM) :
    (Nonempty (Hyperbolic.CompleteStructure M) ↔ 5 ≤ |p|) ∧
      (∀ r : ℕ, Odd r → 3 ≤ r → ∃ z : ℂ, IsSO3Value r M oM z) ∧
        ∀ τ : ℕ → ℂ,
          (∀ r : ℕ, Odd r → 3 ≤ r → ∃ z : ℂ, IsSO3Value r M oM z ∧
            τ r = conj z / ((2 * Real.sin (2 * π / r) / Real.sqrt r : ℝ) : ℂ)) →
          5 ≤ |p| →
            (∃ (w : ℂ) (c : ℝ), w ≠ 0 ∧ Hyperbolic.IsChernSimonsInvariant oM c ∧
              (fun r : ℕ => τ r / (w * ((r : ℝ) ^ (3 / 2 : ℝ) : ℝ) *
                  Complex.exp (r * ((Hyperbolic.volume M).toReal + Complex.I * c) / (4 * π))) - 1)
                =O[atTop ⊓ 𝓟 {r : ℕ | Odd r}] fun r : ℕ => (r : ℝ)⁻¹) ∧
            (∀ᶠ r : ℕ in atTop ⊓ 𝓟 {r : ℕ | Odd r}, τ r ≠ 0) ∧
            Tendsto (fun r : ℕ => 4 * π / r * Real.log ‖τ r‖) (atTop ⊓ 𝓟 {r : ℕ | Odd r})
              (𝓝 (Hyperbolic.volume M).toReal) := sorry

end WRT
