/-
Statement of the volume conjecture of Chen and Yang for the Reshetikhin–Turaev invariants.
-/
import Canon.Hyperbolic.ChernSimons
import Canon.Hyperbolic.Volume
import Canon.WRT.SO3
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# The volume conjecture for closed hyperbolic 3-manifolds: statement

At `q = exp (2πi/r)`, `r` odd, the Reshetikhin–Turaev invariants of a closed hyperbolic 3-manifold
are conjectured to grow exponentially, with the complex volume as rate.

* `WRT.chenYangClosedVolumeConjecture`: the conjecture.
-/

open scoped Manifold ContDiff Real Topology

open Filter

namespace WRT

/-- **Chen–Yang volume conjecture for Reshetikhin–Turaev invariants.** Let `(M, oM)` be a closed
connected oriented hyperbolic 3-manifold.  At every odd `r ≥ 3` its Reshetikhin–Turaev invariant
`R r` at `q = A² = exp (2πi/r)`, `A = exp (πi/r)`, is defined: the values of the surgery formula
exist and are all equal.  For large odd `r` it is not zero,
and a logarithm `ℓ r` of it can be chosen for each `r` such that `(4πi/r) ℓ r` tends to
`c + i Vol M`, where `c` represents the Chern–Simons invariant modulo `π²`; in particular
`(4π/r) log ‖R r‖` tends to the volume.

Catalogue: qt-thm-w-chenyang-volume-conjecture-for-reshetikhinturaev
Convention: the invariant is the one value of `WRT.IsSO3Value`, its existence and uniqueness asserted: Chen and Yang's skein invariant at A = exp(πi/r), so q = A², A⁴ = exp(4πi/r); a closed hyperbolic manifold is a compact Hausdorff manifold with a complete structure; the congruence mod π² is carried by c; the suitable choice of the arguments is a choice of a logarithm for each r.
First proved or stated (we believe): Chen, Yang (2018), Volume conjectures for the Reshetikhin-Turaev and the Turaev-Viro invariants. -/
theorem chenYangClosedVolumeConjecture
    {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
    (oM : Manifold.Orientation (𝓡 3) M) (hM : Nonempty (Hyperbolic.CompleteStructure M)) :
    (∀ r : ℕ, Odd r → 3 ≤ r → ∃! z : ℂ, IsSO3Value r M oM z) ∧
      ∀ R : ℕ → ℂ, (∀ r : ℕ, Odd r → 3 ≤ r → IsSO3Value r M oM (R r)) →
        (∀ᶠ r : ℕ in atTop ⊓ 𝓟 {r : ℕ | Odd r}, R r ≠ 0) ∧
          (∃ (ℓ : ℕ → ℂ) (c : ℝ), Hyperbolic.IsChernSimonsInvariant oM c ∧
            (∀ᶠ r : ℕ in atTop ⊓ 𝓟 {r : ℕ | Odd r}, Complex.exp (ℓ r) = R r) ∧
            Tendsto (fun r : ℕ => 4 * π * Complex.I / r * ℓ r) (atTop ⊓ 𝓟 {r : ℕ | Odd r})
              (𝓝 ((c : ℂ) + (Hyperbolic.volume M).toReal * Complex.I))) ∧
          Tendsto (fun r : ℕ => 4 * π / r * Real.log ‖R r‖) (atTop ⊓ 𝓟 {r : ℕ | Odd r})
            (𝓝 (Hyperbolic.volume M).toReal) := sorry

end WRT
