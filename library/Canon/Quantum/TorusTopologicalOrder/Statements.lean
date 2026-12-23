import Canon.Quantum.EnergyLevel
import Canon.Quantum.GroundSpace
import Canon.Quantum.TorusTopologicalOrder
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-!
# Stability of topological order under quasi-local perturbations

The theorem of Bravyi, Hastings and Michalakis for commuting projector models on discrete tori:
the uniform spectral gap, and the splitting of the lowest levels below every power of the linear
size.
-/

namespace Quantum

/-- **Uniform gap stability** (Bravyi, Hastings, Michalakis). For `D`, `d`, `r`, `α` and `μ` fixed
there are `ε₀ > 0`, `C > 0` and `L₀` such that, on every torus of size `L ≥ max 2 L₀`, a
frustration-free model of commuting projectors in balls of radius `r` with topological order up to
some length `Lstar ≥ L ^ α` keeps, under a perturbation `ε ∑ V u s` with `|ε| < ε₀` and terms of
norm at most `exp (-μ s)` in the balls of radius `s ≤ L`, a gap of at least `1 - C |ε|` between
its levels number `k` and `k + 1`, for `k` the dimension of the ground space; in particular the
gap is at least `1 / 2` when also `|ε| ≤ 1 / (2 C)`.

Catalogue: qt-thm-w-bravyihastingsmichalakis-uniform-gap-stability

First proved or stated (we believe): Bravyi, Hastings, Michalakis (2010), Topological quantum order: stability under local perturbations; Bravyi, Hastings (2011), A short proof of stability of topological order under local perturbations.
See more: rowell-wang-math-tqc p.29
See more: bhm-topological-quantum-order p.7
Convention: one projector for each site; there commuting positive terms with gap at least one. The terms act on balls of radius `r`, and TQO-2 counts those whose ball lies in the given set; in Bravyi, Hastings and Michalakis they act on squares of side two, and those count whose square does.
Proved also for such terms: `LatticeDynamics.exists_uniformGap_of_nonneg`. -/
theorem torusModel_uniformGapStability (D d r : ℕ) (hD : 1 ≤ D) (hd : 2 ≤ d) (hr : 1 ≤ r)
    (α μ : ℝ) (hα : 0 < α) (hμ : 0 < μ) :
    ∃ ε₀ > (0 : ℝ), ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], 2 ≤ L → L₀ ≤ L →
      ∀ Q : (Fin D → ZMod L) → EuclideanSpace ℂ ((Fin D → ZMod L) → Fin d) →L[ℂ]
          EuclideanSpace ℂ ((Fin D → ZMod L) → Fin d),
        ∀ Lstar : ℝ, (L : ℝ) ^ α ≤ Lstar → IsTopologicallyOrdered r Q Lstar (torusBall · r) →
        ∀ V : (Fin D → ZMod L) → ℕ → EuclideanSpace ℂ ((Fin D → ZMod L) → Fin d) →L[ℂ]
            EuclideanSpace ℂ ((Fin D → ZMod L) → Fin d),
          (∀ u, ∀ s ∈ Finset.Icc 1 L, IsSelfAdjoint (V u s) ∧
            support (V u s) ⊆ (torusBall u s : Set (Fin D → ZMod L)) ∧
            ‖V u s‖ ≤ Real.exp (-(μ * s))) →
          ∀ ε : ℝ, |ε| < ε₀ →
            let k := Module.finrank ℂ (localGroundSpace (torusBall · r) Q Finset.univ)
            let H := (∑ u, Q u) + (ε : ℂ) • ∑ u, ∑ s ∈ Finset.Icc 1 L, V u s
            k < Fintype.card ((Fin D → ZMod L) → Fin d) ∧
              ∀ i j : Fin (Fintype.card ((Fin D → ZMod L) → Fin d)),
                (i : ℕ) + 1 = k → (j : ℕ) = k →
                1 - C * |ε| ≤ energyLevel H j - energyLevel H i ∧
                  (|ε| ≤ 1 / (2 * C) → 1 / 2 ≤ energyLevel H j - energyLevel H i) := sorry

/-- **Splitting below every power of the size** (Bravyi, Hastings, Michalakis). For `D`, `d`, `r`,
`μ`, `α ≤ 1` and `c > 0` fixed there is `ε₀ > 0`, and for every `k` a constant `C`, such that for
every size `L`, every frustration-free model of commuting projectors in balls of radius `r` with
topological order for the cubes of side at most `min Lstar (L - 2 r)`, where `Lstar ≥ c L ^ α`,
the ground space is the common kernel, the lowest level is `0`, and every perturbation
`ε ∑ V u s`, with `|ε| < ε₀` and terms of norm at most `exp (-μ s)` in the balls of radius
`s ≥ 1`, leaves the `g` lowest levels within `C / L ^ k`, for `g` the dimension of that kernel.

Catalogue: qt-thm-w-bravyihastingsmichalakis-stability-superpolynomi

First proved or stated (we believe): Bravyi, Hastings, Michalakis (2010), Topological quantum order: stability under local perturbations; Bravyi, Hastings (2011), A short proof of stability of topological order under local perturbations.
See more: kitaev-anyons p.7
See more: bhm-topological-quantum-order p.7
Convention: one projector for each site; there commuting positive terms with gap at least one. The terms act on balls of radius `r`, and TQO-2 counts those whose ball lies in the given set; in Bravyi, Hastings and Michalakis they act on squares of side two, and those count whose square does.
Proved also for such terms: `LatticeDynamics.exists_groundSplitting_le`. -/
theorem torusModel_groundSplitting_le (D d r : ℕ) (hD : 1 ≤ D) (hd : 2 ≤ d) (hr : 1 ≤ r)
    (μ α c : ℝ) (hμ : 0 < μ) (hα : 0 < α) (hα₁ : α ≤ 1) (hc : 0 < c) :
    ∃ ε₀ > (0 : ℝ), ∀ k : ℕ, ∃ C : ℝ, ∀ (L : ℕ) [NeZero L],
      ∀ Q : (Fin D → ZMod L) → EuclideanSpace ℂ ((Fin D → ZMod L) → Fin d) →L[ℂ]
          EuclideanSpace ℂ ((Fin D → ZMod L) → Fin d),
        ∀ Lstar : ℝ, c * (L : ℝ) ^ α ≤ Lstar →
        IsTopologicallyOrdered r Q (min Lstar ((L : ℝ) - 2 * r)) (torusBall · r) →
          let g := Module.finrank ℂ (localGroundSpace (torusBall · r) Q Finset.univ)
          groundSpace (∑ u, Q u) = localGroundSpace (torusBall · r) Q Finset.univ ∧
          (∀ i : Fin (Fintype.card ((Fin D → ZMod L) → Fin d)),
            (i : ℕ) = 0 → energyLevel (∑ u, Q u) i = 0) ∧
          ∀ V : (Fin D → ZMod L) → ℕ → EuclideanSpace ℂ ((Fin D → ZMod L) → Fin d) →L[ℂ]
              EuclideanSpace ℂ ((Fin D → ZMod L) → Fin d),
            (∀ u s, 1 ≤ s → IsSelfAdjoint (V u s) ∧
              support (V u s) ⊆ (torusBall u s : Set (Fin D → ZMod L)) ∧
              ‖V u s‖ ≤ Real.exp (-(μ * s))) →
            ∀ ε : ℝ, |ε| < ε₀ →
              let H := (∑ u, Q u) + (ε : ℂ) • ∑ u, ∑' s : ℕ, V u (s + 1)
              ∀ i j : Fin (Fintype.card ((Fin D → ZMod L) → Fin d)),
                (i : ℕ) = 0 → (j : ℕ) + 1 = g →
                energyLevel H j - energyLevel H i ≤ C / (L : ℝ) ^ k := sorry

end Quantum
