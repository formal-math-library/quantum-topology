import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.CrossinglessInvariance
import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.FamilyWindows
import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.ValueLemmas
import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.Smoothing
import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.WindowCore
import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.WindowMoves

/-!
# The calculus of crossings

Crossings have small windows, resolutions remove exactly their crossing and the crossing number is
constant along families; crossing windows have resolutions, which are unique up to isotopy and
persist along families. So, given the invariance of bounded discs, the state sum has its crossing
calculus.
-/

noncomputable section

open Set Filter Metric
open scoped Manifold ContDiff Topology

namespace Canon.MarkedSurface

open CurveDiagram

variable {S : MarkedSurface}

/-- The crossing calculus, from the invariance of bounded discs. -/
theorem crossingCalculus_of
    (hinv : ∀ {B B' : CurveDiagram S}, B.IsCrossingless → B'.IsCrossingless →
      B.IsIsotopic B' → ∀ k : ℕ, (∃ f : closedBall (0 : ℂ) 1 → S.carrier, Topology.IsEmbedding f ∧
        f '' {z | ‖(z : ℂ)‖ = 1} = B.image ∧
        (f '' {z | ‖(z : ℂ)‖ < 1} ∩ S.marked).ncard = k) →
      ∃ f : closedBall (0 : ℂ) 1 → S.carrier, Topology.IsEmbedding f ∧
        f '' {z | ‖(z : ℂ)‖ = 1} = B'.image ∧
        (f '' {z | ‖(z : ℂ)‖ < 1} ∩ S.marked).ncard = k) :
    CrossingCalculus S where
  exists_window hx U hU := by
    obtain ⟨φ, h1, h2, h3, -⟩ := exists_isCrossingWindow hx hU
    exact ⟨φ, h1, h2, h3⟩
  exists_resolution h := h.exists_isResolution fun x hx =>
    (CurveDiagram.exists_isResolution hx univ_mem).imp fun χ ⟨DA, DB, h1, h2, _⟩ => ⟨DA, DB, h1, h2⟩
  crossingPoints_resolution h _ := h.crossingPoints_eq
  resolution_unique h h' _ he := h.isIsotopic_or_swap h' he
  eventually_resolution h s₀ x hx := by
    filter_upwards [h.eventually_isResolution s₀ hx] with s ⟨φ, EA, EB, ψ, FA, FB, h1, h2,
        h3, h4, h5⟩
    exact ⟨φ, EA, EB, ψ, FA, FB, h1, h2, h3, h3.isCrossingWindow.mem_crossingPoints, h4, h5⟩
  ncard_crossingPoints h s := h.ncard_crossingPoints s
  crossinglessValue_eq h hD := h.crossinglessValue_eq_of hinv hD

end Canon.MarkedSurface

end
