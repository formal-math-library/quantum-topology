import Canon.Other.Proofs.Lemmas.Manifold.Boundary.Manifold
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.FirstCohomology
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.FundamentalChain

/-!
# Fundamental cycles of boundaries

A path connected boundary of a compact manifold without first homology modulo two has a
fundamental cycle with any coefficients, since there every one-cocycle is a coboundary.

## Main results

* `Canon.IsTopologicalManifoldWithBoundary.exists_fundamentalChain_boundary`
-/

noncomputable section

open Finsupp Set Topology

namespace Canon

variable {X : Type} [TopologicalSpace X] {R : Type} [CommRing R] {m : ℕ}

namespace IsTopologicalManifoldWithBoundary

variable (hX : IsTopologicalManifoldWithBoundary (m + 3) X)
include hX

/-- The boundary is a manifold without boundary. -/
theorem isTopologicalManifoldWithBoundary_boundary :
    IsTopologicalManifoldWithBoundary (m + 2) (manifoldBoundary (m + 3) X) :=
  have := hX.t2Space
  have := hX.secondCountable
  isTopologicalManifoldWithBoundary_of_manifoldInterior_eq_univ
    hX.manifoldInterior_boundary_eq_univ

/-- A path connected boundary of a compact manifold without first homology modulo two has a cycle
that is a local generator at each of its points. -/
theorem exists_fundamentalChain_boundary [CompactSpace X]
    [PathConnectedSpace (manifoldBoundary (m + 3) X)]
    [Subsingleton ((EdgeTwist.trivial (manifoldBoundary (m + 3) X) (ZMod 2)).Homology univ 1)]
    (R : Type) [CommRing R] :
    ∃ μ : TwistedChains (manifoldBoundary (m + 3) X) R (m + 2),
      chainBoundary _ R (m + 1) μ = 0 ∧ ∀ y, IsLocalGenerator ∅ y μ := by
  have := compactSpace_manifoldBoundary (n := m + 3) (X := X)
  obtain ⟨μ, hμ, hgen⟩ :=
    hX.isTopologicalManifoldWithBoundary_boundary.exists_fundamentalChain_coeff
      (fun φ hφ ↦ exists_coboundary_eq_of_subsingleton_homology hφ) R
  rw [manifoldBoundary_eq_empty_iff.2 hX.manifoldInterior_boundary_eq_univ] at hμ hgen
  rw [twistedWithin_empty, Submodule.mem_bot] at hμ
  exact ⟨μ, hμ, hgen⟩

end IsTopologicalManifoldWithBoundary

end Canon
