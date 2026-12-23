import Canon.Other.Proofs.FiniteType.LMO.Proofs.OmegaTopologicalInvariance
import Canon.Other.Proofs.FiniteType.LMO.Proofs.UniversalFiniteType
import Canon.Other.Proofs.Lemmas.FiniteType.YGraph.Normal.Span
import Canon.Other.Proofs.Lemmas.QuantumInvariant.Cyclotomic.Perturbative.Assembly
import Canon.Other.Proofs.FiniteType.LMO.Invariant
import Canon.Other.Proofs.Manifold.Casson.Basic
import Canon.Other.Proofs.QuantumInvariant.UnifiedWRT
import Canon.Other.Proofs.QuantumInvariant.UnifiedWRT.Proofs.Existence

/-!
# The LMO invariant determines the unified WRT invariant: proof
-/

noncomputable section

namespace Canon.QuantumInvariant

open FiniteType

/-- Two integral homology spheres with one LMO invariant have one unified invariant and the same
WRT invariant at every root of unity.

Route: as in Habiro's Section 1.3, the unified invariant exists
(`exists_unifiedWRTInvariant_proved`, his Theorem 1.2), its values at the roots of unity are the
WRT invariants, and its expansion at `q = 1` determines it (`HabiroRing.taylorOne_injective`).
Departures: his Theorem 12.6 is not used, and Ohtsuki's theorem that the LMO invariant determines
the expansion is proved directly. The coefficient of `(q - 1) ^ i` has degree `2 i + 1`
(`Perturbative.isFiniteTypeHomologySphereInvariant_coeff_taylorOne`), by a `(ζ - 1)`-adic estimate
of the WRT invariants at roots of prime order over inserted Borromean braids
(`Perturbative.exists_alternating_isWRTInvariant`), as these brackets span the filtration
(`yGraphFiltration_le_span_insertionBrackets`). So it is a functional of the LMO invariant by
universality (`lmo_universal_finite_type_proved`), whose values are unique by
`lmo_omega_topological_invariant_proved`. -/
theorem lmoInvariant_determines_unifiedWRTInvariant_proved (M M' : OrientedHomologySphere)
    (z : ℕ → TrivalentSpace ℚ) (hz : M.IsLMOInvariant z) (hz' : M'.IsLMOInvariant z) :
    (∃ J : HabiroRing ℤ, ∀ K : HabiroRing ℤ,
      (M.IsUnifiedWRTInvariant M.isIntegralHomologySphere K ↔ K = J) ∧
        (M'.IsUnifiedWRTInvariant M'.isIntegralHomologySphere K ↔ K = J)) ∧
      ∀ (r : ℕ) (ζ₄ : ℂˣ) (x : ℂ), M.IsWRTInvariant r ζ₄ x ↔ M'.IsWRTInvariant r ζ₄ x :=
  Perturbative.lmoInvariant_determines_of_universal
    (fun n hn => (lmo_omega_topological_invariant_proved n hn).2)
    lmo_universal_finite_type_proved
    yGraphFiltration_le_span_insertionBrackets exists_unifiedWRTInvariant_proved M M' z hz hz'

end Canon.QuantumInvariant

end
