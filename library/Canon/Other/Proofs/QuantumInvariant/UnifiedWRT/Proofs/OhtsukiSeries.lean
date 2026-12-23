import Canon.Other.Proofs.Lemmas.QuantumInvariant.UnifiedDetermined
import Canon.Other.Proofs.QuantumInvariant.UnifiedWRT.Proofs.Existence
import Canon.Other.Proofs.Manifold.HomologySphere
import Canon.Other.Proofs.Manifold.Surgery.Presentation
import Canon.Other.Proofs.QuantumInvariant.HabiroRing
import Canon.Other.Proofs.QuantumInvariant.UnifiedWRT
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Habiro's Theorem 12.6: proof
-/

noncomputable section

namespace Canon.QuantumInvariant

/-- Habiro's Theorem 12.6: an integral homology sphere has a unified invariant, and its expansion
at `q = 1` is the Ohtsuki series.

Route: as in the proof of Theorem 12.6, the expansion of an element of the Habiro ring converges
`p`-adically at a root of odd prime power order to its value there
(`HabiroRing.hasPAdicValueAt_taylorOne`), and a series is determined by its values at the roots of
prime order (`ClosedOrientedManifold.IsUnifiedWRTInvariant.taylorOne_eq`). The unified invariant
exists by the route of `exists_unifiedWRTInvariant_proved`. -/
theorem taylorOne_eq_ohtsukiSeries_proved (M : ClosedOrientedManifold 3)
    (hM : IsIntegralHomologySphere M.carrier) :
    (∃ J : HabiroRing ℤ, M.IsUnifiedWRTInvariant hM J) ∧
      ∀ J : HabiroRing ℤ, M.IsUnifiedWRTInvariant hM J →
        M.IsOhtsukiSeries hM (PowerSeries.map (Int.castRingHom ℚ) (HabiroRing.taylorOne J)) ∧
          ∀ s : PowerSeries ℚ, M.IsOhtsukiSeries hM s →
            PowerSeries.map (Int.castRingHom ℚ) (HabiroRing.taylorOne J) = s := by
  obtain ⟨J, -, hJ⟩ := exists_unifiedWRTInvariant_proved
  exact ⟨⟨J M, hJ M hM⟩,
    fun _ hK => ⟨hK.isOhtsukiSeries_taylorOne, fun _ hs => hK.taylorOne_eq hs⟩⟩

end Canon.QuantumInvariant

end
