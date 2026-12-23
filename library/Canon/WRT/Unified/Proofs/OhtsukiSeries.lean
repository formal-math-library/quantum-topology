/-
The unified invariant given by the surgery formula specializes to the Ohtsuki series: proof.
-/
import Canon.Bridge.Proofs.WRT.HomologySphereValues
import Canon.Bridge.Proofs.WRT.UnifiedValue
import Canon.Other.Proofs.Lemmas.QuantumInvariant.UnifiedDetermined
import Canon.WRT.Unified.Statements

/-!
# The unified invariant and the Ohtsuki series: proof
-/

open scoped Manifold ContDiff

universe u

namespace WRT

/-- The unified invariant gives the Ohtsuki series.

Route: as in Habiro's proof of Theorem 12.6. The formula has a value because every homology sphere
is surgery on an admissible link (`Kirby.exists_isAdmissible_isSurgery`) and the coloured Jones
polynomial of such a link has a value in the Habiro ring
(`WRT.IsTwistLink.exists_isCompletedJonesValue`). A value interpolates the invariants (Theorem 11.1:
`WRT.IsUnifiedSurgeryValue.isValue_iff`), and its expansion converges `p`-adically to them at the
roots of prime power order. An integral series is determined by its values at the roots of odd prime
order (Lemma 12.7: `Canon.eq_of_hasPAdicValueAt`), so the expansion is the Ohtsuki series
(`Canon.ClosedOrientedManifold.IsUnifiedWRTInvariant.taylorOne_eq`), for which (12.4) is the
definition (`WRT.interpolates_iff_convergesAtOddPrimePowers`). That there is an Ohtsuki series,
Lawrence's conjecture proved by Rozansky, is `WRT.exists_isOhtsukiSeries_and_expansion`. -/
theorem map_eq_map_taylor_of_isOhtsukiSeries_proved (M : Type u) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    (o : Manifold.Orientation (𝓡 3) M) (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M) :
    (∃ J : HabiroRingB, IsUnifiedSurgeryValue M o J) ∧
      (∃ x : PowerSeries ℤ, IsOhtsukiSeries M o x) ∧
      ∀ (J : HabiroRingB) (x : PowerSeries ℤ), IsUnifiedSurgeryValue M o J →
        IsOhtsukiSeries M o x →
        PowerSeries.map (Int.castRingHom ℚ) x =
          PowerSeries.map (Int.castRingHom ℚ) (HabiroRingB.taylor (1 : ℤ) IsOfFinOrder.one J) := by
  have hlink := fun r A hr hA =>
    exists_isSurgery_and_isWRTInvariant_of_isLinkValue (r := r) (A := A) hr hA
  refine ⟨exists_isUnifiedSurgeryValue M o hM, (exists_isOhtsukiSeries_and_expansion hlink
    Kirby.exists_isSurgery_of_isIntegralHomologySphere o hM).1, fun J x hJ hx => ?_⟩
  obtain ⟨T, Φ, -, hv⟩ :=
    exists_copy_isValue_iff hlink Kirby.exists_isSurgery_of_isIntegralHomologySphere o hM
  have hT : T.toClosedOrientedManifold.IsUnifiedWRTInvariant T.isIntegralHomologySphere
      (HabiroRingB.toOther J) := fun r hr z hz t => by
    have hord := orderOf_pow_four hr hz
    have hfin : IsOfFinOrder ((z : ℂ) ^ 4) := orderOf_pos_iff.1 (hord ▸ hr)
    have hz' := isPrimitiveRoot_val_neg hr hz
    have h1 := hJ.isValue_iff _ hfin (-z) (val_neg_pow_four z) (hord.symm ▸ hz') t
    rw [hord] at h1
    have h2 := hv r (-z) hr hz' t
    rw [neg_neg, h1] at h2
    exact h2.symm
  rw [← HabiroRingB.taylorOne_toOther]
  exact
    (hT.taylorOne_eq ⟨x, rfl, (interpolates_iff_convergesAtOddPrimePowers hv x).1 hx.2⟩).symm

end WRT
