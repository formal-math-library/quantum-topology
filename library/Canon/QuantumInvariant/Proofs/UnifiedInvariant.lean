/-
The unified invariant of integral homology spheres of a simple Lie algebra: proof.
-/
import Canon.Bridge.Proofs.QuantumLie.HomologySphereLie
import Canon.Lemmas.QuantumInvariant.Relabel
import Canon.Lemmas.RootSystem.RelabelDualCoxeter
import Canon.QuantumInvariant.Statements

/-!
# The unified quantum invariant of integral homology spheres: proof

## Main results

* `WRT.Lie.existsUnique_eval_eq_of_isValueAt_proved`
-/

open scoped Manifold ContDiff

universe u v

namespace WRT.Lie

/-- The theorem of Habiro and Lê on the unified invariant of a simple Lie algebra.

Route: as in Habiro and Lê. A homology sphere is surgery on a framed link
(`Kirby.exists_isSurgery_of_isIntegralHomologySphere`), even on an algebraically split one with
framings `±1` (`Canon.ClosedOrientedManifold.exists_isFramedPresentation_isPresentedBy`). The
subalgebra of Theorem 4.9 is a core
(`Canon.FormalQuantumGroup.IsStandardData.isLegCore_coreSubring`), so that the universal invariant
of a presentation lies in its tensor power, the first half of Theorem 2.22
(`Canon.FormalQuantumGroup.IsStandardData.rootUniversalInvariant_mem_coreTensorPower`); its twisted
value lies in the Habiro ring, Theorem 7.3
(`Canon.FormalQuantumGroup.IsStandardData.twistTensorValue_mem_range_habiroSeries`), and this gives
the invariants at every root in `Z'_g`, Theorem 8.8 for the colours `Ω^g`, that is Theorem 8.1
(`Canon.FormalQuantumGroup.IsTwistTensorValue.isLieWRTInvariant_eval`). For uniqueness, the roots of
the levels lie in `Z'_g`, a part of Proposition 8.4
(`Canon.CartanDatum.IsNormalisedSimple.isWRTRoot_kirbyLevelRoot`), and separate the Habiro ring
(`Canon.CartanDatum.IsNormalisedSimple.eq_of_forall_kirbyLevelRoot`). Both halves are put together
in `WRT.Lie.exists_habiroRing_eval_iff`. Departure: the second half of Theorem 2.22, invariance
under Hoste moves, is not used; the values do not depend on the presentation by Kirby's theorem
(`Canon.ClosedOrientedManifold.IsLieWRTInvariant.unique`). The index set of the simple roots is
renamed by numbers (`WRT.Lie.isValueAt_iff_of_isRelabelled`). -/
theorem existsUnique_eval_eq_of_isValueAt_proved (M : Type u) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    (o : Manifold.Orientation (𝓡 3) M) (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M)
    {I : Type v} [Fintype I] [DecidableEq I] (C : QuantumGroup.CartanDatum I) (hC : C.IsSimple) :
    ∃! J : HabiroRingB, ∀ ζ ξ : ℂ, IsStrongKirbyLevel C ζ → ζ ^ (2 * C.index) = ξ →
      C.lacingNumber * (C.dualCoxeterNumber - 1) < orderOf ξ →
        ∀ (hξ : IsOfFinOrder ξ) (z : ℂ), IsValueAt C ξ M o z ↔ HabiroRingB.eval ξ hξ J = z := by
  obtain ⟨C', h⟩ := QuantumGroup.CartanDatum.exists_isRelabelled C (Fintype.equivFin I).symm
  have hlevel (ζ : ℂ) : IsStrongKirbyLevel C' ζ ↔ IsStrongKirbyLevel C ζ :=
    ⟨IsStrongKirbyLevel.relabel h.symm, IsStrongKirbyLevel.relabel h⟩
  obtain ⟨J, hJ, hu⟩ := exists_habiroRing_eval_iff (h.isSimple hC) o hM
  simp only [hlevel, h.index_eq, h.lacingNumber_eq, h.dualCoxeterNumber_eq,
    isValueAt_iff_of_isRelabelled h] at hJ hu
  exact ⟨J, fun ζ ξ hζ hξ _ => hJ ζ ξ hζ hξ, fun J' h' => hu J' fun ζ ξ hζ hξ hb hf =>
    (h' ζ ξ hζ hξ hb hf _).2 rfl⟩

end WRT.Lie
