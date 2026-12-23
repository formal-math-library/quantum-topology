/-
Integrality of the quantum invariants of integral homology spheres: proof.
-/
import Canon.Bridge.Proofs.QuantumLie.HomologySphereLie
import Canon.Lemmas.HabiroRing.Basic
import Canon.Lemmas.QuantumInvariant.Relabel
import Canon.QuantumInvariant.Statements
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic

/-!
# Integrality of the quantum invariants of integral homology spheres

## Main results

* `WRT.Lie.mem_adjoin_and_isIntegral_of_isValueAt_proved`
-/

open scoped Manifold ContDiff

universe u v

namespace WRT.Lie

/-- The quantum invariants of integral homology spheres are cyclotomic integers.

Route: as in Habiro and Lê, where this is the corollary of the unified invariant. One element of
the Habiro ring takes every value of the invariant (`WRT.Lie.exists_eval_eq_of_isValueAt`), and
its evaluation at a root of unity `ξ` lies in `ℤ[ξ]` (`HabiroRingB.eval_mem_adjoin`), all of whose
elements are integral. The index set of the simple roots is renamed by numbers
(`WRT.Lie.isValueAt_iff_of_isRelabelled`). -/
theorem mem_adjoin_and_isIntegral_of_isValueAt_proved (M : Type u) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    (o : Manifold.Orientation (𝓡 3) M) (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M)
    {I : Type v} [Fintype I] [DecidableEq I] (C : QuantumGroup.CartanDatum I) (hC : C.IsSimple) :
    ∀ ξ z : ℂ, IsValueAt C ξ M o z → z ∈ Algebra.adjoin ℤ {ξ} ∧ IsIntegral ℤ z := by
  intro ξ z hz
  have hfin : IsOfFinOrder ξ := by
    obtain ⟨ζ, rfl, hv⟩ := id hz
    obtain ⟨n, hn, h1⟩ := isOfFinOrder_iff_pow_eq_one.1 (isStrongKirbyLevel_iff.1 hv.1).2.1
    refine isOfFinOrder_iff_pow_eq_one.2 ⟨n, hn, ?_⟩
    rw [IsValueAt.levelRoot, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, h1,
      one_zpow]
  obtain ⟨C', h⟩ := QuantumGroup.CartanDatum.exists_isRelabelled C (Fintype.equivFin I).symm
  obtain ⟨J, hJ⟩ := exists_eval_eq_of_isValueAt (h.isSimple hC) o hM
  have hmem : z ∈ Algebra.adjoin ℤ {ξ} := by
    rw [← hJ ξ hfin z ((isValueAt_iff_of_isRelabelled h ξ z).2 hz)]
    exact HabiroRingB.eval_mem_adjoin hfin J
  obtain ⟨n, hn, h1⟩ := isOfFinOrder_iff_pow_eq_one.1 hfin
  exact ⟨hmem,
    adjoin_le_integralClosure (IsIntegral.of_pow hn (h1 ▸ isIntegral_one)) hmem⟩

end WRT.Lie
