import Canon.WRT.Unified.Proofs.HabiroRing
import Canon.WRT.Unified.Statements

/-!
# Integrality of the invariants of integral homology spheres: proof

The values at roots of unity are evaluations of the unified invariant, hence integral.

## Main results

* `WRT.exists_mem_adjoin_forall_isValue_iff_proved`
-/

open scoped Manifold ContDiff LaurentPolynomial

universe u

namespace WRT

/-- Integrality of the invariants of Witten, Reshetikhin and Turaev.

Route: Habiro's proof of Corollary 1.3: the value at `ζ` is the evaluation at `ζ` of the unified
invariant (`WRT.exists_habiroRing_forall_isValue_iff_eq_eval_proved`), and evaluations lie in
`ℤ[ζ]` (`HabiroRingB.eval_mem_adjoin`). -/
theorem exists_mem_adjoin_forall_isValue_iff_proved (M : Type u) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    (o : Manifold.Orientation (𝓡 3) M) (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M)
    (ζ : ℂ) (hζ : IsOfFinOrder ζ) (A : ℂˣ) (hA : (A : ℂ) ^ 4 = ζ)
    (hprim : IsPrimitiveRoot (A : ℂ) (4 * orderOf ζ)) :
    ∃ t ∈ Algebra.adjoin ℤ {ζ}, ∀ s : ℂ, IsValue (orderOf ζ) A M o s ↔ s = t := by
  obtain ⟨J, hJ, -⟩ := exists_habiroRing_forall_isValue_iff_eq_eval_proved M o hM
  exact ⟨_, HabiroRingB.eval_mem_adjoin hζ J, hJ ζ hζ A hA hprim⟩

end WRT
