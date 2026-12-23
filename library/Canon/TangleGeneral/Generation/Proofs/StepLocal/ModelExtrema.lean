import Canon.TangleGeneral.Generation.Proofs.StepLocal.Models
import Canon.TangleGeneral.Generation.Proofs.StepLocal.StableExtrema

/-!
# Marked members whose horizontal points are extrema have stable extrema

At a critical point of the height of a curve, framed height for a covector and for its opposite
leaves a nonzero second derivative.  So the cut models of the marked members meeting the
condition of the extrema, or a stronger one, have stable extrema.

## Main results

* `TangleGeneral.Continuous.hasStableExtrema_markedCutModel`,
  `hasStableExtrema_minimaCondition`, `hasStableExtrema_extremaCondition`.
-/

open Set Filter Canon.Bordism HigherBord
open scoped Topology

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.Continuous

variable {k : ℕ} {X : Type} [TopologicalSpace X] {G : MarkCondition k 1 (Fin (k + 1) → ℝ)}

/-- **Marked members meeting a condition stronger than that of the extrema have stable
extrema.** -/
theorem hasStableExtrema_markedCutModel (π : C(X, Plane k 1))
    (hG : ∀ {U : Set (Canon.Bordism.Ambient (k + 1))} {e : Canon.Bordism.Ambient (k + 1)}
      {w : Fin (k + 1) → ℝ}, G.Good U e w → (extremaCondition k).Good U e w) :
    (markedCutModel G π).HasStableExtrema := by
  refine (markedCutModel G π).hasStableExtrema_of_heightDeriv
    (fun {K P} _ {v} hv s e he ↦ hv.1.fst_eq_zero s e (mem_iUnion.2 ⟨0, he⟩))
    fun {K P} _ {v} hv s e he c hc hc0 hcd hmem h1 ↦ ?_
  obtain ⟨z, -, hz⟩ :=
    (isFamily_markedCutModel_iff.1 hv).exists_good (e := e) (mem_iUnion.2 ⟨0, he.1⟩)
  have hA : ∀ᶠ t in 𝓝 0, c t ∈ {y | (e.1, y) ∈ ((markedCutModel G π).base (v s)).union} :=
    hmem.mono fun t ht ↦ by
      rw [hv.1.fst_eq_zero s e (mem_iUnion.2 ⟨0, he.1⟩)]
      exact mem_iUnion.2 ⟨0, ht⟩
  exact Generation.heightDeriv_two_ne_zero_of_framed ((hG hz).1 c hc hc0 hcd hA)
    ((hG hz).2 c hc hc0 hcd hA) h1

/-- The members whose horizontal points are minima have stable extrema. -/
theorem hasStableExtrema_minimaCondition (π : C(X, Plane k 1)) :
    (markedCutModel (minimaCondition k) π).HasStableExtrema :=
  hasStableExtrema_markedCutModel π minimaCondition_good_le

/-- The members whose horizontal points are extrema have stable extrema. -/
theorem hasStableExtrema_extremaCondition (π : C(X, Plane k 1)) :
    (markedCutModel (extremaCondition k) π).HasStableExtrema :=
  hasStableExtrema_markedCutModel π fun h ↦ h

end TangleGeneral.Continuous
