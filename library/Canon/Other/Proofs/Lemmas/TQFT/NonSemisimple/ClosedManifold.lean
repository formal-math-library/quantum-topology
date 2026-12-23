import Canon.Other.Proofs.Lemmas.Manifold.ClosedBordism
import Canon.Other.Proofs.Manifold.EmbeddedRibbonGraph.Isotopy
import Canon.Other.Proofs.QuantumGroup.Unrolled.WeightModule
import Canon.Other.Proofs.QuantumInvariant.RibbonGraph

/-!
# A closed manifold as a bordism between empty surfaces, off the empty coloured graph

On the bordism between empty surfaces on a closed oriented 3-manifold the empty coloured graph
misses every point, and the identification carries maps and loops across.
-/

noncomputable section

open CategoryTheory Set
open scoped Manifold ContDiff

namespace Canon.ClosedManifold

variable {r : ℕ} [r.AtLeastTwo] (M : ClosedOrientedManifold 3)

variable (r) in
/-- The ribbon graph with nothing in it. -/
abbrev emptyGraph {H : Type} [TopologicalSpace H] {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (I : ModelWithCorners ℝ E H) (N : Type)
    [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] :
    EmbeddedRibbonGraph (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r)) I N :=
  (ClosedEmbeddedRibbonGraph.empty (UnrolledWeightModule r)
    (CouponColour (UnrolledWeightModule r)) I N).1

lemma image_emptyGraph {H : Type} [TopologicalSpace H] {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (I : ModelWithCorners ℝ E H) (N : Type)
    [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] :
    (emptyGraph r I N).image = ∅ :=
  eq_empty_of_forall_notMem fun x h ↦ by
    rcases h with h | h <;> obtain ⟨_, ⟨i, rfl⟩, -⟩ := h
    · exact i.elim Fin.elim0 Fin.elim0
    · exact Fin.elim0 i

lemma notMem_image (x : (closedBordism 2 M).carrier) :
    x ∈ (emptyGraph r (collarModel 2) (closedBordism 2 M).carrier).imageᶜ := fun h ↦ by
  rw [image_emptyGraph] at h
  exact h

/-- The way back to the manifold from the bordism without its empty graph. -/
def pullMap : C(↥(emptyGraph r (collarModel 2) (closedBordism 2 M).carrier).imageᶜ, M.carrier) :=
  ⟨fun p ↦ (closedBordismDiffeomorph 2 M).symm p.1,
    (closedBordismDiffeomorph 2 M).symm.continuous.comp continuous_subtype_val⟩

/-- A loop of the manifold in the bordism, off the empty graph. -/
def pushLoop (γ : C(Circle, M.carrier)) :
    C(Circle, ↥(emptyGraph r (collarModel 2) (closedBordism 2 M).carrier).imageᶜ) :=
  ⟨fun w ↦ ⟨closedBordismDiffeomorph 2 M (γ w), notMem_image M _⟩,
    ((closedBordismDiffeomorph 2 M).continuous.comp γ.continuous).subtype_mk _⟩

lemma pullMap_comp_pushLoop (γ : C(Circle, M.carrier)) :
    (pullMap (r := r) M).comp (pushLoop M γ) = γ :=
  ContinuousMap.ext fun w ↦ (closedBordismDiffeomorph 2 M).symm_apply_apply (γ w)

lemma preconnectedSpace [ConnectedSpace M.carrier] :
    PreconnectedSpace (closedBordism 2 M).carrier :=
  ((closedBordismDiffeomorph 2 M).toHomeomorph.surjective.connectedSpace
    (closedBordismDiffeomorph 2 M).continuous).toPreconnectedSpace

end Canon.ClosedManifold

end
