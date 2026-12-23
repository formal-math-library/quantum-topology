import Canon.Other.Proofs.Lemmas.Skein.MarkedBasis.Relations
import Canon.Other.Proofs.Lemmas.Skein.TangleResolution.Resolution

/-!
# Links with regular shadows are combinations of crossingless ones

A vertically framed link of a marked surface whose shadow has only transversal double points is
resolved crossing by crossing. Its class is a combination of classes of crossingless links with the
same signed ends.
-/

noncomputable section

open Set
open scoped Manifold ContDiff
open Canon.Skein

namespace Canon.Skein.Tangle

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {T : Tangle F}

/-- A vertical tangle without crossings is an embedded diagram. -/
lemma isEmbeddedDiagram_of_shadowCrossings_eq_empty (hT : T.IsVertical)
    (h : T.shadowCrossings = ∅) : T.IsEmbeddedDiagram := by
  have key : ∀ p q : T.Param, (T.pointAt p).proj.1 = (T.pointAt q).proj.1 →
      (T.pointAt p).proj = (T.pointAt q).proj := fun p q e => by
    by_contra hne
    have mem : ∀ r, (T.pointAt r).proj ∈ T.image := fun r =>
      mem_image_of_mem _ (T.range_pointAt ▸ mem_range_self r)
    exact Set.eq_empty_iff_forall_notMem.1 h (T.pointAt p).proj.1
      ⟨_, mem p, _, mem q, hne, rfl, e.symm⟩
  refine ⟨hT.loop, hT.arc, fun i j s t e => ?_, fun i j s t ht e => ?_, fun i j s hs t ht e => ?_⟩
  · exact T.isTangleBand.loops.injective i j s t (key (.inl (i, s)) (.inl (j, t)) e)
  · exact T.isTangleBand.disjoint i j s t ht (key (.inl (i, s)) (.inr (j, ⟨t, ht⟩)) e)
  · exact T.isTangleBand.injective i j s hs t ht
      (key (.inr (i, ⟨s, hs⟩)) (.inr (j, ⟨t, ht⟩)) e)

end Canon.Skein.Tangle

namespace Canon.MarkedSurface

variable {S : MarkedSurface} (R : Type*) [CommRing R] (A : Rˣ)

/-- The classes of the crossingless, vertically framed links with given signed ends. -/
def diagramClasses (E : Set ((S.punctured × ℝ) × ℤˣ)) :
    Set (S.MarkedSkeinAlgebra R A) :=
  {x | ∃ (β : StatedTangle S.punctured) (h : S.IsLink β),
    β.toTangle.IsEmbeddedDiagram ∧ β.statedEnds = E ∧ x = MarkedSkeinAlgebra.mk R A β h}

/-- A link with regular shadow is a combination of crossingless ones with its signed ends. -/
theorem mk_mem_span_diagramClasses {α : StatedTangle S.punctured} (hα : α.toTangle.IsRegular)
    (h : S.IsLink α) :
    MarkedSkeinAlgebra.mk R A α h ∈ Submodule.span R (diagramClasses R A α.statedEnds) := by
  induction hn : α.toTangle.shadowCrossings.ncard using Nat.strong_induction_on generalizing α with
  | _ n ih =>
  rcases eq_empty_or_nonempty α.toTangle.shadowCrossings with h0 | ⟨x, hx⟩
  · exact Submodule.subset_span
      ⟨α, h, Tangle.isEmbeddedDiagram_of_shadowCrossings_eq_empty hα.isVertical h0, rfl, rfl⟩
  obtain ⟨α', αA, αB, hiso, ht, hE, hrA, hrB, hcA, hcB, hEA, hEB⟩ :=
    exists_resolution S.puncturedOrientation hα hx
  have h' : S.IsLink α' := h.of_statedEnds_eq hE
  have hA : S.IsLink αA := h'.of_statedEnds_eq hEA
  have hB : S.IsLink αB := h'.of_statedEnds_eq hEB
  have hlt : (α.toTangle.shadowCrossings \ {x}).ncard < n :=
    hn ▸ ncard_sdiff_singleton_lt_of_mem hx hα.finite
  rw [MarkedSkeinAlgebra.mk_eq_of_isIsotopic h h' hiso,
    MarkedSkeinAlgebra.mk_kauffman ht h' hA hB]
  refine Submodule.add_mem _ (Submodule.smul_mem _ _ ?_) (Submodule.smul_mem _ _ ?_)
  · rw [← hE, ← hEA]
    exact ih _ hlt hrA hA (by rw [hcA])
  · rw [← hE, ← hEB]
    exact ih _ hlt hrB hB (by rw [hcB])

end Canon.MarkedSurface

end
