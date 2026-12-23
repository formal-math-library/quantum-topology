import Canon.Other.Proofs.Skein.QuantumTrace.StateSum

/-!
# State sums of tangles without components

A tangle is empty exactly when all its inverse images in the pieces of a cut surface are, and then there is
exactly one compatible state, so state sums have one term.
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Canon

namespace Skein.Tangle

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F]

/-- A tangle without framed points has no components. -/
lemma support_eq_empty_iff (T : Tangle F) :
    T.support = ∅ ↔ T.numLoops = 0 ∧ T.numArcs = 0 := by
  refine ⟨fun h => ⟨?_, ?_⟩, fun ⟨hl, ha⟩ => eq_empty_of_forall_notMem fun p hp => ?_⟩
  · by_contra hn
    refine notMem_empty (T.loop ⟨0, Nat.pos_of_ne_zero hn⟩ 0) (h.subset (Or.inl ?_))
    exact mem_iUnion.2 ⟨_, mem_range_self 0⟩
  · by_contra hn
    refine notMem_empty (T.arc ⟨0, Nat.pos_of_ne_zero hn⟩ 0) (h.subset (Or.inr ?_))
    exact mem_iUnion.2 ⟨_, mem_image_of_mem _ (left_mem_Icc.2 zero_le_one)⟩
  · rcases hp with hp | hp <;> obtain ⟨i, -⟩ := mem_iUnion.1 hp
    · exact absurd i.isLt (by omega)
    · exact absurd i.isLt (by omega)

end Skein.Tangle

namespace SurfaceGluing

open Skein

variable {S : MarkedSurface} (G : SurfaceGluing S)

/-- Every framed point of the glued surface comes from one of a piece. -/
lemma exists_framedProj_eq (p : FramedPoint S.punctured) : ∃ k q, G.framedProj k q = p := by
  obtain ⟨⟨k, x⟩, hx : G.proj k x = p.proj.1⟩ := G.isQuotientMap.surjective p.proj.1
  have hd : mfderiv thickeningModel thickeningModel (G.thickProj k) (x, p.proj.2) =
      (mfderiv (𝓡∂ 2) (𝓡∂ 2) (G.proj k) x).prodMap
        (mfderiv 𝓘(ℝ) 𝓘(ℝ) (id : ℝ → ℝ) p.proj.2) :=
    mfderiv_prodMap ((G.proj_contMDiff k).mdifferentiableAt (by simp)) mdifferentiableAt_id
  have hsurj : Function.Surjective
      (mfderiv thickeningModel thickeningModel (G.thickProj k) (x, p.proj.2)) := by
    rw [hd, mfderiv_id]
    exact (G.proj_orientation k x).bijective.surjective.prodMap Function.surjective_id
  obtain ⟨v, hv⟩ := hsurj p.2
  refine ⟨k, ⟨(x, p.proj.2), v⟩, ?_⟩
  obtain ⟨⟨y, h⟩, w⟩ := p
  subst hx
  exact congrArg (Bundle.TotalSpace.mk (G.thickProj k (x, h))) hv

/-- The inverse images have no components exactly when the tangle has none. -/
lemma isEmpty_iff_of_isPreimage {α : Tangle S.punctured} {β : ∀ k, Tangle (G.piece k).punctured}
    (h : G.IsPreimage α β) :
    (∀ k, (β k).numLoops = 0 ∧ (β k).numArcs = 0) ↔ α.numLoops = 0 ∧ α.numArcs = 0 := by
  simp_rw [← Tangle.support_eq_empty_iff]
  refine ⟨fun hβ => eq_empty_of_forall_notMem fun p hp => ?_, fun hα k => by rw [h k, hα]; rfl⟩
  obtain ⟨k, q, rfl⟩ := G.exists_framedProj_eq p
  exact (hβ k ▸ (h k ▸ hp : q ∈ (β k).support) : q ∈ (∅ : Set _))

/-- A tangle without components has one compatible state on its inverse images. -/
lemma card_compatibleStates_of_empty {α : StatedTangle S.punctured}
    {β : ∀ k, Tangle (G.piece k).punctured} (hα : α.numLoops = 0 ∧ α.numArcs = 0)
    (h : G.IsPreimage α.toTangle β) : (G.compatibleStates α β).card = 1 := by
  have hβ := (G.isEmpty_iff_of_isPreimage h).2 hα
  have : ∀ k, IsEmpty (β k).End := fun k =>
    ⟨fun p => absurd p.1.isLt (by have := (hβ k).2; omega)⟩
  refine Finset.card_eq_one.2 ⟨fun k p => isEmptyElim p, Finset.ext fun s => ?_⟩
  simp only [compatibleStates, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  exact ⟨fun _ => funext fun k => funext fun p => isEmptyElim p,
    fun _ => ⟨fun k p => isEmptyElim p, fun k p => isEmptyElim p⟩⟩

end SurfaceGluing

end Canon

end
