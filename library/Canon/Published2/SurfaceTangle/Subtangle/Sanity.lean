/-
Tests for subtangles.
-/
import Canon.Lemmas.Skein.TangleStates
import Canon.Published2.SurfaceTangle.Subtangle

/-!
# Tests for subtangles

All components of a tangle form the tangle itself, and no components form the empty tangle.  The
components of a subtangle are components of the tangle.  When one tangle is stacked on another, the
components that reach a positive height are those of the upper tangle.
-/

namespace Published2.SubtangleSanity

open scoped Manifold ContDiff
open Set Skein SurfaceTangle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I ∞ S] {L : Type*}

/-- All components of a tangle form the tangle. -/
theorem subtangle_univ (T : SurfaceTangle I S L) : subtangle T univ = T := by
  have h : Subtype.val '' (ConnectedComponents.mk ⁻¹' (univ : Set (ConnectedComponents ↥T.1.1))) =
      T.1.1 := by
    rw [preimage_univ, image_univ, Subtype.range_coe]
  refine Subtype.ext (Prod.ext h (funext fun l => ?_))
  refine (congrArg (T.1.2 l ∩ ·) h).trans (inter_eq_left.2 fun p hp => ?_)
  exact (T.ends_subset_inter_boundary l hp).1

/-- No components form the empty tangle. -/
theorem subtangle_empty (T : SurfaceTangle I S L) : subtangle T ∅ = SurfaceTangle.empty I S L := by
  refine Subtype.ext (Prod.ext ?_ (funext fun l => ?_))
  · exact (congrArg _ preimage_empty).trans (image_empty _)
  · refine (congrArg (fun A => T.1.2 l ∩ A)
      ((congrArg _ preimage_empty).trans (image_empty _))).trans
      (inter_empty _)

/-- The components of a subtangle are components of the tangle. -/
theorem connectedComponentIn_subtangle (T : SurfaceTangle I S L)
    (K : Set (ConnectedComponents ↥T.1.1)) {p : S × ℝ} (hp : p ∈ (subtangle T K).1.1) :
    connectedComponentIn (subtangle T K).1.1 p = connectedComponentIn T.1.1 p := by
  refine (connectedComponentIn_mono p (Subtype.coe_image_subset _ _)).antisymm ?_
  obtain ⟨x, hx, rfl⟩ := hp
  refine isPreconnected_connectedComponentIn.subset_connectedComponentIn
    (mem_connectedComponentIn x.2) ?_
  rw [connectedComponentIn_eq_image x.2]
  rintro _ ⟨y, hy, rfl⟩
  exact ⟨y, by rwa [mem_preimage, ConnectedComponents.coe_eq_coe'.2 hy], rfl⟩

/-- In a stack of two tangles, the components with a point at a positive height form the upper
tangle, stacked on the empty one. -/
theorem subtangle_stack (T T' : SurfaceTangle I S L) :
    subtangle (StatedTangle.stack T T')
        {e | ∃ p : ↥(StatedTangle.stack T T').1.1, ConnectedComponents.mk p = e ∧ 0 < p.1.2} =
      StatedTangle.stack T (SurfaceTangle.empty I S L) := by
  have h0 : ∀ p ∈ (StatedTangle.stack T T').1.1, p.2 ≠ 0 := fun p hp =>
    Height.snd_ne_zero_of_mem_layers hp
  have h : Subtype.val '' (ConnectedComponents.mk ⁻¹' {e | ∃ p : ↥(StatedTangle.stack T T').1.1,
      ConnectedComponents.mk p = e ∧ 0 < p.1.2}) =
      {p | p ∈ (StatedTangle.stack T T').1.1 ∧ 0 < p.2} := by
    ext q
    constructor
    · rintro ⟨x, ⟨p, hp, hpos⟩, rfl⟩
      refine ⟨x.2, ?_⟩
      rcases pos_or_neg_of_isPreconnected (isPreconnected_connectedComponent (x := x) |>.image _
        continuous_subtype_val.continuousOn) (by rintro _ ⟨y, -, rfl⟩; exact h0 _ y.2) with h | h
      · exact h _ (mem_image_of_mem _ mem_connectedComponent)
      · exact absurd hpos (h _ (mem_image_of_mem _ (ConnectedComponents.coe_eq_coe'.1 hp))).not_gt
    · exact fun hq => ⟨⟨q, hq.1⟩, ⟨⟨q, hq.1⟩, rfl, hq.2⟩, rfl⟩
  have hup (A B : Set (S × ℝ)) : (Prod.map id Height.up '' A ∪ Prod.map id Height.down '' B) ∩
      {p | 0 < p.2} = Prod.map id Height.up '' A ∪ Prod.map id Height.down '' ∅ := by
    rw [image_empty, union_empty]
    ext q
    constructor
    · rintro ⟨hq | ⟨p, -, rfl⟩, hpos⟩
      · exact hq
      · exact absurd hpos (Height.down_neg p.2).not_gt
    · rintro ⟨p, hp, rfl⟩
      exact ⟨.inl ⟨p, hp, rfl⟩, Height.up_pos p.2⟩
  refine Subtype.ext (Prod.ext (h.trans (hup T.1.1 T'.1.1)) (funext fun l => ?_))
  refine (congrArg (fun A => (StatedTangle.stack T T').1.2 l ∩ A) h).trans
    (Eq.trans ?_ (hup (T.1.2 l)
    (T'.1.2 l)))
  ext q
  exact ⟨fun hq => ⟨hq.1, hq.2.2⟩, fun hq => ⟨hq.1,
    ((StatedTangle.stack T T').ends_subset_inter_boundary l hq.1).1, hq.2⟩⟩

end Published2.SubtangleSanity
