/-
Tests for covers of flow categories.
-/
import Canon.Lemmas.Links3.Khovanov.CollapsedSquare
import Canon.Lemmas.Links3.Khovanov.CubeCover
import Canon.Lemmas.Links3.Khovanov.CubedSquare
import Canon.Lemmas.Links3.Khovanov.FlowCover
import Canon.Lemmas.Links3.Khovanov.SegmentFlow
import Canon.Published3.Khovanov.FlowCover

/-!
# Tests for covers of flow categories

* The flow category of a diagram on the cube covers the cube flow category, and every flow category
  covers itself.
* The functor that sends all of the square to one path of edges is no cover, since it collapses a
  segment to a point.
* The functor that cubes the times of the square is a smooth homeomorphism on all spaces of
  morphisms, but no cover, since it is no local diffeomorphism.
* A neat immersion can be pulled back along a cover, with its coherent framings.  An embedding need
  not stay one: two copies of the segment cover the segment, and both edges get the same point.
-/

namespace Published3.FlowCoverSanity

open CategoryTheory Bicategory StatementNotions StatementNotions.FlowCategory

universe u v

variable {n : ℕ}
  (F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Burnside.Cube n)) Burnside.FiniteSet.{u})

/-- **The main example**: the flow category of a diagram on the cube over the cube flow category. -/
theorem isFlowCover_toCube : IsFlowCover (toCube F) :=
  Published3.isFlowCover_toCube F

/-- **Every flow category covers itself.** -/
theorem isFlowCover_id : IsFlowCover (𝟭 (FlowCategory F)) :=
  ⟨fun _ => rfl, fun x y => ⟨isCoveringMap_self (x ⟶ y),
    fun _ z k l h => ⟨z, k, l, rfl, h⟩, fun _ => ⟨Set.univ, id, isOpen_univ, contDiffOn_id,
      fun _ => ⟨trivial, rfl, by rw [fderiv_id]; exact Set.bijOn_id _⟩⟩⟩⟩

/-- **Collapsing the segment of the square** is a continuous functor that preserves the grading, but
no cover. -/
theorem not_isFlowCover_collapse : ¬ IsFlowCover CollapsedSquare.collapse := fun h => by
  obtain ⟨x, y, f, hx, hy, hf⟩ := SquareFlow.exists_time_eq (t := 0) (by norm_num)
  obtain ⟨z', g, g', hz', e⟩ := CollapsedSquare.exists_comp_eq f hx hy
  obtain ⟨z, k, l, hz, rfl⟩ := (h.2 x y).2.1 f g g' e
  obtain ⟨h1, h2⟩ := SquareFlow.time_comp k l hx (hz.trans hz') hy
  rw [← h1, hf, abs_zero] at h2
  exact zero_ne_one h2

/-- **Cubing the times of the square** is a smooth homeomorphism on all spaces of morphisms, but its
derivative vanishes in the middle of the segment: it is no cover. -/
theorem not_isFlowCover_cubed : ¬ IsFlowCover CubedSquare.cubed := fun h => by
  obtain ⟨x, y, f, hx, hy, hf⟩ := SquareFlow.exists_time_eq (t := 0) (by norm_num)
  rw [SquareFlow.time_eq f hx, sub_eq_zero] at hf
  obtain ⟨U, v, hU, hv, hp⟩ := (h.2 x y).2.2 f.1
  obtain ⟨h1, -, h2⟩ := hp f.2
  have h3 := fun {τ} => SquareFlow.mem_vectorSpan_iff f.1.1 hx hy (τ := τ)
  have h4 : (![1, -1] : Fin 2 → ℝ) = 0 := h2.injOn (h3.2 rfl) (zero_mem _) <| by
    rw [fderiv_eq_of_mem_vectorSpan (convex_permutohedron _) f.2.2
      ((hv.contDiffAt (hU.mem_nhds h1)).differentiableAt (by simp))
      (CubedSquare.contDiff_cubing.differentiable (by simp) _) (fun p hp' => (hp ⟨p, hp'⟩).2.1)
      (h3.2 rfl), CubedSquare.fderiv_cubing hf rfl, map_zero]
  exact one_ne_zero (congrFun h4 0)

/-- **Pulling back**: the composite of a cover and a neat immersion is a neat immersion, and a
coherent framing induces one for it. -/
theorem isNeatImmersion_pullback {m n N b : ℕ} {d : Fin N → ℕ}
    {F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Burnside.Cube m)) Burnside.FiniteSet.{u}}
    {G : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Burnside.Cube n)) Burnside.FiniteSet.{v}}
    {𝓕 : FlowCategory F ⥤ FlowCategory G} (h𝓕 : IsFlowCover 𝓕) {ι : PointMap G d}
    {φ : FrameMap G d} (hι : IsNeatImmersion b ι) (hφ : IsCoherentFraming b ι φ) :
    IsNeatImmersion b (fun _ _ f => ι (𝓕.map f)) ∧
      IsCoherentFraming b (fun _ _ f => ι (𝓕.map f)) fun _ _ f => φ (𝓕.map f) :=
  ⟨h𝓕.isNeatImmersion hι, h𝓕.isCoherentFraming hφ⟩

/-- The constant diagram of a set with two elements on the segment: its flow category consists of
two copies of the flow category of the segment. -/
def twoSegments : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Burnside.Cube 1))
    Burnside.FiniteSet.{0} :=
  let P : Burnside.FiniteSet.{0} := ⟨Bool, inferInstance⟩
  .mk' {
    obj := fun _ => P
    map := fun _ => 𝟙 P
    map₂ := fun _ => 𝟙 (𝟙 P)
    mapComp := fun _ _ => (λ_ (𝟙 P)).hom
    map₂_leftUnitor := by simp
    map₂_rightUnitor := by simp [unitors_equal]
    map₂_associator := by simp [unitors_equal] }

/-- The edge of one of the two copies. -/
def segmentEdge (a : Bool) : (mk ⟨fun _ => true⟩ a : FlowCategory twoSegments) ⟶
    (mk ⟨fun _ => false⟩ a : FlowCategory twoSegments) :=
  (⟨⟨⟨fun _ => Bool.false_le _⟩⟩, a, rfl, rfl⟩, ⟨fun _ => 1, by
    have h : dropped (⟨fun _ => true⟩ : Burnside.Cube 1) ⟨fun _ => false⟩ = Finset.univ := by
      simp [dropped]
    refine ⟨fun i hi => ?_, ?_, fun T _ => ?_⟩
    · exact (hi (h ▸ Finset.mem_univ i)).elim
    · rw [h]
      norm_num
    · have hT : T.card ≤ 1 := T.card_le_univ
      rw [Finset.sum_const, nsmul_one]
      interval_cases T.card <;> norm_num⟩)

/-- **Two copies of the segment** cover the segment.  The edge of the segment goes to the point `1`
of the line; pulled back to the two copies this is an immersion, but no embedding. -/
theorem not_isEmbedding_twoSegments :
    IsNeatImmersion 0 (fun _ _ f => OppositeFrames.points SegmentFlow.number
        ((toCube twoSegments).map f)) ∧
      ¬ IsEmbedding 0 (fun _ _ (f : _ ⟶ _) => OppositeFrames.points SegmentFlow.number
        ((toCube twoSegments).map f)) := by
  refine ⟨(isFlowCover_toCube twoSegments).isNeatImmersion SegmentFlow.isNeatImmersion, fun h => ?_⟩
  have h3 := h (segmentEdge true) (segmentEdge false) rfl rfl (by
    simp [level, Burnside.Cube.weight]) rfl
  exact Bool.noConfusion (congrArg (fun q => q.1.element) h3 : true = false)

end Published3.FlowCoverSanity
