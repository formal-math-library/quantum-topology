import Canon.Other.Proofs.Lemmas.Skein.MarkedCapping.Support
import Canon.Other.Proofs.Lemmas.Skein.TangleResolution.Regular
import Canon.Other.Proofs.Skein.MarkedSkeinAlgebra.Reduced

/-!
# An arc parallel to the boundary and its half disc

An arc runs parallel to the boundary along a half disc that holds no other point of the tangle. A
tangle with the same points over the half disc again has an arc there, so changes of a tangle away
from the half disc keep such an arc.

## Main results

* `Canon.Skein.Tangle.exists_arc_of_image_over_eq`
* `Canon.Skein.Tangle.IsParallelArc.exists_of_image_over_eq`
* `Canon.Skein.Tangle.IsParallelArc.exists_of_support_over_eq`
* `Canon.Skein.Tangle.IsParallelArc.heights`
* `Canon.MarkedSurface.HasBoundaryParallelArc.exists_isParallelArc`
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Canon.Skein.Tangle

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F]

/-- The points over a set that are one arc of a tangle are one arc of every tangle with the same
points over the set. -/
theorem exists_arc_of_image_over_eq [T2Space F] {T T' : Tangle F} {D : Set F} (i : Fin T.numArcs)
    (h : ∀ y : F × ℝ, y.1 ∈ D → (y ∈ T'.image ↔ y ∈ T.image))
    (hi : ∀ t ∈ Icc (0 : ℝ) 1, (T.arc i t).proj.1 ∈ D) :
    ∃ j : Fin T'.numArcs, T'.arcCurve j '' Icc 0 1 = T.arcCurve i '' Icc 0 1 := by
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, T.arcCurve i t ∈ T'.image := fun t ht =>
    (h (T.arcCurve i t) (hi t ht)).2
      (mem_image_iff_componentImage.2 ⟨.inr i, mem_image_of_mem _ ht⟩)
  obtain ⟨x, hx, he⟩ := hmem _ (endTime_mem false)
  obtain ⟨⟨j, c⟩, rfl⟩ := T'.exists_endPoint_of_mem_support hx
    (he.symm ▸ T.isTangleBand.end_boundary i false)
  have hcomp : ∀ t ∈ Icc (0 : ℝ) 1, T.arcCurve i t ∈ T'.componentImage (.inr j) :=
    T'.exists_componentImage_of_preconnected isPreconnected_Icc
      (T.contMDiffOn_arcCurve i).continuousOn
      (fun t ht => mem_image_iff_componentImage.1 (hmem t ht)) (endTime_mem false)
      ⟨endTime c, endTime_mem c, he⟩
  obtain ⟨g, hgc, hg⟩ := exists_continuous_parameter (T' := T') j
    (X := Icc (0 : ℝ) 1) (γ := fun t => T.arcCurve i t)
    (T.contMDiffOn_arcCurve i).continuousOn.domRestrict fun t => hcomp t t.2
  refine ⟨j, Subset.antisymm ?_ (image_subset_iff.2 fun t ht => hcomp t ht)⟩
  have hconn : IsPreconnected (range g) := isPreconnected_range hgc
  have hend : ∀ b, ∃ b', g ⟨endTime b, endTime_mem b⟩ = endTime b' := fun b => by
    obtain ⟨b', hb'⟩ := T'.mem_endTimes_of_boundary j (hg _).1
      (by
        rw [(hg ⟨endTime b, endTime_mem b⟩).2]
        exact T.isTangleBand.end_boundary i b)
    exact ⟨b', hb'.symm⟩
  obtain ⟨b₀, hb₀⟩ := hend false
  obtain ⟨b₁, hb₁⟩ := hend true
  have hne : b₀ ≠ b₁ := fun e => by
    have h01 : T.arcCurve i (endTime false) = T.arcCurve i (endTime true) := by
      rw [← (hg ⟨endTime false, endTime_mem false⟩).2, ← (hg ⟨endTime true, endTime_mem true⟩).2,
        hb₀, hb₁, e]
    simpa [endTime] using T.injOn_arcCurve i (endTime_mem false) (endTime_mem true) h01
  have h01 : ∀ b, endTime b ∈ range g := fun b => by
    rcases Bool.eq_or_eq_not b b₀ with rfl | rfl
    · exact ⟨_, hb₀⟩
    · exact ⟨_, hb₁.trans (congrArg endTime (by revert hne; cases b₀ <;> cases b₁ <;> simp))⟩
  rintro _ ⟨u, hu, rfl⟩
  obtain ⟨t, ht⟩ := hconn.Icc_subset (h01 false) (h01 true)
      (show u ∈ Icc (endTime false) (endTime true) by
    simpa [endTime] using hu)
  exact ⟨t, t.2, (hg t).2.symm.trans (congrArg _ ht)⟩

variable {S : MarkedSurface}

/-- An arc of a tangle is parallel to the boundary along a half disc: it is vertically framed, its
shadow is the upper side of the half disc, the lower side lies in the boundary, and no other point
of the tangle lies over the half disc. -/
structure IsParallelArc (T : Tangle S.punctured) (i : Fin T.numArcs)
    (f : Metric.closedBall (0 : ℂ) 1 → S.carrier) : Prop where
  isEmbedding : Topology.IsEmbedding f
  upper : (fun t => ((T.arc i t).proj.1 : S.carrier)) '' Icc 0 1 =
    f '' {z | ‖(z : ℂ)‖ = 1 ∧ 0 ≤ (z : ℂ).im}
  lower : f '' {z | ‖(z : ℂ)‖ = 1 ∧ (z : ℂ).im ≤ 0} ⊆ S.boundary
  marked : ∀ x ∈ S.marked, x ∈ range f → x ∈ S.boundary
  injOn : InjOn (fun t => ((T.arc i t).proj.1 : S.carrier)) (Icc 0 1)
  vertical : ∀ t ∈ Icc (0 : ℝ) 1, ∃ c > (0 : ℝ), (T.arc i t).vector = (0, c)
  only : ∀ k ∈ T.image, (k.1 : S.carrier) ∈ range f →
    k ∈ (fun t => (T.arc i t).proj) '' Icc 0 1

/-- The points of the surface in the half disc. -/
abbrev overDisc (f : Metric.closedBall (0 : ℂ) 1 → S.carrier) : Set S.punctured :=
  Subtype.val ⁻¹' range f

lemma isClosed_overDisc {f : Metric.closedBall (0 : ℂ) 1 → S.carrier}
    (hf : Topology.IsEmbedding f) : IsClosed (overDisc f) :=
  (isCompact_range hf.continuous).isClosed.preimage continuous_subtype_val

/-- The shadow of a parallel arc lies in its half disc. -/
lemma IsParallelArc.mem_overDisc {T : Tangle S.punctured} {i : Fin T.numArcs}
    {f : Metric.closedBall (0 : ℂ) 1 → S.carrier} (h : T.IsParallelArc i f) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : (T.arc i t).proj.1 ∈ overDisc f :=
  image_subset_range f _ (h.upper.subset (mem_image_of_mem _ ht))

/-- A vertically framed tangle with the same points over the half disc again has a parallel arc
there. -/
theorem IsParallelArc.exists_of_image_over_eq {T T' : Tangle S.punctured} {i : Fin T.numArcs}
    {f : Metric.closedBall (0 : ℂ) 1 → S.carrier} (h : T.IsParallelArc i f)
    (hv : T'.IsVertical)
    (he : ∀ y : S.punctured × ℝ, y.1 ∈ overDisc f → (y ∈ T'.image ↔ y ∈ T.image)) :
    ∃ j, T'.IsParallelArc j f := by
  obtain ⟨j, hj⟩ := exists_arc_of_image_over_eq i he fun t ht => h.mem_overDisc ht
  have hfst : InjOn (fun y : S.punctured × ℝ => (y.1 : S.carrier)) (T.arcCurve i '' Icc 0 1) := by
    rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩ e
    rw [h.injOn hs ht e]
  refine ⟨j, ⟨h.isEmbedding, ?_, h.lower, h.marked, ?_, hv.arc j, fun k hk hkD => ?_⟩⟩
  · rw [← h.upper]
    have := congrArg (fun A => (fun y : S.punctured × ℝ => (y.1 : S.carrier)) '' A) hj
    simpa only [image_image, arcCurve] using this
  · intro s hs t ht e
    exact T'.injOn_arcCurve j hs ht (hfst (hj.subset (mem_image_of_mem _ hs))
      (hj.subset (mem_image_of_mem _ ht)) e)
  · exact hj.symm.subset (h.only k ((he k hkD).1 hk) hkD)

/-- A tangle with the same framed points over the half disc again has a parallel arc there. -/
theorem IsParallelArc.exists_of_support_over_eq {T T' : Tangle S.punctured} {i : Fin T.numArcs}
    {f : Metric.closedBall (0 : ℂ) 1 → S.carrier} (h : T.IsParallelArc i f)
    (he : ∀ z : FramedPoint S.punctured, z.proj.1 ∈ overDisc f →
      (z ∈ T'.support ↔ z ∈ T.support)) :
    ∃ j, T'.IsParallelArc j f := by
  have hi : ∀ y : S.punctured × ℝ, y.1 ∈ overDisc f → (y ∈ T'.image ↔ y ∈ T.image) := by
    intro y hy
    constructor <;> rintro ⟨z, hz, rfl⟩
    exacts [⟨z, (he z hy).1 hz, rfl⟩, ⟨z, (he z hy).2 hz, rfl⟩]
  obtain ⟨j, hj⟩ := exists_arc_of_image_over_eq i hi fun t ht => h.mem_overDisc ht
  have hfst : InjOn (fun y : S.punctured × ℝ => (y.1 : S.carrier)) (T.arcCurve i '' Icc 0 1) := by
    rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩ e
    rw [h.injOn hs ht e]
  refine ⟨j, ⟨h.isEmbedding, ?_, h.lower, h.marked, ?_, fun t ht => ?_, fun k hk hkD => ?_⟩⟩
  · rw [← h.upper]
    have := congrArg (fun A => (fun y : S.punctured × ℝ => (y.1 : S.carrier)) '' A) hj
    simpa only [image_image, arcCurve] using this
  · intro s hs t ht e
    exact T'.injOn_arcCurve j hs ht (hfst (hj.subset (mem_image_of_mem _ hs))
      (hj.subset (mem_image_of_mem _ ht)) e)
  · obtain ⟨u, hu, eu⟩ := hj.subset (mem_image_of_mem _ ht)
    have eu' : (T.arc i u).proj = (T'.arc j t).proj := eu
    have hz : T'.arc j t ∈ T.support := (he _ (eu' ▸ h.mem_overDisc hu)).1
      (.inr (mem_iUnion.2 ⟨j, mem_image_of_mem _ ht⟩))
    rw [← range_pointAt] at hz
    obtain ⟨(p : T.Param), hp⟩ := hz
    rcases p with ⟨l, w⟩ | ⟨l, w, hw⟩
    · exact absurd (eu'.trans (congrArg Bundle.TotalSpace.proj hp).symm).symm
        (T.isTangleBand.disjoint l i w u hu)
    · obtain ⟨rfl, rfl⟩ := T.isTangleBand.injective i l u hu w hw
        (eu'.trans (congrArg Bundle.TotalSpace.proj hp).symm)
      exact hp ▸ h.vertical u hu
  · exact hj.symm.subset (h.only k ((hi k hkD).1 hk) hkD)

/-- New heights and lengths over the same shadow keep a parallel arc. -/
theorem IsParallelArc.heights {T : Tangle S.punctured} {i : Fin T.numArcs}
    {f : Metric.closedBall (0 : ℂ) 1 → S.carrier} (h : T.IsParallelArc i f) (hT : T.IsVertical)
    (H : T.Heights) : (H.tangle hT).IsParallelArc i f := by
  have hfst : ∀ p : T.Param, ((H.tangle hT).pointAt p).proj.1 = (T.pointAt p).proj.1 := fun p => by
    rw [H.pointAt_tangle hT p]
    rfl
  refine ⟨h.isEmbedding, ?_, h.lower, h.marked, ?_, (H.isVertical_tangle hT).arc i,
    fun k hk hkD => ?_⟩
  · rw [← h.upper]
    exact image_congr fun t ht => congrArg Subtype.val (hfst (.inr (i, ⟨t, ht⟩)))
  · intro s hs t ht e
    refine h.injOn hs ht ?_
    exact (congrArg Subtype.val (hfst (.inr (i, ⟨s, hs⟩)))).symm.trans
      (e.trans (congrArg Subtype.val (hfst (.inr (i, ⟨t, ht⟩)))))
  · obtain ⟨z, hz, rfl⟩ := hk
    rw [← range_pointAt] at hz
    obtain ⟨(p : T.Param), rfl⟩ := hz
    rw [hfst] at hkD
    obtain ⟨t, ht, e⟩ := h.only _ ⟨_, T.range_pointAt ▸ mem_range_self p, rfl⟩ hkD
    refine ⟨t, ht, ?_⟩
    rcases p with ⟨l, u⟩ | ⟨l, u, hu⟩
    · exact absurd e.symm (T.isTangleBand.disjoint l i u t ht)
    · obtain ⟨rfl, rfl⟩ := T.isTangleBand.injective i l t ht u hu e
      rfl

end Canon.Skein.Tangle

namespace Canon.MarkedSurface

open Canon.Skein

/-- A link with an arc parallel to the boundary is isotopic to a positively ordered plus tangle
with a parallel arc along a half disc. -/
theorem HasBoundaryParallelArc.exists_isParallelArc {S : MarkedSurface}
    {α : StatedTangle S.punctured} (h : S.HasBoundaryParallelArc α) (hα : S.IsLink α) :
    ∃ (β : StatedTangle S.punctured) (i : Fin β.numArcs)
      (f : Metric.closedBall (0 : ℂ) 1 → S.carrier), α.IsIsotopic β ∧ S.IsLink β ∧
      β.toTangle.IsPositivelyOrdered ∧ β.toTangle.IsParallelArc i f := by
  obtain ⟨T, i, f, hiso, hpos, hf, hup, hlow, hm, hinj, hv, honly⟩ := h
  have hplus : α = ⟨α.toTangle, fun _ => 1⟩ := by
    obtain ⟨U, σ⟩ := α
    obtain rfl : σ = fun _ => 1 := funext hα.1
    rfl
  have hαβ : α.IsIsotopic ⟨T, fun _ => 1⟩ := hplus ▸ isIsotopic_plus hiso
  exact ⟨⟨T, fun _ => 1⟩, i, f, hαβ, hα.of_isIsotopic hαβ, hpos,
    ⟨hf, hup, hlow, hm, hinj, hv, honly⟩⟩

end Canon.MarkedSurface

end
