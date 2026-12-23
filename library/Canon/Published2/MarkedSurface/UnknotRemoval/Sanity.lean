import Canon.Lemmas.Links2.MarkedSurface.RoundLinks
import Canon.Published2.MarkedSurface.LoopRemoval.Sanity
import Canon.Published2.MarkedSurface.UnknotRemoval
import Canon.Skein.MulticurveLinkRelations.Sanity

/-!
# Tests for `Published2.MarkedSurface.IsUnknotRemoval`

* The notion in one formula, and the relation that it gives in Muller's skein algebra.
* A circle beside an arc, a circle inside another one, and a circle alone are removed.
* Not removed: a circle with another one inside it, a circle around a marked point, and a circle
  whose removal is combined with a change of the order of the ends at a marked point.
-/

namespace Published2.MarkedSurface.UnknotRemovalSanity

open Set Skein Skein.HomotopicMulticurves RoundLinks
open scoped Manifold ContDiff

section General

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fact (Module.finrank ℝ E = 2)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S]
  [ChartedSpace H S] [IsManifold I ∞ S] {M : Set S}

/-- **In one formula.** An unknot is removed when some loop of the link, which meets neither itself
nor another curve, is the boundary of a disc without marked points and without points of the rest
of the link, and this rest has the same strands in the same order. -/
theorem isUnknotRemoval_iff {L L' : MulticurveLink I M} :
    IsUnknotRemoval L L' ↔ ∃ c ∈ L.curves, c.loop = true ∧ InjOn c.toFun (Ico 0 1) ∧
      (∀ d ∈ L.curves, d ≠ c → Disjoint (range d.toFun) (range c.toFun)) ∧
      (∃ B, _root_.MarkedSurface.IsDisk B (range c.toFun) ∧ B ∩ M = ∅ ∧ B ∩ L'.carrier = ∅) ∧
      L.carrier = L'.carrier ∪ range c.toFun ∧ L.AgreeOff L' (range c.toFun) := by
  constructor
  · rintro ⟨⟨c, hc, hu, hd, hL', ha⟩, h0⟩
    obtain ⟨B, C, hB, hK, hBL, hBM, -⟩ := LoopRemovalSanity.isLoopRemoval_zero_iff.1 h0
    have hcL : range c.toFun ⊆ L.carrier := fun x hx => mem_iUnion₂.2 ⟨c, hc, hx⟩
    have hCB : C ⊆ B := by
      obtain ⟨e, -, rfl, rfl⟩ := hB
      exact image_subset_range _ _
    have hC : C = range c.toFun := by
      ext x
      constructor
      · intro hx
        by_contra hxc
        have h1 : x ∈ L'.carrier := hL' ▸ ⟨hK ▸ Or.inr hx, hxc⟩
        exact notMem_empty x (hBL ▸ ⟨hCB hx, h1⟩)
      · intro hx
        refine (hK ▸ hcL hx : x ∈ L'.carrier ∪ C).resolve_left fun h => ?_
        exact (hL' ▸ h : x ∈ L.carrier \ range c.toFun).2 hx
    exact ⟨c, hc, hu.1, hu.2.1, hd, ⟨B, hC ▸ hB, hBM, hBL⟩, hC ▸ hK, ha⟩
  · rintro ⟨c, hc, hl, hi, hd, ⟨B, hB, hBM, hBL⟩, hK, ha⟩
    have hcB : range c.toFun ⊆ B := by
      obtain ⟨e, -, rfl, h⟩ := hB
      exact h ▸ image_subset_range _ _
    refine ⟨⟨c, hc, ?_, hd, ?_, ha⟩, LoopRemovalSanity.isLoopRemoval_zero_iff.2
      ⟨B, range c.toFun, hB, hK, hBL, hBM, empty_inter _⟩⟩
    · obtain ⟨e, he, rfl, h⟩ := hB
      exact ⟨hl, hi, e, he, h, fun z hz => notMem_empty (e z) (hBM ▸ ⟨mem_range_self z, hz⟩)⟩
    · rw [hK, union_sdiff_right, sdiff_eq_left.2]
      exact Set.disjoint_left.2 fun x hx hxc => notMem_empty x (hBL ▸ ⟨hcB hxc, hx⟩)

/-- **The value of the unknot.** In Muller's skein algebra the link with the unknot is
`-(q ^ 2 + q ^ (-2))` times the link without it, where `v = q ^ (1 / 2)`. -/
theorem mem_skeinRelations {L L' : MulticurveLink I M} (h : IsUnknotRemoval L L')
    (o : Manifold.Orientation I S) (R : Type*) [CommRing R] (v : Rˣ) :
    (Finsupp.single (MulticurveLinkClass.mk L) (1 : R) +
      .single (.mk L') (↑(v ^ 4) + ↑(v⁻¹ ^ 4))) ∈ MulticurveLink.skeinRelations I M o R v :=
  Or.inl (Or.inr ⟨L, L', h.1, rfl⟩)

end General

section Plane

attribute [local instance] Complex.finrank_real_complex_fact

/-- **A circle inside or beside other curves.** The inner one of two concentric circles is removed
from any link of the round arc and the two circles. -/
theorem isUnknotRemoval_inner {Y : Finset (Option Bool)} (hY : some true ∉ Y) (h : ℝ → ℝ) :
    IsUnknotRemoval (link (insert (some true) Y) h) (link Y h) :=
  ⟨isUnknotRemoval_insert hY h, LoopRemovalSanity.isLoopRemoval_zero_iff.2
    (isLoopRemoval_inner hY h h)⟩

/-- **A circle around another one** is not removed. -/
theorem not_isUnknotRemoval_outer :
    ¬IsUnknotRemoval (link {some false, some true} 0) (link {some true} 0) := by
  rw [isUnknotRemoval_iff]
  rintro ⟨c, -, -, -, -, ⟨_, ⟨e, he, rfl, hc⟩, -, hL⟩, hK, -⟩
  rw [carrier_link] at hL
  rw [carrier_link, carrier_link] at hK
  simp only [Finset.mem_insert, Finset.mem_singleton, iUnion_iUnion_eq_or_left,
    iUnion_iUnion_eq_left, range_curve, Option.elim] at hK hL
  have hsub : range c.toFun ⊆ range e := hc ▸ image_subset_range _ _
  have hcs : range c.toFun = Metric.sphere 5 (radius false) := by
    ext z
    constructor
    · intro hz
      refine (hK.ge (Or.inr hz)).resolve_right fun h => ?_
      exact notMem_empty z (hL ▸ ⟨hsub hz, h⟩)
    · intro hz
      refine (hK.le (Or.inl hz)).resolve_left fun h => ?_
      have : radius false = radius true :=
        (mem_sphere_iff_norm.1 hz).symm.trans (mem_sphere_iff_norm.1 h)
      norm_num [radius] at this
  have hball := Surface.Disc.range_eq_closedBall (f := fun z => e z - 5)
    (he.continuous.sub continuous_const) (fun z w h => he.injective (sub_left_injective h))
    (r := radius false) (radius_mem false).1 (by
      ext z
      rw [mem_sphere_zero_iff_norm]
      constructor
      · rintro ⟨w, hw, rfl⟩
        exact mem_sphere_iff_norm.1 (hcs ▸ hc ▸ mem_image_of_mem e hw)
      · intro hz
        obtain ⟨w, hw, h⟩ : z + 5 ∈ e '' {z | ‖(z : ℂ)‖ = 1} := by
          rw [hc, hcs, mem_sphere_iff_norm, add_sub_cancel_right, hz]
        exact ⟨w, hw, by simp [h]⟩)
  obtain ⟨w, hw⟩ : (1 : ℂ) ∈ range fun z => e z - 5 := by
    rw [hball]
    norm_num [radius]
  refine notMem_empty (e w) (hL ▸ ⟨mem_range_self w, ?_⟩)
  rw [mem_sphere_iff_norm, show e w - 5 = 1 from hw]
  norm_num [radius]

/-- **A circle around a marked point** is not removed. -/
theorem not_isUnknotRemoval_marked :
    ¬IsUnknotRemoval (MulticurveLinkRelationsSanity.circleLink {0} subset_rfl)
      (MulticurveLinkRelationsSanity.emptyLink {0}) :=
  fun h => MulticurveLinkRelationsSanity.not_isUnknotRemoval_circle h.1

/-- **The order of the ends is kept.** If one end of the round arc at its marked point is above the
other one in the first link and not in the second, the second is not obtained by removing a
circle. -/
theorem not_isUnknotRemoval_reorder :
    ¬IsUnknotRemoval (link {some true, none} id) (link {none} 0) := by
  rintro ⟨⟨c, hc, hu, -, -, -, ha⟩, -⟩
  obtain ⟨i, hi, rfl⟩ := Multiset.mem_map.1
    (show c ∈ Multiset.map curve ({some true, none} : Finset (Option Bool)).val from hc)
  have hi' : i = some true := by
    rcases Finset.mem_insert.1 (Finset.mem_def.2 hi) with h | h
    · exact h
    · rw [Finset.mem_singleton.1 h] at hu
      exact Bool.noConfusion hu.1
  subst hi'
  have hp : ∀ t ∈ ({0, 1} : Set ℝ), t ∈ MarkedCurve.params (curve none).loop ∧
      (curve none).toFun t = 1 := by
    rintro t (rfl | rfl)
    · have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
      exact ⟨h0, (CrossedRoundArc.round_apply h0).trans (by simp [PlaneMarkedCurve.circlePath_zero])⟩
    · have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
      exact ⟨h1, (CrossedRoundArc.round_apply h1).trans (by simp [PlaneMarkedCurve.circlePath_one])⟩
  have hm : (1 : ℂ) ∈ CrossedRoundArc.marked := Or.inl rfl
  have hne : ∀ t ∈ ({0, 1} : Set ℝ), (curve none).outward t ≠ 0 := fun t ht h => by
    have h2 := (meet (i := none) (j := none) (t := 1 - t) (u := t) (hp _ ?_).1 (hp _ ht).1
      ((hp _ ?_).2.trans (hp _ ht).2.symm) (Or.inr ?_)).2
    · exact h2 (h ▸ SameRay.zero_right _)
    · rcases ht with rfl | rfl <;> simp
    · rcases ht with rfl | rfl <;> simp
    · rcases ht with rfl | rfl <;> norm_num
  have hdir : ∀ t ∈ ({0, 1} : Set ℝ), IsDirection 1 none t ((curve none).outward t) := fun t ht =>
    ⟨(hp t ht).1, (hp t ht).2, hne t ht, Or.inl SameRay.rfl⟩
  have huniq : ∀ t ∈ ({0, 1} : Set ℝ), ∀ i u, IsDirection 1 i u ((curve none).outward t) →
      i ∈ ({some true, none} : Finset (Option Bool)) → u = t := by
    intro t ht i u hu _
    by_contra h
    exact (meet hu.1 (hp t ht).1 (hu.2.1.trans (hp t ht).2.symm) (Or.inr h)).2
      (hu.2.2.2.resolve_right fun h => h.1 hm).symm
  have h1 : (1 : ℂ) ∉ range (curve (some true)).toFun := by
    rw [range_curve, Option.elim, mem_sphere_iff_norm]
    norm_num [radius]
  obtain ⟨i, hi, j, hj, t, u, ht, hu, h⟩ := above_iff.1 ((ha 1 h1 ((curve none).outward 0)
    ((curve none).outward 1)).2 (above_iff.2 ⟨none, by simp, none, by simp, 0, 1,
      hdir 0 (by simp), hdir 1 (by simp), le_rfl⟩))
  rw [huniq 0 (by simp) i t ht hi, huniq 1 (by simp) j u hu hj] at h
  norm_num at h

end Plane

end Published2.MarkedSurface.UnknotRemovalSanity
