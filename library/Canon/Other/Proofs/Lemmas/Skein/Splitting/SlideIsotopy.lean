import Canon.Other.Proofs.Lemmas.Skein.Splitting.Slide
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Moving a configuration in a slot by an isotopy

A replacement of the configuration of a tangle that fills an outlet gives such a tangle, and if
the linear family between the two configurations consists of configurations, an isotopic one.
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace Canon.Skein.Splitting

open Bigon (StripCurve coordSet endSet IsStripTangle)
open Real (smoothTransition)

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {o : ManifoldOrientation (𝓡∂ 2) F} {n m : ℕ}
  {O : Outlet o} {loop loop' : Fin n → StripCurve} {arc arc' : Fin m → StripCurve}
  {ν μ : Fin m → ℤˣ} {T : StatedTangle F} [T2Space F]

namespace Outlet.IsFilled

variable (h : O.IsFilled loop arc ν μ T) (hm : IsMove loop arc loop' arc')
include h hm

omit [T2Space F] h in
/-- A moved point lies over the edge exactly if the point does. -/
lemma isBoundaryPoint_slide (p : FramedPoint F) :
    (𝓡∂ 2).IsBoundaryPoint (O.slide loop arc loop' arc' p).proj.1 ↔
      (𝓡∂ 2).IsBoundaryPoint p.proj.1 := by
  have hs := hm.source.isStripTangle
  have hs' := hm.target.isStripTangle
  by_cases hmem : p ∈ O.frame '' coordSet loop arc
  swap
  · rw [Slot.slide_of_notMem hs hmem]
  obtain ⟨q, hq, rfl⟩ := hmem
  obtain ⟨k, w, hw, rfl⟩ := (mem_coordSet_iff_curves hs).1 hq
  have hw' := curvePeriod_subset k hw
  rw [Slot.slide_frame hs hs' hw']
  have key : ∀ q : ℝ × ℝ × ℝ, 0 ≤ q.1 →
      ((𝓡∂ 2).IsBoundaryPoint (O.frame q).proj.1 ↔ q.1 = 0) := fun q hq => by
    rcases eq_or_lt_of_le hq with e | e
    · refine iff_of_true ?_ e.symm
      show (𝓡∂ 2).IsBoundaryPoint (O.surf q.1 q.2.1)
      rw [← e]
      exact O.isBoundaryPoint_surf_zero _
    · exact iff_of_false ((ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).1
        (O.isInteriorPoint_surf e _)) e.ne'
  rw [key _ (Configuration.x_mem hs' hw').1, key _ (Configuration.x_mem hs hw').1]
  constructor <;> intro h0
  · obtain ⟨i, b, rfl, rfl⟩ := Configuration.exists_end hs' hw' (.inl h0)
    exact (hm.ends i b).symm.trans h0
  · obtain ⟨i, b, rfl, rfl⟩ := Configuration.exists_end hs hw' (.inl h0)
    exact (hm.ends i b).trans h0

omit [T2Space F] in
/-- The moved points of the tangle lie over different points. -/
lemma slide_injOn : InjOn (fun p => (O.slide loop arc loop' arc' p).proj) T.support := by
  have hs := hm.source.isStripTangle
  have hs' := hm.target.isStripTangle
  have mixed : ∀ {p p'}, p ∈ T.support → p' ∈ T.support → p ∈ O.frame '' coordSet loop arc →
      p' ∉ O.frame '' coordSet loop arc →
      (O.slide loop arc loop' arc' p).proj = (O.slide loop arc loop' arc' p').proj → False := by
    intro p p' hp hp' hmem hmem' e
    obtain ⟨q, hq, rfl⟩ := hmem
    obtain ⟨k, w, hw, rfl⟩ := (mem_coordSet_iff_curves hs).1 hq
    have hw' := curvePeriod_subset k hw
    rw [Slot.slide_frame hs hs' hw', Slot.slide_of_notMem hs hmem', Slot.proj_frame] at e
    have hr : p' ∈ O.rest := (h.cases hp').resolve_right fun ⟨q', hq', e'⟩ => hmem'
        ⟨q', hq', e'.symm⟩
    rcases eq_or_lt_of_le (Configuration.x_mem hs' hw').2 with hx | hx
    · obtain ⟨i, b, rfl, rfl⟩ := Configuration.exists_end hs' hw' (.inr hx)
      have he : (arc' i).coord (endTime b) = (arc i).coord (endTime b) :=
        (hm.exit i b ((hm.ends i b).symm.trans hx)).self_of_nhdsWithin (endTime_mem b)
      refine hmem' ⟨_, hq, T.eq_of_mem_support hp hp' ?_⟩
      rw [Slot.proj_frame, ← e]
      exact congrArg O.point he.symm
    · exact O.avoids _ hr
        ⟨_, ⟨⟨(Configuration.x_mem hs' hw').1, hx⟩, Configuration.z_mem hs' hw'⟩, e⟩
  intro p hp p' hp' e
  by_cases hmem : p ∈ O.frame '' coordSet loop arc <;>
    by_cases hmem' : p' ∈ O.frame '' coordSet loop arc
  · obtain ⟨q, hq, rfl⟩ := hmem
    obtain ⟨q', hq', rfl⟩ := hmem'
    obtain ⟨k, w, hw, rfl⟩ := (mem_coordSet_iff_curves hs).1 hq
    obtain ⟨k', w', hw', rfl⟩ := (mem_coordSet_iff_curves hs).1 hq'
    simp only [Slot.slide_frame hs hs' (curvePeriod_subset _ hw),
      Slot.slide_frame hs hs' (curvePeriod_subset _ hw'), Slot.proj_frame] at e
    obtain ⟨rfl, hr⟩ := Configuration.eq_of_coord_eq hs' (curvePeriod_subset _ hw)
      (curvePeriod_subset _ hw') (O.point_injOn
        (Configuration.x_mem hs' (curvePeriod_subset _ hw)).1
        (Configuration.x_mem hs' (curvePeriod_subset _ hw')).1 e)
    rw [← Configuration.coord_reduceTime hs, hr, Configuration.coord_reduceTime hs]
  · exact (mixed hp hp' hmem hmem' e).elim
  · exact (mixed hp' hp hmem' hmem e.symm).elim
  · simp only [Slot.slide_of_notMem hs hmem, Slot.slide_of_notMem hs hmem'] at e
    exact T.eq_of_mem_support hp hp' e

omit [T2Space F] h in
/-- Moved points keep inside the unit interval of heights. -/
lemma height_slide {p : FramedPoint F} (hp : p.height ∈ Ioo (0 : ℝ) 1) :
    (O.slide loop arc loop' arc' p).height ∈ Ioo (0 : ℝ) 1 := by
  have hs := hm.source.isStripTangle
  by_cases hmem : p ∈ O.frame '' coordSet loop arc
  · obtain ⟨q, hq, rfl⟩ := hmem
    obtain ⟨k, w, hw, rfl⟩ := (mem_coordSet_iff_curves hs).1 hq
    rw [Slot.slide_frame hs hm.target.isStripTangle (curvePeriod_subset k hw)]
    exact O.height_mem (Configuration.z_mem hm.target.isStripTangle (curvePeriod_subset k hw))
  · rwa [Slot.slide_of_notMem hs hmem]

omit [T2Space F] h in
/-- A framed point of the configuration over the edge is an end of an arc of it. -/
lemma exists_end_of_boundary {q : ℝ × ℝ × ℝ} (hq : q ∈ coordSet loop arc)
    (hb : (𝓡∂ 2).IsBoundaryPoint (O.surf q.1 q.2.1)) :
    ∃ i b, q = (arc i).coord (endTime b) ∧ (arc i).x (endTime b) = 0 := by
  have hs := hm.source.isStripTangle
  obtain ⟨k, w, hw, rfl⟩ := (mem_coordSet_iff_curves hs).1 hq
  have hw' := curvePeriod_subset k hw
  rcases eq_or_lt_of_le (Configuration.x_mem hs hw').1 with e | e
  · obtain ⟨i, b, rfl, rfl⟩ := Configuration.exists_end hs hw' (.inl e.symm)
    exact ⟨i, b, rfl, e.symm⟩
  · exact absurd hb ((ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).1
      (O.isInteriorPoint_surf e _))

omit [T2Space F] in
/-- Over one edge two moved ends have different heights. -/
lemma heights_ne_slide (p p' : T.End) (hne : p ≠ p')
    (hedge : SameBoundaryEdge (O.slide loop arc loop' arc' (T.arc p.1 (endTime p.2))).proj.1
      (O.slide loop arc loop' arc' (T.arc p'.1 (endTime p'.2))).proj.1) :
    (O.slide loop arc loop' arc' (T.arc p.1 (endTime p.2))).height ≠
      (O.slide loop arc loop' arc' (T.arc p'.1 (endTime p'.2))).height := by
  obtain ⟨i, b⟩ := p
  obtain ⟨j, c⟩ := p'
  intro heq
  have hT := T.isTangleBand
  have ha : ∀ i, MapsTo (T.arc i) (Icc 0 1) T.support := fun i t ht =>
    .inr (mem_iUnion.2 ⟨i, mem_image_of_mem _ ht⟩)
  have hs := hm.source.isStripTangle
  have hs' := hm.target.isStripTangle
  have hold : ∀ (i : Fin T.numArcs) (b : Bool),
      T.arc i (endTime b) ∈ O.frame '' coordSet loop arc →
      ∃ k c, T.arc i (endTime b) = O.frame ((arc k).coord (endTime c)) ∧
        (arc k).x (endTime c) = 0 ∧ (arc' k).x (endTime c) = 0 ∧
        O.slide loop arc loop' arc' (T.arc i (endTime b)) =
          O.frame ((arc' k).coord (endTime c)) := fun i b ⟨q, hq, e⟩ => by
    have hb := hT.end_boundary i b
    rw [← e] at hb ⊢
    obtain ⟨k, d, rfl, h0⟩ := exists_end_of_boundary hm hq hb
    exact ⟨k, d, rfl, h0, (hm.ends k d).trans h0,
      Slot.slide_frame (k := .inr k) hs hs' (endTime_mem d)⟩
  have hsurf : ∀ y y', SameBoundaryEdge (O.surf 0 y) (O.surf 0 y') := fun y y' =>
    O.positive.sameBoundaryEdge (planeCoords_zero le_rfl) (planeCoords_zero le_rfl)
  have gap : ∀ (i : Fin T.numArcs) (b : Bool) (y y' z : ℝ), z ∈ Ioo (1 / 4 : ℝ) (3 / 4) →
      T.arc i (endTime b) ∉ O.frame '' coordSet loop arc →
      SameBoundaryEdge (O.surf 0 y) (T.arc i (endTime b)).proj.1 →
      (T.arc i (endTime b)).height ≠ O.height z := fun i b y _ z hz hout hE e => by
    have hr : T.arc i (endTime b) ∈ O.rest :=
      (h.cases (ha i (endTime_mem b))).resolve_right fun ⟨q, hq, e'⟩ => hout ⟨q, hq, e'.symm⟩
    refine O.gap _ hr ?_ ?_
    · show (T.arc i (endTime b)).proj.1 ∈ connectedComponentIn _ (O.surf 0 0)
      rw [connectedComponentIn_eq (hsurf 0 y)]
      exact hE
    rw [e, Slot.height, mem_Ioo]
    constructor <;> nlinarith [hz.1, hz.2, O.size_pos]
  have window : ∀ k c, (arc' k).x (endTime c) = 0 →
      (arc' k).z (endTime c) ∈ Ioo (1 / 4 : ℝ) (3 / 4) := fun k c hx =>
    hm.target.edge k c hx
  simp only at hedge heq
  by_cases hi : T.arc i (endTime b) ∈ O.frame '' coordSet loop arc <;>
    by_cases hj : T.arc j (endTime c) ∈ O.frame '' coordSet loop arc
  · obtain ⟨k, d, e, -, hx, e'⟩ := hold i b hi
    obtain ⟨k', d', e₁, -, hx', e₁'⟩ := hold j c hj
    rw [e', e₁'] at heq
    have hz : (arc' k).z (endTime d) = (arc' k').z (endTime d') := O.height_injective heq
    obtain ⟨rfl, rfl⟩ : k = k' ∧ d = d' := by
      by_cases hk : k = k'
      · subst hk
        refine ⟨rfl, ?_⟩
        cases d <;> cases d'
        · rfl
        · exact absurd hz ((hs'.arcs k).ends_ne (hx.trans hx'.symm))
        · exact absurd hz.symm ((hs'.arcs k).ends_ne (hx'.trans hx.symm))
        · rfl
      · exact absurd hz ((hs'.arcs_disjoint k k' hk).ends_ne d d' (hx.trans hx'.symm))
    have := hT.injective i j _ (endTime_mem b) _ (endTime_mem c)
      (congrArg (fun p : FramedPoint F => p.proj) (e.trans e₁.symm))
    refine hne (Prod.ext this.1 ?_)
    have e2 := this.2
    cases b <;> cases c <;> first | rfl | (norm_num [endTime] at e2)
  · obtain ⟨k, d, -, -, hx, e'⟩ := hold i b hi
    rw [e', Slot.slide_of_notMem hs hj] at hedge heq
    refine gap j c ((arc' k).y (endTime d)) 0 _ (window k d hx) hj ?_ heq.symm
    simpa [Slot.point, StripCurve.coord, hx] using hedge
  · obtain ⟨k, d, -, -, hx, e'⟩ := hold j c hj
    rw [Slot.slide_of_notMem hs hi, e'] at hedge heq
    refine gap i b ((arc' k).y (endTime d)) 0 _ (window k d hx) hi ?_ heq
    have : SameBoundaryEdge (T.arc i (endTime b)).proj.1 (O.surf 0 ((arc' k).y (endTime d))) := by
      simpa [Slot.point, StripCurve.coord, hx] using hedge
    show (T.arc i (endTime b)).proj.1 ∈ connectedComponentIn _ _
    rw [← connectedComponentIn_eq this]
    exact mem_connectedComponentIn (hT.end_boundary i b)
  · rw [Slot.slide_of_notMem hs hi, Slot.slide_of_notMem hs hj] at hedge heq
    exact hT.heights_ne (i, b) (j, c) hne hedge heq

/-- The moved loops and arcs form a tangle. -/
theorem isTangleBand_slide : IsTangleBand
    (fun i t => O.slide loop arc loop' arc' (T.loop i t))
    (fun i t => O.slide loop arc loop' arc' (T.arc i t)) := by
  have hT := T.isTangleBand
  have hl : ∀ i, MapsTo (T.loop i) univ T.support := fun i t _ =>
    .inl (mem_iUnion.2 ⟨i, mem_range_self t⟩)
  have ha : ∀ i, MapsTo (T.arc i) (Icc 0 1) T.support := fun i t ht =>
    .inr (mem_iUnion.2 ⟨i, mem_image_of_mem _ ht⟩)
  have hinj := h.slide_injOn hm
  have hloop := fun i t => h.isBand_slide hm (T.isBandWithinAt_loop i t) (hl i) (mem_univ t)
    uniqueDiffWithinAt_univ
  have harc := fun i t (ht : t ∈ Icc (0 : ℝ) 1) => h.isBand_slide hm (T.isBandWithinAt_arc i ht)
    (ha i) ht (uniqueDiffOn_Icc zero_lt_one t ht)
  refine
    { loops :=
        { smooth := fun i t => ?_
          periodic := fun i t => congrArg (O.slide loop arc loop' arc') (hT.loops.periodic i t)
          injective := fun i j s t e => hT.loops.injective i j s t
            (congrArg (fun p : FramedPoint F => p.proj) (hinj (hl i (mem_univ s))
              (hl j (mem_univ t)) e))
          independent := fun i t => ?_ }
      smooth := fun i t ht => ?_
      injective := fun i j s hs t ht e => hT.injective i j s hs t ht
        (congrArg (fun p : FramedPoint F => p.proj) (hinj (ha i hs) (ha j ht) e))
      disjoint := fun i j s t ht e => hT.disjoint i j s t ht
        (congrArg (fun p : FramedPoint F => p.proj) (hinj (hl i (mem_univ s)) (ha j ht) e))
      loop_height := fun i t => height_slide hm (hT.loop_height i t)
      arc_height := fun i t ht => height_slide hm (hT.arc_height i t ht)
      loop_interior := fun i t => ?_
      arc_interior := fun i t ht => ?_
      end_boundary := fun i b =>
        (isBoundaryPoint_slide hm _).2 (hT.end_boundary i b)
      transverse := fun i b => ?_
      independent := fun i t ht => ?_
      vertical := fun i b => ?_
      heights_ne := h.heights_ne_slide hm }
  · obtain ⟨-, hb, -⟩ := hloop i t
    exact contMDiffWithinAt_univ.1 hb.1
  · obtain ⟨-, ⟨-, v, hv, hi⟩, -⟩ := hloop i t
    rw [curveVelocity, (hasMFDerivWithinAt_univ.1 hv).mfderiv]
    exact hi
  · obtain ⟨-, hb, -⟩ := harc i t ht
    exact hb.1
  · rw [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint,
      isBoundaryPoint_slide hm,
      ← ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint]
    exact hT.loop_interior i t
  · rw [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint,
      isBoundaryPoint_slide hm,
      ← ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint]
    exact hT.arc_interior i t ht
  · obtain ⟨v, -, hv, htr⟩ := harc i _ (endTime_mem b)
    have hu := uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2
      (uniqueDiffOn_Icc zero_lt_one _ (endTime_mem b))
    rw [arcVelocity, hv.mfderivWithin hu]
    refine htr (hT.end_boundary i b) fun w hw => ?_
    have := hT.transverse i b
    rwa [arcVelocity, hw.mfderivWithin hu] at this
  · obtain ⟨-, ⟨-, v, hv, hi⟩, -⟩ := harc i t ht
    rw [arcVelocity, hv.mfderivWithin
      (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2 (uniqueDiffOn_Icc zero_lt_one t ht))]
    exact hi
  · by_cases hmem : T.arc i (endTime b) ∈ O.frame '' coordSet loop arc
    · obtain ⟨q, hq, e⟩ := hmem
      obtain ⟨k, w, hw, rfl⟩ := (mem_coordSet_iff_curves hm.source.isStripTangle).1 hq
      refine ⟨O.size / 4, div_pos O.size_pos four_pos, ?_⟩
      simp only [← e, Slot.slide_frame hm.source.isStripTangle hm.target.isStripTangle
        (curvePeriod_subset k hw)]
      rfl
    · simp only [Slot.slide_of_notMem hm.source.isStripTangle hmem]
      exact hT.vertical i b

/-- The moved tangle. -/
def slid : StatedTangle F :=
  ⟨⟨T.numLoops, T.numArcs, fun i t => O.slide loop arc loop' arc' (T.loop i t),
    fun i t => O.slide loop arc loop' arc' (T.arc i t), h.isTangleBand_slide hm⟩, T.state⟩

/-- The moved tangle fills the outlet with the new configuration. -/
theorem slid_isFilled : O.IsFilled loop' arc' ν μ (h.slid hm) := by
  have hs := hm.source.isStripTangle
  have hs' := hm.target.isStripTangle
  have himg : (h.slid hm).support = O.slide loop arc loop' arc' '' T.support := by
    simp only [Tangle.support, slid, image_union, image_iUnion, image_image, ← range_comp]
    rfl
  have hfr : O.slide loop arc loop' arc' '' (O.frame '' coordSet loop arc) =
      O.frame '' coordSet loop' arc' := by
    ext p
    constructor
    · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩
      obtain ⟨k, w, hw, rfl⟩ := (mem_coordSet_iff_curves hs).1 hq
      rw [Slot.slide_frame hs hs' (curvePeriod_subset k hw)]
      exact mem_image_of_mem _ (Configuration.coord_mem hs' (curvePeriod_subset k hw))
    · rintro ⟨q, hq, rfl⟩
      obtain ⟨k, w, hw, rfl⟩ := (mem_coordSet_iff_curves hs').1 hq
      exact ⟨_, mem_image_of_mem _ (Configuration.coord_mem hs (curvePeriod_subset k hw)),
        Slot.slide_frame hs hs' (curvePeriod_subset k hw)⟩
  have hrest : ∀ p ∈ O.rest, O.slide loop arc loop' arc' p = p := fun p hp => by
    by_cases hmem : p ∈ O.frame '' coordSet loop arc
    · obtain ⟨q, hq, rfl⟩ := hmem
      obtain ⟨k, w, hw, rfl⟩ := (mem_coordSet_iff_curves hs).1 hq
      have hw' := curvePeriod_subset k hw
      rw [Slot.slide_frame hs hs' hw']
      rcases eq_or_lt_of_le (Configuration.x_mem hs hw').2 with hx | hx
      · obtain ⟨i, b, rfl, rfl⟩ := Configuration.exists_end hs hw' (.inr hx)
        exact congrArg O.frame ((hm.exit i b hx).self_of_nhdsWithin (endTime_mem b))
      · exact absurd ⟨_, ⟨⟨(Configuration.x_mem hs hw').1, hx⟩, Configuration.z_mem hs hw'⟩, rfl⟩
          (O.avoids _ hp)
    · exact Slot.slide_of_notMem hs hmem
  constructor
  · rw [himg, h.support_eq, image_union, hfr]
    congr 1
    exact (image_congr hrest).trans (image_id _)
  · have hold : ∀ e : T.End, ((T.endPoint e).proj, T.state e) ∈
        O.restEnds ∪ Prod.map O.point id '' edgeEnds arc ν μ := fun e => h.statedEnds_eq ▸ ⟨e, rfl⟩
    have hnew : ∀ (i : Fin m) (b : Bool) (e : T.End), (arc i).x (endTime b) = 0 →
        (T.endPoint e).proj = O.point ((arc i).coord (endTime b)) →
        ((h.slid hm).endPoint e).proj = O.point ((arc' i).coord (endTime b)) := by
      intro i b e hx he
      show (O.slide loop arc loop' arc' (T.endPoint e)).proj = _
      have hmemT : T.endPoint e ∈ T.support := T.endPoint_mem_support e
      rw [T.eq_of_mem_support hmemT (h.frame_mem (Configuration.coord_mem hs
        (k := Sum.inr i) (endTime_mem b))) he]
      rw [Slot.slide_frame (k := .inr i) hs hs' (endTime_mem b)]
      rfl
    have houter : ∀ e : T.End, ((T.endPoint e).proj, T.state e) ∈ O.restEnds →
        ((h.slid hm).endPoint e).proj = (T.endPoint e).proj := fun e hr => by
      show (O.slide loop arc loop' arc' (T.endPoint e)).proj = _
      by_cases hmem : T.endPoint e ∈ O.frame '' coordSet loop arc
      · obtain ⟨q, hq, e'⟩ := hmem
        obtain ⟨i, b, rfl, hx⟩ := exists_end_of_boundary hm hq (by
          have := T.isTangleBand.end_boundary e.1 e.2
          rw [show T.arc e.1 (endTime e.2) = T.endPoint e from rfl, ← e'] at this
          exact this)
        refine absurd ?_ (O.avoids_ends _ hr)
        rw [← e']
        exact ⟨_, ⟨⟨hx.ge, show (arc i).x (endTime b) < 1 by rw [hx]; exact one_pos⟩,
          (hs.arcs i).height _ (endTime_mem b)⟩, rfl⟩
      · rw [Slot.slide_of_notMem hs hmem]
    ext z
    constructor
    · rintro ⟨e, rfl⟩
      rcases hold e with hr | ⟨q, hq, hqe⟩
      · refine .inl ?_
        simp only [houter e hr]
        exact hr
      · obtain ⟨i, b, rfl, hx⟩ := exists_of_mem_edgeEnds hq
        refine .inr ⟨_, mem_edgeEnds (ν := ν) (μ := μ) i b ((hm.ends i b).trans hx), ?_⟩
        obtain ⟨e1, e2⟩ := Prod.ext_iff.1 hqe
        exact Prod.ext (hnew i b e hx e1.symm).symm e2
    · rintro (hz | ⟨q, hq, rfl⟩)
      · obtain ⟨e, rfl⟩ : z ∈ T.statedEnds := h.statedEnds_eq ▸ .inl hz
        exact ⟨e, Prod.ext (houter e hz) rfl⟩
      · obtain ⟨i, b, rfl, hx'⟩ := exists_of_mem_edgeEnds hq
        have hx := (hm.ends i b).symm.trans hx'
        obtain ⟨e, he⟩ : Prod.map O.point id ((arc i).coord (endTime b), cond b (μ i) (ν i)) ∈
            T.statedEnds := h.statedEnds_eq ▸ .inr ⟨_, mem_edgeEnds i b hx, rfl⟩
        obtain ⟨e1, e2⟩ := Prod.ext_iff.1 he
        exact ⟨e, Prod.ext (hnew i b e hx e1) e2⟩

end Outlet.IsFilled

/-! ### The isotopy -/

/-- The curve between two curves at a stage of the smooth linear family. -/
def stage (s : ℝ) {l : ℕ} (c d : Fin l → StripCurve) (i : Fin l) : StripCurve :=
  StripCurve.mix (smoothTransition s) (c i) (d i)

omit [T2Space F] in
/-- The first stage is the first configuration. -/
lemma stage_zero {l : ℕ} (c d : Fin l → StripCurve) : stage 0 c d = c := by
  funext i; simp [stage, smoothTransition.zero]

omit [T2Space F] in
/-- The last stage is the second configuration. -/
lemma stage_one {l : ℕ} (c d : Fin l → StripCurve) : stage 1 c d = d := by
  funext i; simp [stage, smoothTransition.one]

omit [T2Space F] in
/-- The replacement of a configuration by itself moves nothing. -/
lemma Slot.slide_self {W : Slot o} (h : IsStripTangle loop arc) (p : FramedPoint F) :
    W.slide loop arc loop arc p = p := by
  by_cases hmem : p ∈ W.frame '' coordSet loop arc
  · obtain ⟨q, hq, rfl⟩ := hmem
    obtain ⟨k, w, hw, rfl⟩ := (mem_coordSet_iff_curves h).1 hq
    exact Slot.slide_frame h h (curvePeriod_subset k hw)
  · exact Slot.slide_of_notMem h hmem

omit [T2Space F] in
/-- A point that stays under a replacement stays at every stage. -/
lemma Slot.slide_stage (W : Slot o) (hm : IsMove loop arc loop' arc') (s : ℝ)
    (hst : IsStripTangle (stage s loop loop') (stage s arc arc')) {p : FramedPoint F}
    (hp : W.slide loop arc loop' arc' p = p) :
    W.slide loop arc (stage s loop loop') (stage s arc arc') p = p := by
  have hs := hm.source.isStripTangle
  have hs' := hm.target.isStripTangle
  by_cases hmem : p ∈ W.frame '' coordSet loop arc
  swap
  · exact Slot.slide_of_notMem hs hmem
  obtain ⟨q, hq, rfl⟩ := hmem
  obtain ⟨k, w, hw, rfl⟩ := (mem_coordSet_iff_curves hs).1 hq
  have hw' := curvePeriod_subset k hw
  rw [Slot.slide_frame hs hs' hw'] at hp
  rw [Slot.slide_frame hs hst hw']
  have e := W.frame_injOn (Configuration.x_mem hs' hw').1 (Configuration.x_mem hs hw').1 hp
  obtain ⟨e1, e2, e3⟩ : _ ∧ _ ∧ _ := ⟨congrArg Prod.fst e, congrArg (fun q => q.2.1) e,
    congrArg (fun q => q.2.2) e⟩
  refine congrArg W.frame ?_
  rcases k with i | i <;>
    (simp only [curves, Sum.elim_inl, Sum.elim_inr, stage, StripCurve.coord, StripCurve.mix]
      at e1 e2 e3 ⊢
     rw [e1, e2, e3]
     refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> ring)

variable (hm : IsMove loop arc loop' arc')
  (hmix : ∀ p ∈ Ioo (0 : ℝ) 1, IsSlotPart (fun i => StripCurve.mix p (loop i) (loop' i))
    fun i => StripCurve.mix p (arc i) (arc' i))
include hm hmix

omit [T2Space F] in
/-- Every stage of the linear family is a replacement. -/
lemma isMove_stage (s : ℝ) : IsMove loop arc (stage s loop loop') (stage s arc arc') := by
  refine ⟨hm.source, ?_, fun i b => ?_, fun i b hx => ?_⟩
  · rcases eq_or_lt_of_le (smoothTransition.nonneg s) with e | h0
    · unfold stage; simpa [← e] using hm.source
    rcases eq_or_lt_of_le (smoothTransition.le_one s) with e | h1
    · unfold stage; simpa [e] using hm.target
    exact hmix _ ⟨h0, h1⟩
  · simp only [stage, StripCurve.mix, hm.ends i b]; ring
  · filter_upwards [hm.exit i b hx] with u hu
    simp only [StripCurve.coord, Prod.mk.injEq] at hu
    simp only [stage, StripCurve.coord, StripCurve.mix, hu.1, hu.2.1, hu.2.2]
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> ring

/-- The moved strand depends smoothly on the stage. -/
lemma Outlet.IsFilled.contMDiffWithinAt_stage (h : O.IsFilled loop arc ν μ T)
    {γ : ℝ → FramedPoint F} {J : Set ℝ} {t s₀ : ℝ} (hband : IsBandWithinAt γ J t)
    (hγ : MapsTo γ J T.support) (ht : t ∈ J) :
    ContMDiffWithinAt 𝓘(ℝ, ℝ × ℝ) thickeningModel.tangent ∞
      (fun p : ℝ × ℝ => O.slide loop arc (stage p.1 loop loop') (stage p.1 arc arc') (γ p.2))
      (univ ×ˢ J) (s₀, t) := by
  have hst : ∀ s, IsStripTangle (stage s loop loop') (stage s arc arc') := fun s =>
    (isMove_stage hm hmix s).target.isStripTangle
  have hsnd : Tendsto Prod.snd (𝓝[univ ×ˢ J] (s₀, t)) (𝓝[J] t) :=
    continuous_snd.continuousWithinAt.tendsto_nhdsWithin fun p hp => hp.2
  by_cases hd : ∀ᶠ u in 𝓝[J] t, O.slide loop arc loop' arc' (γ u) = γ u
  · have he : ∀ᶠ p in 𝓝[univ ×ˢ J] (s₀, t),
        O.slide loop arc (stage p.1 loop loop') (stage p.1 arc arc') (γ p.2) = γ p.2 :=
      (hsnd.eventually hd).mono fun p hp => O.slide_stage hm p.1 (hst p.1) hp
    exact (hband.1.comp (s₀, t) ((contDiff_snd (𝕜 := ℝ)).contMDiff (s₀, t)).contMDiffWithinAt
      fun p hp => hp.2)
      |>.congr_of_eventuallyEq he (he.self_of_nhdsWithin ⟨trivial, ht⟩)
  obtain ⟨k, g, -, -, hg, hev⟩ := h.exists_param hm hband hγ ht hd
  obtain ⟨S, hS, hS'⟩ := hev.exists_mem
  have hs := hm.source.isStripTangle
  set C : ℝ × ℝ → ℝ × ℝ × ℝ := fun p =>
    (1 - smoothTransition p.1) • (curves loop arc k).coord (g p.2) +
      smoothTransition p.1 • (curves loop' arc' k).coord (g p.2)
  have hC : ∀ p : ℝ × ℝ,
      C p = (curves (stage p.1 loop loop') (stage p.1 arc arc') k).coord (g p.2) := fun p => by
    rcases k with i | i <;>
      simp [C, curves, stage, StripCurve.coord, StripCurve.mix, Prod.smul_mk]
  have hσ : ContDiffWithinAt ℝ ∞ (fun p : ℝ × ℝ => smoothTransition p.1)
      (univ ×ˢ (J ∩ S)) (s₀, t) :=
    (smoothTransition.contDiff.comp contDiff_fst).contDiffWithinAt
  have hg' : ContDiffWithinAt ℝ ∞ (fun p : ℝ × ℝ => g p.2) (univ ×ˢ (J ∩ S)) (s₀, t) :=
    (hg.mono inter_subset_left).comp (s₀, t) contDiffWithinAt_snd fun p hp => hp.2
  have hCs : ContDiffWithinAt ℝ ∞ C (univ ×ˢ (J ∩ S)) (s₀, t) :=
    ((contDiffWithinAt_const.sub hσ).smul
      ((Configuration.contDiff_coord hs k).comp_contDiffWithinAt hg')).add
      (hσ.smul ((Configuration.contDiff_coord hm.target.isStripTangle k).comp_contDiffWithinAt hg'))
  have hmem : univ ×ˢ (J ∩ S) ∈ 𝓝[univ ×ˢ J] (s₀, t) := by
    filter_upwards [self_mem_nhdsWithin, hsnd hS] with p hp hp'
    exact ⟨trivial, hp.2, hp'⟩
  have he : ∀ᶠ p in 𝓝[univ ×ˢ J] (s₀, t),
      O.slide loop arc (stage p.1 loop loop') (stage p.1 arc arc') (γ p.2) = O.frame (C p) :=
    (hsnd.eventually hev).mono fun p hp => by
      rw [hp.2, Slot.slide_frame hs (hst p.1) hp.1, hC]
  refine ((O.contMDiffWithinAt_frame (s := univ ×ˢ (J ∩ S))
    ⟨trivial, ht, mem_of_mem_nhdsWithin ht hS⟩ hCs fun p hp => ?_).mono_of_mem_nhdsWithin hmem)
      |>.congr_of_eventuallyEq he (he.self_of_nhdsWithin ⟨trivial, ht⟩)
  rw [hC]
  exact (Configuration.x_mem (hst p.1) (hS' p.2 hp.2.2).1).1

/-- A configuration may be moved by a linear family of configurations: this gives an isotopic
tangle that fills the outlet with the new one. -/
theorem Outlet.IsFilled.exists_isotopic (h : O.IsFilled loop arc ν μ T) :
    ∃ T', O.IsFilled loop' arc' ν μ T' ∧ T.IsIsotopic T' := by
  refine ⟨h.slid hm, h.slid_isFilled hm, .rel _ _ ⟨Equiv.refl _, fun _ => false,
    ⟨Equiv.refl _, fun _ => false,
      fun i p => O.slide loop arc (stage p.1 loop loop') (stage p.1 arc arc') (T.loop i p.2),
      fun i p => O.slide loop arc (stage p.1 loop loop') (stage p.1 arc arc') (T.arc i p.2),
      fun i => ?_, fun i p hp => ?_, fun s => h.isTangleBand_slide (isMove_stage hm hmix s),
      fun i t => ?_, fun i t ht => ?_, fun i t => ?_, fun i t ht => ?_⟩, fun i b => congrArg T.state
          (Prod.ext rfl (Bool.false_xor b))⟩⟩
  · refine contMDiffOn_univ.1 fun p _ => ?_
    have := h.contMDiffWithinAt_stage hm hmix (s₀ := p.1) (T.isBandWithinAt_loop i p.2)
      (fun t _ => .inl (mem_iUnion.2 ⟨i, mem_range_self t⟩)) (mem_univ _)
    rwa [univ_prod_univ] at this
  · exact h.contMDiffWithinAt_stage hm hmix (T.isBandWithinAt_arc i hp.2)
      (fun t ht => .inr (mem_iUnion.2 ⟨i, mem_image_of_mem _ ht⟩)) hp.2
  · simp only [stage_zero]
    exact Slot.slide_self hm.source.isStripTangle _
  · simp only [stage_zero]
    exact Slot.slide_self hm.source.isStripTangle _
  · simp only [stage_one]
    rfl
  · simp only [stage_one]
    rfl

end Canon.Skein.Splitting

end
