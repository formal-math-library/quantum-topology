import Canon.Other.Proofs.Lemmas.Manifold.DiscModel.Parametrisation
import Canon.Other.Proofs.Lemmas.Skein.PlaneLoops
import Canon.Other.Proofs.Lemmas.Topology.Plane.InnermostChord
import Canon.Other.Proofs.Skein.Stated.Simple
import Mathlib.Analysis.Convex.StrictConvexSpace
import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph

/-!
# Simple diagrams on a disc with marked points on its boundary

In coordinates of the closed disc the arcs of an embedded diagram can be made straight. An arc of
a simple diagram separates two marked points: otherwise an innermost chord without marked points
beside it is pushed into the boundary. Such a diagram has no loops.

## Main results

* `Canon.Skein.Tangle.IsEmbeddedDiagram.exists_straightening`
* `Canon.Skein.Tangle.IsSimple.exists_marked_lineHeight_nonpos`
* `Canon.Skein.Tangle.IsSimple.numLoops_eq_zero_of_disc`
-/

noncomputable section

open Set Metric Function
open scoped Manifold ContDiff

namespace Canon.Skein.Tangle

variable {S : MarkedSurface} (e : S.carrier ≃ₜ closedBall (0 : ℂ) 1) (T : Tangle S.punctured)

/-- The place in the coordinates `e` of an end of a tangle. -/
def discEnd (p : T.End) : ℂ := e ((T.endPoint p).proj.1 : S.carrier)

lemma norm_discEnd (p : T.End) : ‖T.discEnd e p‖ = 1 :=
  (MarkedSurface.norm_eq_one_iff_mem_boundary e _).2
    (ModelWithCorners.isBoundaryPoint_iff_isBoundaryPoint_val.1
      (T.isTangleBand.end_boundary p.1 p.2))

variable {T}

/-- The two ends of an arc of an embedded diagram are different points. -/
lemma IsEmbeddedDiagram.discEnd_ne (hT : T.IsEmbeddedDiagram) {p q : T.End} (h : p ≠ q) :
    T.discEnd e p ≠ T.discEnd e q := fun he => by
  obtain ⟨i, b⟩ := p
  obtain ⟨j, b'⟩ := q
  have hm : ∀ b, endTime b ∈ Icc (0 : ℝ) 1 := fun b => by cases b <;> simp [endTime]
  obtain ⟨rfl, ht⟩ := hT.2.2.2.2 i j _ (hm b) _ (hm b')
    (Subtype.ext (e.injective (Subtype.ext he)))
  cases b <;> cases b' <;> simp [endTime] at ht h

/-- The arcs of an embedded diagram on the disc become straight in coordinates which agree with
the given ones on the boundary. -/
theorem IsEmbeddedDiagram.exists_straightening (hT : T.IsEmbeddedDiagram) :
    ∃ h : S.carrier ≃ₜ closedBall (0 : ℂ) 1, (∀ x ∈ S.boundary, h x = e x) ∧
      ∀ i, (fun t => (h ((T.arc i t).proj.1 : S.carrier) : ℂ)) '' Icc 0 1 =
        segment ℝ (T.discEnd e (i, false)) (T.discEnd e (i, true)) := by
  let γ : Fin T.numArcs → ℝ → ℂ := fun i t => e ((T.arc i t).proj.1 : S.carrier)
  have hK : interior (closedBall (0 : ℂ) 1) = ball 0 1 := interior_closedBall _ one_ne_zero
  have hγ : ∀ i, IsConvexCrossCut (closedBall (0 : ℂ) 1) (γ i) := fun i => by
    refine ⟨?_, fun s hs t ht h => (hT.2.2.2.2 i i s hs t ht
      (Subtype.ext (e.injective (Subtype.ext h)))).2, ?_, ?_, fun t ht => ?_⟩
    · exact (continuous_subtype_val.comp
        (e.continuous.comp continuous_subtype_val)).comp_continuousOn
        (continuous_fst.comp_continuousOn ((FiberBundle.continuous_proj
          (EuclideanSpace ℝ (Fin 2) × ℝ) (TangentSpace thickeningModel
            (M := S.punctured × ℝ))).comp_continuousOn (T.isTangleBand.smooth i).continuousOn))
    · rw [frontier_closedBall _ one_ne_zero]
      exact mem_sphere_zero_iff_norm.2 (norm_discEnd e T (i, false))
    · rw [frontier_closedBall _ one_ne_zero]
      exact mem_sphere_zero_iff_norm.2 (norm_discEnd e T (i, true))
    · rw [hK, mem_ball_zero_iff]
      refine (mem_closedBall_zero_iff.1 (e _).2).lt_of_ne fun h => ?_
      have hi := T.isTangleBand.arc_interior i t ht
      rw [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint] at hi
      exact hi (ModelWithCorners.isBoundaryPoint_iff_isBoundaryPoint_val.2
        ((MarkedSurface.norm_eq_one_iff_mem_boundary e _).1 h))
  obtain ⟨χ, hout, hχ⟩ := exists_homeomorph_crossCuts_segments Finset.univ
    (convex_closedBall (0 : ℂ) 1) (isCompact_closedBall _ _) (fun i _ => hγ i)
    (fun i _ => hK ▸ openSegment_subset_ball_of_ne
      (mem_closedBall_zero_iff.2 (norm_discEnd e T (i, false)).le)
      (mem_closedBall_zero_iff.2 (norm_discEnd e T (i, true)).le)
      (hT.discEnd_ne e (p := (i, false)) (q := (i, true)) (by simp)))
    (fun i _ j _ hij => disjoint_left.2 fun z ⟨s, hs, hs'⟩ ⟨t, ht, ht'⟩ =>
      hij (hT.2.2.2.2 i j s (Ioo_subset_Icc_self hs) t (Ioo_subset_Icc_self ht)
        (Subtype.ext (e.injective (Subtype.ext (hs'.trans ht'.symm))))).1)
    fun i _ j _ hij => ⟨fun h => hT.discEnd_ne e (p := (i, false)) (q := (j, false))
        (by simpa using hij) h.1,
      fun h => hT.discEnd_ne e (p := (i, false)) (q := (j, true)) (by simp) h.1⟩
  have hball : ∀ x, χ x ∈ closedBall (0 : ℂ) 1 ↔ x ∈ closedBall (0 : ℂ) 1 := fun x => by
    by_cases hx : x ∈ interior (closedBall (0 : ℂ) 1)
    · refine iff_of_true (interior_subset (by_contra fun hn => hn ?_)) (interior_subset hx)
      exact (χ.injective (hout _ hn)).symm ▸ hx
    · rw [hout x hx]
  let χ' : closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : ℂ) 1 := χ.subtype fun x => (hball x).symm
  have hb : ∀ z : ℂ, ‖z‖ = 1 → χ z = z := fun z hz => hout z <| by
    rw [hK, mem_ball_zero_iff, hz]
    exact lt_irrefl _
  refine ⟨e.trans χ', fun x hx => Subtype.ext
    (hb _ ((MarkedSurface.norm_eq_one_iff_mem_boundary e x).2 hx)), fun i => ?_⟩
  show (fun t => χ (γ i t)) '' Icc 0 1 = _
  rw [← insert_endpoints_openSegment, ← Ioo_union_both (zero_le_one' ℝ), image_union,
    image_pair, hb (γ i 0) (norm_discEnd e T (i, false)), hb (γ i 1) (norm_discEnd e T (i, true)),
    ← image_image χ (γ i), hχ i (Finset.mem_univ i), insert_eq, insert_eq, union_comm,
    union_assoc]
  rfl

/-- An embedded diagram on a disc without trivial loops has no loops. -/
theorem IsEmbeddedDiagram.numLoops_eq_zero_of_disc (e : S.carrier ≃ₜ closedBall (0 : ℂ) 1)
    (hM : S.BoundaryMarked) (hT : T.IsEmbeddedDiagram) (htriv : ∀ i, ¬T.IsTrivialLoop i) :
    T.numLoops = 0 := by
  refine Nat.eq_zero_of_not_pos fun hl => htriv ⟨0, hl⟩ ?_
  let b : ℂ ≃ₜ ball (0 : ℂ) 1 := Homeomorph.unitBall
  have hlt : ∀ z : ℂ, ‖(b z : ℂ)‖ < 1 := fun z => mem_ball_zero_iff.1 (b z).2
  let f : ℂ → S.punctured := fun z =>
    ⟨e.symm ⟨b z, ball_subset_closedBall (b z).2⟩, fun hm => (hlt z).ne <| by
      simpa using (MarkedSurface.norm_eq_one_iff_mem_boundary e _).2 (hM hm)⟩
  have hf : Topology.IsEmbedding f := (e.symm.isEmbedding.comp
    ((Topology.IsEmbedding.inclusion ball_subset_closedBall).comp b.isEmbedding)).codRestrict
      (S.punctured : Set S.carrier) fun z => (f z).2
  refine isTrivialLoop_of_isEmbedding hf hT _ fun t => ?_
  set x := (T.loop ⟨0, hl⟩ t).proj.1
  have hx : ‖(e x.1 : ℂ)‖ < 1 := (mem_closedBall_zero_iff.1 (e _).2).lt_of_ne fun h => by
    have hi := T.isTangleBand.loop_interior ⟨0, hl⟩ t
    rw [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint] at hi
    exact hi (ModelWithCorners.isBoundaryPoint_iff_isBoundaryPoint_val.2
      ((MarkedSurface.norm_eq_one_iff_mem_boundary e _).1 h))
  obtain ⟨z, hz⟩ := b.surjective ⟨e x.1, mem_ball_zero_iff.2 hx⟩
  exact ⟨z, Subtype.ext (e.symm_apply_eq.2 (Subtype.ext (congrArg Subtype.val hz :)))⟩

/-- A simple diagram on a disc has no loops. -/
theorem IsSimple.numLoops_eq_zero_of_disc (e : S.carrier ≃ₜ closedBall (0 : ℂ) 1)
    (hM : S.BoundaryMarked) (hT : T.IsSimple) : T.numLoops = 0 :=
  hT.1.numLoops_eq_zero_of_disc e hM hT.2.1

/-- Each arc of a simple diagram on a disc has marked points on both sides. -/
theorem IsSimple.exists_marked_lineHeight_nonpos (hM : S.BoundaryMarked) (hT : T.IsSimple)
    (i : Fin T.numArcs) (c : Bool) :
    ∃ p ∈ S.marked, lineHeight (T.discEnd e (i, c)) (T.discEnd e (i, !c)) (e p) ≤ 0 := by
  by_contra hno
  push Not at hno
  obtain ⟨h, hbd, hstr⟩ := hT.1.exists_straightening e
  have hMn : ∀ z ∈ (fun p => (e p : ℂ)) '' (S.marked : Set S.carrier), ‖z‖ ≤ 1 := by
    rintro _ ⟨p, -, rfl⟩
    exact mem_closedBall_zero_iff.1 (e p).2
  obtain ⟨i, c, hM', hfree⟩ := exists_innermost_chord
    (a := fun j b => T.discEnd e (j, b)) (fun _ _ => norm_discEnd e T _) hMn
    (fun j => hT.1.discEnd_ne e (by simp))
    (fun j k hjk => by
      show Disjoint (segment ℝ _ _) (segment ℝ _ _)
      rw [← hstr j, ← hstr k]
      refine disjoint_left.2 ?_
      rintro _ ⟨s, hs, rfl⟩ ⟨t, ht, e'⟩
      exact hjk (hT.1.2.2.2.2 j k s hs t ht
        (Subtype.ext (h.injective (Subtype.ext e'.symm)))).1)
    ⟨i, c, by rintro _ ⟨p, hp, rfl⟩; exact hno p hp⟩
  set x := T.discEnd e (i, c)
  set y := T.discEnd e (i, !c)
  have hxy : x ≠ y := hT.1.discEnd_ne e (by simp)
  obtain ⟨w, hwc, hw0, hw1, hw⟩ := exists_capPath (norm_discEnd e T (i, c))
    (norm_discEnd e T (i, !c)) hxy
  -- the cap side of the boundary, followed from the beginning of the arc to its end
  let cp : ℝ → ℂ := fun t => if c then w (1 - t) else w t
  have hcp : Continuous cp := by
    cases c <;> simp only [cp, Bool.false_eq_true, ↓reduceIte] <;> fun_prop
  have hcp' : ∀ t ∈ Icc (0 : ℝ) 1, ‖cp t‖ = 1 ∧ lineHeight x y (cp t) ≤ 0 := fun t ht => by
    cases c
    exacts [hw t ht, hw (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩]
  have hcpe : ∀ b, cp (endTime b) = T.discEnd e (i, b) := fun b => by
    cases c <;> cases b <;> simp [cp, endTime, hw0, hw1]
  -- the arc in the straight coordinates lies in the cap
  let g : ℝ → ℂ := fun t => h ((T.arc i t).proj.1 : S.carrier)
  have hg : ∀ t ∈ Icc (0 : ℝ) 1, lineHeight x y (g t) = 0 := fun t ht => by
    obtain ⟨u, v, hu, hv, huv, e'⟩ := hstr i ▸ mem_image_of_mem g ht
    have hz : lineHeight x y (T.discEnd e (i, false)) = 0 ∧
        lineHeight x y (T.discEnd e (i, true)) = 0 := by
      cases c <;> simp [x, y, lineHeight, Complex.mul_im] <;> ring
    rw [← e', show u = 1 - v by linarith, lineHeight_combo, hz.1, hz.2]
    ring
  have hge : ∀ b, g (endTime b) = T.discEnd e (i, b) := fun b => congrArg Subtype.val (hbd _
    (ModelWithCorners.isBoundaryPoint_iff_isBoundaryPoint_val.1 (T.isTangleBand.end_boundary i b)))
  let P : ℝ → Icc (0 : ℝ) 1 := projIcc 0 1 zero_le_one
  let Z : ℝ × ℝ → ℂ := fun q =>
    (1 - (P q.1 : ℝ)) • g (P q.2) + (P q.1 : ℝ) • cp (P q.2)
  have hZ : ∀ q, Z q ∈ closedBall (0 : ℂ) 1 ∧ lineHeight x y (Z q) ≤ 0 := fun q => by
    refine ⟨convex_closedBall (0 : ℂ) 1 (h _).2 (mem_closedBall_zero_iff.2
      (hcp' _ (P q.2).2).1.le) (by linarith [(P q.1).2.2]) (P q.1).2.1 (by ring), ?_⟩
    rw [lineHeight_combo, hg _ (P q.2).2]
    nlinarith [(P q.1).2.1, (hcp' _ (P q.2).2).2]
  have hnm : ∀ q, h.symm ⟨Z q, (hZ q).1⟩ ∈ S.punctured := fun q hm => by
    refine not_lt.2 (hZ q).2 ?_
    have := hM' _ ⟨_, hm, rfl⟩
    simp only at this
    rwa [← congrArg Subtype.val (hbd _ (hM hm)), h.apply_symm_apply] at this
  have hcg : Continuous fun t : Icc (0 : ℝ) 1 => g t :=
    (continuous_subtype_val.comp (h.continuous.comp continuous_subtype_val)).comp
      (continuous_fst.comp ((FiberBundle.continuous_proj (EuclideanSpace ℝ (Fin 2) × ℝ)
        (TangentSpace thickeningModel (M := S.punctured × ℝ))).comp
          ((T.isTangleBand.smooth i).continuousOn.comp_continuous continuous_subtype_val
            fun t => t.2)))
  have hP : Continuous P := continuous_projIcc
  have hP1 : Continuous fun q : ℝ × ℝ => (P q.1 : ℝ) :=
    continuous_subtype_val.comp (hP.comp continuous_fst)
  have hP2 : Continuous fun q : ℝ × ℝ => (P q.2 : ℝ) :=
    continuous_subtype_val.comp (hP.comp continuous_snd)
  have hZc : Continuous Z :=
    ((continuous_const.sub hP1).smul (hcg.comp (hP.comp continuous_snd))).add
      (hP1.smul (hcp.comp hP2))
  have hPt : ∀ t ∈ Icc (0 : ℝ) 1, (P t : ℝ) = t := fun t ht => by
    simp only [P, projIcc_of_mem _ ht]
  refine hT.2.2 i ⟨fun q => ⟨h.symm ⟨Z q, (hZ q).1⟩, hnm q⟩,
    ((h.symm.continuous.comp (hZc.subtype_mk _)).subtype_mk _).continuousOn, fun t ht => ?_,
    fun t ht => ?_, fun s hs => ⟨?_, ?_⟩, fun q hq => ⟨fun j => ?_, fun j hj u hu e' => ?_⟩⟩
  · refine Subtype.ext (h.symm_apply_eq.2 (Subtype.ext ?_))
    simp [Z, g, hPt 0 (left_mem_Icc.2 zero_le_one), hPt t ht]
  · refine ModelWithCorners.isBoundaryPoint_iff_isBoundaryPoint_val.2
      ((MarkedSurface.norm_eq_one_iff_mem_boundary h _).1 ?_)
    simp [Z, hPt 1 (right_mem_Icc.2 zero_le_one), hPt t ht, (hcp' t ht).1]
  · refine Subtype.ext (h.symm_apply_eq.2 (Subtype.ext ?_))
    show Z (s, 0) = g (endTime false)
    rw [hge]
    simp only [Z, hPt s hs, hPt 0 (left_mem_Icc.2 zero_le_one)]
    rw [show g 0 = g (endTime false) from rfl, show cp 0 = cp (endTime false) from rfl, hge, hcpe,
      ← add_smul, sub_add_cancel, one_smul]
  · refine Subtype.ext (h.symm_apply_eq.2 (Subtype.ext ?_))
    show Z (s, 1) = g (endTime true)
    rw [hge]
    simp only [Z, hPt s hs, hPt 1 (right_mem_Icc.2 zero_le_one)]
    rw [show g 1 = g (endTime true) from rfl, show cp 1 = cp (endTime true) from rfl, hge, hcpe,
      ← add_smul, sub_add_cancel, one_smul]
  · exact absurd j.isLt (by simp [IsSimple.numLoops_eq_zero_of_disc e hM hT])
  · have hpos := hfree j hj _ (hstr j ▸ mem_image_of_mem _ hu)
    rw [← congrArg Subtype.val (congrArg h (congrArg Subtype.val e')), h.apply_symm_apply] at hpos
    exact not_lt.2 (hZ q).2 hpos

end Canon.Skein.Tangle

end
