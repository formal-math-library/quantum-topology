import Canon.Other.Proofs.Lemmas.Combinatorics.TriangleMatching
import Canon.Other.Proofs.Lemmas.Manifold.PlaneCurves.DiscFilling
import Canon.Other.Proofs.Lemmas.Manifold.PlaneCurves.Schoenflies
import Canon.Other.Proofs.Lemmas.Skein.Splitting.Triangle.HalfPlane

/-!
# Simple diagrams in the model triangle

A simple diagram in the model triangle has no loop, as every embedded circle there bounds a disc,
and no arc with both ends on one edge, as the shortest one could be pushed into the edge. So its
ends, in their order along the rim, are matched as in a non-crossing matching between the sides.

## Main declarations

* `Canon.Skein.StripModel.endPlace`: the place of an end on the rim.
* `Canon.Skein.StripModel.numLoops_eq_zero_of_isSimple`
* `Canon.Skein.StripModel.halfPlaneSide_endPlace_ne`
* `Canon.Skein.StripModel.isTriangleMatching_endPlace`
-/

noncomputable section

open Complex Set Filter Metric
open scoped Manifold ContDiff Topology Real

namespace Canon.Skein.StripModel

open Bigon (Spot dom)
open PlaneCurves

variable {T : Tangle (surface false).punctured}

/-- The place of an end of a tangle on the rim of the half plane. -/
def endPlace (T : Tangle (surface false).punctured) (p : T.End) : ℝ :=
  (toHalfPlane (coordAt false (T.endPoint p).proj)).re

/-- Two boundary points lie on one edge exactly when their places lie on one side. -/
lemma sameBoundaryEdge_iff_halfPlaneSide {q q' : (surface false).punctured × ℝ}
    (hq : (𝓡∂ 2).IsBoundaryPoint q.1) (hq' : (𝓡∂ 2).IsBoundaryPoint q'.1) :
    SameBoundaryEdge q.1 q'.1 ↔ halfPlaneSide (toHalfPlane (coordAt false q)).re =
      halfPlaneSide (toHalfPlane (coordAt false q')).re := by
  rw [← sameEdge_iff (coordAt_mem q) (coordAt_mem q') (isBoundaryPoint_iff.1 hq)
    (isBoundaryPoint_iff.1 hq')]
  exact ⟨sameEdge_of_sameBoundaryEdge, sameBoundaryEdge_of_sameEdge (isBoundaryPoint_iff.1 hq)⟩

/-- A diagram without double points and trivial loops in the model triangle has no loop. -/
theorem numLoops_eq_zero_of_isSimple (hT : T.IsSimple) : T.numLoops = 0 := by
  by_contra hne
  set i : Fin T.numLoops := ⟨0, Nat.pos_of_ne_zero hne⟩
  have hB := isBand_bandOf T
  set P : ℝ → Spot := fun t => coordAt false (T.loop i t).proj
  set c : ℝ → ℂ := fun t => toHalfPlane (P t)
  have hP : ContDiff ℝ ∞ P := contDiffOn_univ.1 (hB.smooth (.inl i)).fst
  have hpos : ∀ t, 0 < (c t).im := fun t => by
    refine (toHalfPlane_mem (coordAt_mem _)).1.lt_of_ne fun e => ?_
    have h := hB.loop_interior i t
    rcases (im_eq_zero_iff_level (coordAt_mem (T.loop i t).proj)).1 e.symm with h' | h' <;>
      linarith [h.1, h.2, show (bandOf T (.inl i) t).1.1 = (P t).1 from rfl]
  have hloop : IsLoop c := by
    refine ⟨contDiff_toHalfPlane.comp hP,
      fun t => congrArg toHalfPlane (congrArg Prod.fst (hB.periodic i t)),
      fun s t e => (hT.1.2.2.1 i i s t (fst_eq_of_toHalfPlane_eq e)).2, fun t => ?_⟩
    have hd := hasDerivWithinAt_toHalfPlane
      ((hP.differentiable (by simp) t).hasDerivAt.hasDerivWithinAt (s := univ))
    rw [hasDerivWithinAt_univ] at hd
    rw [show deriv c t = _ from hd.deriv]
    obtain ⟨a, ha, hv⟩ := hT.1.1 i t
    have hvec : (bandOf T (.inl i) t).2 = (0, 0, a) := by
      show coordDeriv false (T.loop i t).proj (T.loop i t).2 = _
      rw [show (T.loop i t).2 = (0, a) from hv, coordDeriv_vertical]
    have hind := hB.independent (.inl i) t (mem_univ t)
    rw [hvec, show derivWithin (fun u => (bandOf T (.inl i) u).1) (dom (m := T.numArcs) (.inl i)) t =
      deriv P t from congrArg (fun g => g t) derivWithin_univ] at hind
    exact velocity_ne_zero ⟨rfl, rfl⟩ ha.ne' hind
  obtain ⟨M, ⟨K, hK, hfix⟩, hM⟩ := hloop.exists_motion_image_sphere
  -- the disc lies in the open half plane
  have hdisc : ∀ z : ℂ, ‖z‖ ≤ 1 → 0 < (M.toFun 1 z).im := by
    intro z hz
    by_contra hle
    set L : Set ℂ := {w | w.im ≤ 0}
    have hLc : IsPreconnected L := (convex_halfSpace_le imLm.isLinear 0).isPreconnected
    have hpre : IsPreconnected (M.invFun 1 '' L) :=
      hLc.image _ (M.contMDiff_invFun_apply 1).continuous.continuousOn
    have hoff : ∀ w ∈ M.invFun 1 '' L, ‖w‖ ≠ 1 := by
      rintro _ ⟨w, hw, rfl⟩ h1
      obtain ⟨t, ht⟩ : w ∈ range c := by
        rw [← hM]
        exact ⟨_, mem_sphere_zero_iff_norm.2 h1, M.right_inv 1 w⟩
      exact absurd (ht ▸ hw : (c t).im ≤ 0) (not_le.2 (hpos t))
    obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
    set w : ℂ := ((|R| + 2 : ℝ) : ℂ)
    have hwn : ‖w‖ = |R| + 2 := by
      simp only [w, Complex.norm_real, Real.norm_eq_abs]
      exact abs_of_nonneg (by positivity)
    have hwfix : M.invFun 1 w = w := by
      have h := hfix 1 w fun hw => by
        have := mem_closedBall_zero_iff.1 (hR hw)
        rw [hwn] at this
        linarith [le_abs_self R]
      conv_lhs => rw [← h]
      exact M.left_inv 1 w
    have hzin : z ∈ M.invFun 1 '' L :=
      ⟨_, not_lt.1 hle, M.left_inv 1 z⟩
    rcases hz.eq_or_lt with h1 | h1
    · exact hoff z hzin h1
    · have := norm_lt_one_of_mem hpre hoff hzin h1 (⟨w, by simp [L, w], hwfix⟩ : w ∈ M.invFun 1 '' L)
      rw [hwn] at this
      linarith [abs_nonneg R]
  have hmem : ∀ z : closedBall (0 : ℂ) 1, M.toFun 1 z ∈ halfPlaneSet := fun z => by
    have h := hdisc z (mem_closedBall_zero_iff.1 z.2)
    exact ⟨h.le, fun e => by simp [e] at h, fun e => by simp [e] at h⟩
  set f : closedBall (0 : ℂ) 1 → (surface false).punctured :=
    fun z => surfacePoint (M.toFun 1 z)
  have hfc : Continuous f := continuousOn_surfacePoint.comp_continuous
    ((M.contMDiff_toFun_apply 1).continuous.comp continuous_subtype_val) hmem
  have hback : ∀ z, toHalfPlane (coordAt false (f z, (0 : ℝ))) = M.toFun 1 z := fun z =>
    toHalfPlane_surfacePoint (hmem z) 0
  have hinj : Function.Injective f := fun z w e => Subtype.ext
    ((Function.LeftInverse.injective (M.left_inv 1))
      (by rw [← hback z, ← hback w, e]))
  refine hT.2.1 i ⟨f, (hfc.isClosedEmbedding hinj).isEmbedding, ?_⟩
  have hfz : ∀ (z : closedBall (0 : ℂ) 1) (t : ℝ), M.toFun 1 z = c t → f z = (T.loop i t).proj.1 :=
    fun z t e => fst_eq_of_toHalfPlane_eq (q := (f z, (0 : ℝ))) ((hback z).trans e)
  ext x
  constructor
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨t, ht⟩ : M.toFun 1 z ∈ range c := hM ▸ mem_image_of_mem _ (mem_sphere_zero_iff_norm.2 hz)
    exact ⟨t, (hfz z t ht.symm).symm⟩
  · rintro ⟨t, rfl⟩
    obtain ⟨z, hz, e⟩ : c t ∈ M.toFun 1 '' sphere 0 1 := hM ▸ mem_range_self t
    exact ⟨⟨z, sphere_subset_closedBall hz⟩, mem_sphere_zero_iff_norm.1 hz, hfz _ t e⟩

/-- No arc of a simple diagram in the model triangle has both ends on one edge. -/
theorem halfPlaneSide_endPlace_ne (hT : T.IsSimple) (i : Fin T.numArcs) :
    halfPlaneSide (endPlace T (i, false)) ≠ halfPlaneSide (endPlace T (i, true)) := by
  classical
  have hno := numLoops_eq_zero_of_isSimple hT
  obtain ⟨u, h, hd, -, huh⟩ := exists_halfPlaneBand hT.1 hno
  have hI0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have hI1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  set a : Fin T.numArcs → ℝ := fun i => (u i 0).re
  set b : Fin T.numArcs → ℝ := fun i => (u i 1).re
  have hp0 : ∀ i, endPlace T (i, false) = a i := fun i => by
    show _ = (u i 0).re
    rw [(huh i 0 hI0).1]
    rfl
  have hp1 : ∀ i, endPlace T (i, true) = b i := fun i => by
    show _ = (u i 1).re
    rw [(huh i 1 hI1).1]
    rfl
  rw [hp0, hp1]
  intro hbad
  obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image
    (Finset.univ.filter fun j => halfPlaneSide (a j) = halfPlaneSide (b j)) (fun j => |a j - b j|)
    ⟨i, by simpa using hbad⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hmin
  have hbetween : ∀ {x : ℝ}, x ∈ uIcc (a i) (b i) → halfPlaneSide x = halfPlaneSide (a i) :=
    fun hx => halfPlaneSide_eq_of_mem_uIcc hi hx
  have hinside : ∀ j, j ≠ i → a j ∉ uIoo (a i) (b i) := by
    intro j hj hja
    have hjb := (hd.system.mem_uIoo_iff hj.symm).1 hja
    have hjs : halfPlaneSide (a j) = halfPlaneSide (b j) :=
      (hbetween (uIoo_subset_uIcc_self hja)).trans (hbetween (uIoo_subset_uIcc_self hjb)).symm
    have := hmin j hjs
    simp only [uIoo, mem_Ioo] at hja hjb
    rcases le_total (a i) (b i) with hle | hle
    · rw [min_eq_left hle, max_eq_right hle] at hja hjb
      rw [abs_of_nonpos (sub_nonpos.2 hle)] at this
      rcases abs_choice (a j - b j) with e | e <;> rw [e] at this <;> linarith
    · rw [min_eq_right hle, max_eq_left hle] at hja hjb
      rw [abs_of_nonneg (sub_nonneg.2 hle)] at this
      rcases abs_choice (a j - b j) with e | e <;> rw [e] at this <;> linarith
  -- push the shortest such arc into its edge
  obtain ⟨Z, hZc, hZ0, hZe, hZ⟩ := hd.system.exists_homotopy_axis i hinside
  have hZm : ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, Z q ∈ halfPlaneSet := by
    intro q hq
    obtain ⟨him, hre, -⟩ := hZ q hq
    have key : (Z q).im = 0 → (Z q).re ≠ 0 ∧ (Z q).re ≠ -1 := fun h =>
      halfPlaneSide_between hi (hd.end_ne i false) (hd.end_ne i true) (hre h)
    refine ⟨him, fun e => ?_, fun e => ?_⟩
    · exact (key (by simp [e])).1 (by simp [e])
    · exact (key (by simp [e])).2 (by simp [e])
  refine hT.2.2 i ⟨fun q => surfacePoint (Z q), continuousOn_surfacePoint.comp hZc hZm,
    fun t ht => surfacePoint_eq (hZm _ ⟨hI0, ht⟩) ((hZ0 t ht).1.trans (huh i t ht).1),
    fun t ht => isBoundaryPoint_surfacePoint (hZm _ ⟨hI1, ht⟩) (hZ0 t ht).2,
    fun s hs => ⟨surfacePoint_eq (hZm _ ⟨hs, hI0⟩) ((hZe s hs).1.trans (huh i 0 hI0).1),
      surfacePoint_eq (hZm _ ⟨hs, hI1⟩) ((hZe s hs).2.trans (huh i 1 hI1).1)⟩,
    fun q hq => ⟨fun j => (Fin.cast hno j).elim0,
      fun j hj t ht e => (hZ q hq).2.2 j hj t ht ?_⟩⟩
  rw [(huh j t ht).1, ← toHalfPlane_surfacePoint (hZm q hq) 0]
  exact toHalfPlane_congr e

/-- The places of the ends of an embedded diagram are different. -/
lemma endPlace_injective (hT : T.IsEmbeddedDiagram) (h0 : T.numLoops = 0) :
    Function.Injective (endPlace T) := by
  obtain ⟨u, h, hd, -, huh⟩ := exists_halfPlaneBand hT h0
  have he : ∀ p : T.End, endPlace T p = (u p.1 (cond p.2 1 0)).re := fun p => by
    have := (huh p.1 (endTime p.2) (endTime_mem p.2)).1
    have hb : endTime p.2 = cond p.2 1 0 := by cases p.2 <;> rfl
    rw [← hb, this]
    rfl
  intro p q e
  rw [he, he] at e
  exact hd.system.re_end_injective e

/-- Along the rim the ends of an embedded diagram whose arcs lead between different sides are
matched without crossings and between different sides. -/
theorem isTriangleMatching_endPlace (hT : T.IsEmbeddedDiagram) (h0 : T.numLoops = 0)
    (hside : ∀ i, halfPlaneSide (endPlace T (i, false)) ≠ halfPlaneSide (endPlace T (i, true))) :
    let _ : LinearOrder T.End := LinearOrder.lift' (endPlace T) (endPlace_injective hT h0)
    IsTriangleMatching (fun p : T.End => halfPlaneSide (endPlace T p))
      fun p : T.End => (p.1, !p.2) := by
  intro _
  obtain ⟨u, h, hd, -, huh⟩ := exists_halfPlaneBand hT h0
  have he : ∀ p : T.End, endPlace T p = (u p.1 (cond p.2 1 0)).re := fun p => by
    have := (huh p.1 (endTime p.2) (endTime_mem p.2)).1
    have hb : endTime p.2 = cond p.2 1 0 := by cases p.2 <;> rfl
    rw [← hb, this]
    rfl
  refine ⟨fun p => by simp, fun ⟨i, e⟩ => ?_, fun x y hxy hyM => ?_⟩
  · cases e
    exacts [(hside i).symm, hside i]
  · change endPlace T x < endPlace T y at hxy
    change endPlace T y < endPlace T (x.1, !x.2) at hyM
    show endPlace T x < endPlace T (y.1, !y.2) ∧ endPlace T (y.1, !y.2) < endPlace T (x.1, !x.2)
    obtain ⟨i, e⟩ := x
    obtain ⟨j, f⟩ := y
    have hij : i ≠ j := fun hij => by
      subst hij
      cases e <;> cases f <;> simp at hxy hyM
    have hiff := hd.system.mem_uIoo_iff hij
    simp only [he, uIoo, mem_Ioo] at hxy hyM hiff ⊢
    cases e <;> cases f <;> simp only [Bool.not_false, Bool.not_true, cond_false, cond_true] at hxy hyM ⊢ <;>
      first
        | (rw [min_eq_left (by linarith), max_eq_right (by linarith)] at hiff
           first
             | exact hiff.1 ⟨hxy, hyM⟩
             | exact hiff.2 ⟨hxy, hyM⟩)
        | (rw [min_eq_right (by linarith), max_eq_left (by linarith)] at hiff
           first
             | exact hiff.1 ⟨hxy, hyM⟩
             | exact hiff.2 ⟨hxy, hyM⟩)

end Canon.Skein.StripModel
