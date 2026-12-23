import Canon.Other.Proofs.Lemmas.Skein.DiscTangle.HalfPlaneChart
import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.Slab.Front
import Canon.Other.Proofs.Lemmas.Skein.StatedCharacter.BoundaryChart
import Canon.Other.Proofs.Lemmas.Skein.StatedComponents.Relations

/-!
# Half plane charts of the model triangle in strip coordinates

A positive half plane chart of the model triangle, read in strip coordinates with the position
across first, reverses the orientation. Its edge goes to one of the lines `x = 0` and `x = 1`, the
level away from this line increases inwards with positive speed, and the shift of the heights in
the slab is stationary there.

## Main results

* `Canon.QuantumTrace.edgeCoord_det_neg`
* `Canon.QuantumTrace.edgeLevel_fderivWithin`
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace Canon.QuantumTrace

open Skein StripModel
open Skein.Bigon (Spot stripPlane stripScale stripVelocity stripScale_pos)
open SmoothDisc (halfPoint val_halfPoint)

private abbrev P := EuclideanSpace ℝ (Fin 2)

/-- The closed half plane of nonnegative first coordinates. -/
def halfPlane : Set P := {v | 0 ≤ v 0}

/-- The strip coordinates, position across first, of a half plane chart of the model triangle. -/
def edgeCoord (ψ : EuclideanHalfSpace 2 → (surface false).punctured) (v : P) : ℝ × ℝ :=
  ((coordAt false (ψ (halfPoint v), 0)).1, (coordAt false (ψ (halfPoint v), 0)).2.1)

/-- The level away from the face at the bottom or at the top. -/
def edgeLevel (top : Bool) (q : ℝ × ℝ) : ℝ := if top then 1 - q.1 else q.1

/-- The closed half plane has tangent cones that span. -/
lemma uniqueDiffOn_halfPlane : UniqueDiffOn ℝ halfPlane := by
  refine uniqueDiffOn_convex (convex_halfSpace_ge (EuclideanSpace.proj 0).isLinear 0) ?_
  refine ⟨Canon.planePoint 1 0, mem_interior.2 ⟨{v : P | 0 < v 0},
    fun v hv => show (0 : ℝ) ≤ v 0 from le_of_lt hv,
    isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 0), by simp⟩⟩

/-- A point of a half plane chart in strip coordinates. -/
lemma coordAt_edgeColumn (ψ : EuclideanHalfSpace 2 → (surface false).punctured) (c r : ℝ)
    (q : EuclideanSpace ℝ (Fin 3)) :
    coordAt false (column (ψ ∘ halfPlanePoint) c r q) =
      ((edgeCoord ψ (Skein.planePoint q)).1, (edgeCoord ψ (Skein.planePoint q)).2,
        c + r * q 2) := by
  have e : halfPlanePoint q = halfPoint (Skein.planePoint q) :=
    Subtype.ext (plane_ext (by simp [halfPlanePoint, halfPoint, Skein.planePoint])
      (by simp [halfPlanePoint, halfPoint, Skein.planePoint]))
  simp only [edgeCoord, column, comp_apply, e]
  rfl

variable {ψ : EuclideanHalfSpace 2 → (surface false).punctured}
  (hψ : IsPositiveHalfPlaneChart (surface false).puncturedOrientation ψ)
include hψ

/-- The coordinates are smooth up to the edge. -/
lemma contDiffOn_edgeCoord : ContDiffOn ℝ ∞ (edgeCoord ψ) halfPlane := by
  have h1 : ContMDiffOn 𝓘(ℝ, P) (𝓡∂ 2) ∞ halfPoint halfPlane := by
    have h := (𝓡∂ 2).contMDiffOn_symm (n := ∞)
    rw [range_modelWithCornersEuclideanHalfSpace] at h
    refine h.congr fun v hv => ?_
    refine Subtype.ext ?_
    rw [val_halfPoint hv]
    exact plane_ext
      (by simp [modelWithCornersEuclideanHalfSpace, max_eq_left (show 0 ≤ v 0 from hv)])
      (by simp [modelWithCornersEuclideanHalfSpace])
  have h2 := (contMDiff_coordAt false).comp_contMDiffOn
    (((hψ.2.1.comp_contMDiffOn h1).prodMk (contMDiffOn_const (c := (0 : ℝ)))))
  exact (contMDiffOn_iff_contDiffOn.1 h2).fst.prodMk (contMDiffOn_iff_contDiffOn.1 h2).snd.fst

omit hψ in
/-- The coordinates are those of a point of the strip. -/
lemma edgeCoord_mem (v : P) :
    (edgeCoord ψ v).1 ∈ Icc (0 : ℝ) 1 ∧ edgeCoord ψ v ≠ ((1 : ℝ), (0 : ℝ)) := by
  have hm := coordAt_mem (b := false) (ψ (halfPoint v), (0 : ℝ))
  refine ⟨hm.1, fun h => ?_⟩
  simp only [edgeCoord, Prod.mk.injEq] at h
  exact hm.2.1 h.1 h.2

/-- In strip coordinates, with the position across first, a positive half plane chart reverses
the orientation, up to the edge. -/
theorem edgeCoord_det_neg {v : P} (hv : v ∈ halfPlane) :
    (fderivWithin ℝ (edgeCoord ψ) halfPlane v (Canon.planePoint 1 0)).1 *
        (fderivWithin ℝ (edgeCoord ψ) halfPlane v (Canon.planePoint 0 1)).2 -
      (fderivWithin ℝ (edgeCoord ψ) halfPlane v (Canon.planePoint 1 0)).2 *
        (fderivWithin ℝ (edgeCoord ψ) halfPlane v (Canon.planePoint 0 1)).1 < 0 := by
  set D := fderivWithin ℝ (edgeCoord ψ) halfPlane v
  obtain ⟨E, hE, hpos⟩ :=
    DiscTangle.exists_hasFDerivWithinAt_planeMapOf hψ.pushOpens (halfPoint v)
  rw [val_halfPoint hv] at hE
  have hval : ∀ u, DiscTangle.planeMapOf (Subtype.val ∘ ψ) u =
      planeSwap (stripPlane (edgeCoord ψ u).1 (edgeCoord ψ u).2) := fun u => by
    have hm := coordAt_mem (b := false) (ψ (halfPoint u), (0 : ℝ))
    have e : ψ (halfPoint u) = (pointAt false (coordAt false (ψ (halfPoint u), (0 : ℝ)))).1 :=
      (congrArg Prod.fst (pointAt_coordAt (ψ (halfPoint u), (0 : ℝ)))).symm
    exact ((congrArg (fun z : (surface false).punctured => SmoothDisc.val z.1) e).trans
      (congrArg SmoothDisc.val (pointAt_fst_val hm))).trans
        ((val_discSwap _).trans (congrArg planeSwap (Bigon.val_stripPoint hm.1 _)))
  have hd := ((contDiffOn_edgeCoord hψ).differentiableOn (by simp) v hv).hasFDerivWithinAt
  have hDE : ∀ e, E e = planeSwap
      (stripVelocity (edgeCoord ψ v).1 (edgeCoord ψ v).2 (D e).1 (D e).2) := by
    set f : ℝ × ℝ → P := fun q => planeSwap (stripPlane q.1 q.2) with hf
    have hswap : ∀ w, planeSwap w =
        w 1 • EuclideanSpace.single 0 (1 : ℝ) + w 0 • EuclideanSpace.single 1 (1 : ℝ) := fun w =>
      plane_ext (by simp [planeSwap]) (by simp [planeSwap])
    have hfd : DifferentiableAt ℝ f (edgeCoord ψ v) := by
      refine ((contDiff_planeSwap (n := ∞)).differentiable (by simp) _).comp _ ?_
      exact ((contDiffAt_planePoint
        (((contDiffAt_const.mul contDiffAt_fst).sub contDiffAt_const).mul
          (Bigon.contDiff_stripScale.contDiffAt.comp _ contDiffAt_snd))
        (contDiffAt_snd.mul (Bigon.contDiff_stripScale.contDiffAt.comp _ contDiffAt_snd))) :
        ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => stripPlane q.1 q.2) _).differentiableAt (by simp)
    have hu : UniqueDiffWithinAt ℝ halfPlane v := uniqueDiffOn_halfPlane v hv
    have hEq : E = (fderiv ℝ f (edgeCoord ψ v)).comp D := hu.eq hE
      ((hfd.hasFDerivAt.comp_hasFDerivWithinAt v hd).congr (fun u _ => hval u) (hval v))
    intro e
    rw [hEq]
    have hl : HasDerivAt (fun s : ℝ => edgeCoord ψ v + s • D e) (D e) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (D e)).const_add (edgeCoord ψ v)
    have h2 := Bigon.hasDerivAt_stripPlane (x := fun s : ℝ => (edgeCoord ψ v + s • D e).1)
      (y := fun s : ℝ => (edgeCoord ψ v + s • D e).2) hl.fst hl.snd
    simp only [zero_smul, add_zero] at h2
    have h3 := (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
        h2).smul_const (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))).add
      (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
        h2).smul_const (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)))
    have hl' := hfd.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hl (by simp)
    rw [hswap]
    refine hl'.unique (h3.congr_of_eventuallyEq (.of_forall fun s => ?_))
    simp [hf, hswap]
  rw [hDE, hDE] at hpos
  have hs := stripScale_pos (edgeCoord ψ v).2
  simp [SmoothDisc.cross, planeSwap, stripVelocity] at hpos
  by_contra hcon
  nlinarith [mul_nonneg (not_lt.1 hcon) (pow_pos hs 4).le]

/-- At a point where the differential is onto the position across is not stationary. -/
lemma fderivWithin_fst_ne {v : P} (hv : v ∈ halfPlane) :
    ¬∀ e, (fderivWithin ℝ (edgeCoord ψ) halfPlane v e).1 = 0 := fun h => by
  have := edgeCoord_det_neg hψ hv
  simp [h] at this

variable {top : Bool}

/-- The edge goes to one face. -/
lemma edgeLevel_edgeCoord_zero (h0 : edgeLevel top (edgeCoord ψ 0) = 0) {v : P} (hv : v 0 = 0) :
    edgeLevel top (edgeCoord ψ v) = 0 := by
  have hb : ∀ t, edgeLevel top (edgeCoord ψ (Canon.planePoint 0 t)) = 0 ∨
      edgeLevel top (edgeCoord ψ (Canon.planePoint 0 t)) = 1 := fun t => by
    have h := (isBoundaryPoint_iff (q := (ψ (halfPoint (Canon.planePoint 0 t)), (0 : ℝ)))).1
      (hψ.isBoundaryPoint (by rw [val_halfPoint (by simp)]; simp))
    rcases h with h | h <;> cases top <;> simp [edgeLevel, edgeCoord, h]
  set f : ℝ → ℝ := fun t => edgeLevel top (edgeCoord ψ (Canon.planePoint 0 t))
  have hc : Continuous f := by
    have h1 : Continuous fun t : ℝ => edgeCoord ψ (Canon.planePoint 0 t) :=
      (contDiffOn_edgeCoord hψ).continuousOn.comp_continuous
        (continuous_planePoint continuous_const continuous_id) fun t => by simp [halfPlane]
    cases top
    · exact continuous_fst.comp h1
    · exact continuous_const.sub (continuous_fst.comp h1)
  have hv' : v = Canon.planePoint 0 (v 1) := plane_ext (by simpa using hv) (by simp)
  have hz : (0 : P) = Canon.planePoint 0 0 := plane_ext (by simp) (by simp)
  rw [hz] at h0
  rw [hv']
  refine (hb (v 1)).resolve_right fun h1 => ?_
  obtain ⟨t, -, ht⟩ := intermediate_value_uIcc (hc.continuousOn (s := uIcc 0 (v 1)))
    (show (1 / 2 : ℝ) ∈ uIcc (f 0) (f (v 1)) by
      rw [show f 0 = 0 from h0, show f (v 1) = 1 from h1, uIcc_of_le zero_le_one]
      norm_num)
  rcases hb t with h | h <;> change f t = _ at h <;> rw [ht] at h <;> norm_num at h

/-- The position across stays off the faces away from the edge. -/
lemma edgeCoord_fst_mem_Ioo {v : P} (hv : 0 < v 0) : (edgeCoord ψ v).1 ∈ Ioo (0 : ℝ) 1 := by
  have hi : halfPlane ∈ 𝓝 v :=
    mem_of_superset ((isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 0)).mem_nhds hv)
      fun w h => show (0 : ℝ) ≤ w 0 from le_of_lt h
  have hd : DifferentiableAt ℝ (edgeCoord ψ) v :=
    ((contDiffOn_edgeCoord hψ).contDiffAt hi).differentiableAt (by simp)
  have key : fderiv ℝ (fun w => (edgeCoord ψ w).1) v ≠ 0 := fun h => by
    refine fderivWithin_fst_ne hψ hv.le fun e => ?_
    rw [fderivWithin_of_mem_nhds hi]
    simpa [hd.hasFDerivAt.fst.fderiv] using DFunLike.congr_fun h e
  obtain ⟨h0, h1⟩ := (edgeCoord_mem v).1
  refine ⟨lt_of_le_of_ne h0 fun h => key ?_, lt_of_le_of_ne h1 fun h => key ?_⟩
  · exact IsLocalMin.fderiv_eq_zero
      (.of_forall fun w => h.symm.trans_le (edgeCoord_mem w).1.1)
  · exact IsLocalMax.fderiv_eq_zero
      (.of_forall fun w => (edgeCoord_mem w).1.2.trans_eq h.symm)

omit hψ in
/-- The differential of the shift of heights vanishes on the faces. -/
lemma fderiv_slabShift_eq_zero {q : ℝ × ℝ} (hq : q ≠ (1, 0)) (h : q.1 = 0 ∨ q.1 = 1) :
    fderiv ℝ slabShift q = 0 := by
  obtain ⟨x, y⟩ := q
  have hv : slabShift (x, y) = 0 ∨ slabShift (x, y) = 1 := by
    rcases h with h | h <;> simp only at h <;> subst h
    · exact .inl (slabShift_zero y)
    · rw [slabShift_one (fun hy => hq (by rw [hy]))]
      split_ifs <;> simp
  rcases hv with hv | hv
  · exact IsLocalMin.fderiv_eq_zero (.of_forall fun w => hv.trans_le slabShift_mem.1)
  · exact IsLocalMax.fderiv_eq_zero (.of_forall fun w => slabShift_mem.2.trans_eq hv.symm)

/-- On the edge the level is stationary along the edge and increases inwards. -/
theorem edgeLevel_fderivWithin (h0 : edgeLevel top (edgeCoord ψ 0) = 0) {v : P} (hv : v 0 = 0) :
    fderivWithin ℝ (edgeLevel top ∘ edgeCoord ψ) halfPlane v (Canon.planePoint 0 1) = 0 ∧
      0 < fderivWithin ℝ (edgeLevel top ∘ edgeCoord ψ) halfPlane v (Canon.planePoint 1 0) := by
  have hmem : v ∈ halfPlane := hv.ge
  have hd := ((contDiffOn_edgeCoord hψ).differentiableOn (by simp) v hmem).hasFDerivWithinAt
  set D := fderivWithin ℝ (edgeCoord ψ) halfPlane v
  set σ : ℝ := if top then -1 else 1
  have hσ : σ ≠ 0 := by cases top <;> simp [σ]
  have hL : HasFDerivWithinAt (edgeLevel top ∘ edgeCoord ψ)
      (σ • (ContinuousLinearMap.fst ℝ ℝ ℝ).comp D) halfPlane v := by
    have h := hd.fst
    cases top
    · refine (h.congr_fderiv (by simp [σ])).congr (fun u _ => ?_) ?_ <;> simp [edgeLevel]
    · refine ((h.const_sub 1).congr_fderiv (neg_one_smul ℝ _).symm).congr (fun u _ => ?_) ?_ <;>
        simp [edgeLevel]
  rw [hL.fderivWithin (uniqueDiffOn_halfPlane v hmem)]
  set L := σ • (ContinuousLinearMap.fst ℝ ℝ ℝ).comp D
  have hLe : ∀ e, L e = σ * (D e).1 := fun e => by simp [L]
  have hline : ∀ e : P, ∀ S : Set ℝ, MapsTo (fun s => v + s • e) S halfPlane →
      HasDerivWithinAt (fun s => edgeLevel top (edgeCoord ψ (v + s • e))) (L e) S 0 :=
    fun e S hS => by
    have hl : HasDerivWithinAt (fun s : ℝ => v + s • e) e S 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).smul_const e).const_add v).hasDerivWithinAt
    exact hL.comp_hasDerivWithinAt_of_eq (0 : ℝ) hl hS (by simp)
  have e1 : L (Canon.planePoint 0 1) = 0 := by
    have h := hasDerivWithinAt_univ.1 (hline (Canon.planePoint 0 1) univ
      fun s _ => by simp [halfPlane, hv])
    refine h.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq
      (.of_forall fun s => edgeLevel_edgeCoord_zero hψ h0 (by simp [hv])))
  refine ⟨e1, lt_of_le_of_ne ?_ fun h => ?_⟩
  · have h := hline (Canon.planePoint 1 0) (Ici 0) fun s hs => by
      simpa [halfPlane, hv] using (hs : (0 : ℝ) ≤ s)
    rw [← hasDerivWithinAt_Ioi_iff_Ici, hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi] at h
    refine ge_of_tendsto h ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    rw [slope_def_field, zero_smul, add_zero, edgeLevel_edgeCoord_zero hψ h0 hv, sub_zero,
      sub_zero]
    refine div_nonneg ?_ (le_of_lt hs)
    obtain ⟨a, b⟩ := (edgeCoord_mem (ψ := ψ) (v + s • Canon.planePoint 1 0)).1
    cases top <;> simp [edgeLevel] <;> linarith
  · refine fderivWithin_fst_ne hψ hmem fun e => ?_
    have he : e = e 0 • Canon.planePoint 1 0 + e 1 • Canon.planePoint 0 1 :=
      plane_ext (by simp) (by simp)
    have : L e = 0 := by rw [he, map_add, map_smul, map_smul, e1, ← h]; simp
    rw [hLe] at this
    exact (mul_eq_zero.1 this).resolve_left hσ

end Canon.QuantumTrace

end
