import Canon.TangleGeneral.Higher.Proofs.Cap.Straight.Ends

/-!
# Straightenings commute with maps of vertices

When the data of one small bowl are those of another over a map of vertices, so are their
straightenings, at the pulled back progresses.

## Main results

* `TangleGeneral.Higher.StraightBowl.straighten_spatial`: naturality in the simplex.
-/

open Set Filter Function HigherBord HigherTangle Module
open TangleGeneral.Continuous (Plane)
open scoped ContDiff Topology

noncomputable section

namespace TangleGeneral.Higher

variable {k n : ℕ}

/-- The pushed planes of equal maps and planes are equal. -/
theorem pushPlane_congr_eq
    {T T' : EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + n)) →L[ℝ] EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + n))}
    {P P' : Plane k n} (hT : ∀ v, P.1 v = 0 → T v = 0 → v = 0)
    (hT' : ∀ v, P'.1 v = 0 → T' v = 0 → v = 0) (e : T = T') (eP : P = P') :
    pushPlane T P hT = pushPlane T' P' hT' := by
  subst e eP
  rfl

namespace StraightBowl

variable {K : Fin (k + (n + 1)) → ℕ} {g : ∀ i, Fin (K i + 1) →o Fin (capLengths k n i + 1)}
  {l m : ℕ} {B : StraightBowl g l} {B' : StraightBowl g m} {f : Fin (m + 1) → Fin (l + 1)}

/-- The data of `B'` are those of `B` over the map of vertices. -/
structure IsPullback (B : StraightBowl g l) (B' : StraightBowl g m)
    (f : Fin (m + 1) → Fin (l + 1)) : Prop where
  /-- The family is pulled back. -/
  tangle_eq : B'.tangle = B.tangle.spatial f
  /-- So are the centres. -/
  centre_eq : ∀ s, B'.centre s = B.centre (ExtSimplex.map f s)
  /-- So are the frames along the turns. -/
  frames_eq : ∀ s t, frameTurn B'.frames.1 (s, t) = frameTurn B.frames.1 (ExtSimplex.map f s, t)
  /-- So is the size. -/
  size_eq : ∀ s, B'.size s = B.size (ExtSimplex.map f s)

variable (h : IsPullback B B' f) (ξ : Progress l)
include h

/-- The frames at the centres are pulled back. -/
theorem IsPullback.frame_eq (s : ExtSimplex m) :
    B'.frame s = B.frame (ExtSimplex.map f s) :=
  h.frames_eq s 0

/-- The coordinates of feet are pulled back. -/
theorem IsPullback.mem_footRegion_iff (v : Fin (n + 1) → ℝ) (s : ExtSimplex m) :
    (v, s.1) ∈ footRegion B'.tangle.toPBordSimplex B'.centre B'.frame ↔
      (v, (ExtSimplex.map f s).1) ∈ footRegion B.tangle.toPBordSimplex B.centre B.frame := by
  rw [h.tangle_eq, funext h.centre_eq, funext h.frame_eq]
  exact mem_footRegion_spatial f v s

/-- So are the lifts. -/
theorem IsPullback.footLift_eq (v : Fin (n + 1) → ℝ) (s : ExtSimplex m) :
    footLift B'.tangle.toPBordSimplex B'.centre B'.frame (v, s.1) =
      footLift B.tangle.toPBordSimplex B.centre B.frame (v, (ExtSimplex.map f s).1) := by
  by_cases hv : (v, s.1) ∈ footRegion B'.tangle.toPBordSimplex B'.centre B'.frame
  · obtain ⟨x, hx, hxs, hxf⟩ := hv
    rw [B'.framed.footLift_eq hx hxs hxf]
    rw [toSimplex_val] at hxs
    subst hxs
    have hx' : Total.map f x ∈ B.tangle.M := by
      rw [h.tangle_eq] at hx
      exact hx
    exact (B.framed.footLift_eq hx' (toSimplex_val _).symm (by
      rw [← hxf, planeFoot, planeFoot, h.frame_eq, h.centre_eq]
      rfl)).symm
  · rw [footLift, dif_neg hv, footLift, dif_neg fun h' ↦ hv ((h.mem_footRegion_iff v s).2 h'),
      toSimplex_val, toSimplex_val, h.centre_eq]

/-- The moved centres are pulled back. -/
theorem IsPullback.centreAt_eq (s : ExtSimplex m) :
    B'.centreAt (ξ.spatial f) s = B.centreAt ξ (ExtSimplex.map f s) := by
  simp [centreAt, Progress.spatial, h.centre_eq]

/-- So are the moved sizes. -/
theorem IsPullback.sizeAt_eq (s : ExtSimplex m) :
    B'.sizeAt (ξ.spatial f) s = B.sizeAt ξ (ExtSimplex.map f s) := by
  simp [sizeAt, Progress.spatial, h.size_eq]

/-- So are the moved intervals. -/
theorem IsPullback.intervalsAt_eq :
    B'.intervalsAt (ξ.spatial f) = fun i ↦ (B.intervalsAt ξ i).spatial f := by
  funext i
  refine IntSimplex.ext (funext fun j ↦ funext fun s ↦ ?_) (funext fun j ↦ funext fun s ↦ ?_) <;>
  · simp only [intervalsAt, blendIntervals, Progress.spatial, h.tangle_eq, IntSimplex.spatial_a,
      IntSimplex.spatial_b, IntSimplex.reindex_a, IntSimplex.reindex_b, standardIntervals]
    rfl

/-- So are the points. -/
theorem IsPullback.point_eq (v : Fin (n + 1) → ℝ) (s : ExtSimplex m) :
    B'.point (ξ.spatial f) v s = B.point ξ v (ExtSimplex.map f s) := by
  simp only [point, disp, rest, h.centreAt_eq, h.sizeAt_eq, h.footLift_eq, h.frame_eq, h.centre_eq]
  rfl

/-- So are the coordinates from the moved centres. -/
theorem IsPullback.coord_eq (w : Fin (k + (n + 1)) → ℝ) (s : ExtSimplex m) :
    B'.coord (ξ.spatial f) w s = B.coord ξ w (ExtSimplex.map f s) := by
  simp [coord, h.centreAt_eq, h.frame_eq]

/-- So are the differentials of the lifts along the planes. -/
theorem IsPullback.fderiv_footLift_eq {v : Fin (n + 1) → ℝ} {s : ExtSimplex m}
    (hv : (v, s.1) ∈ footRegion B'.tangle.toPBordSimplex B'.centre B'.frame) :
    (fderiv ℝ (footLift B'.tangle.toPBordSimplex B'.centre B'.frame) (v, s.1)).comp
        (ContinuousLinearMap.inl ℝ _ _) =
      (fderiv ℝ (footLift B.tangle.toPBordSimplex B.centre B.frame)
        (v, (ExtSimplex.map f s).1)).comp (ContinuousLinearMap.inl ℝ _ _) := by
  have h₁ : HasFDerivAt (fun w ↦ footLift B'.tangle.toPBordSimplex B'.centre B'.frame (w, s.1))
      ((fderiv ℝ (footLift B'.tangle.toPBordSimplex B'.centre B'.frame) (v, s.1)).comp
        (ContinuousLinearMap.inl ℝ _ _)) v :=
    HasFDerivAt.comp (g := footLift B'.tangle.toPBordSimplex B'.centre B'.frame) v
      ((B'.framed.eventually_mem_and_contDiffAt hv).2.differentiableAt (by simp)).hasFDerivAt
      ((hasFDerivAt_id v).prodMk (hasFDerivAt_const s.1 v))
  simp only [h.footLift_eq] at h₁
  exact h₁.unique (HasFDerivAt.comp (g := footLift B.tangle.toPBordSimplex B.centre B.frame) v
    ((B.framed.eventually_mem_and_contDiffAt ((h.mem_footRegion_iff v s).1 hv)).2.differentiableAt
      (by simp)).hasFDerivAt
    ((hasFDerivAt_id v).prodMk (hasFDerivAt_const (ExtSimplex.map f s).1 v)))

/-- So are the shears. -/
theorem IsPullback.shift_eq {v : Fin (n + 1) → ℝ} {s : ExtSimplex m}
    (hv : B'.InDom (ξ.spatial f) v s) :
    B'.shift (ξ.spatial f) v s = B.shift ξ v (ExtSimplex.map f s) := by
  have hd : B'.dispSlope (ξ.spatial f) v s = B.dispSlope ξ v (ExtSimplex.map f s) := by
    simp only [dispSlope, h.sizeAt_eq, h.frame_eq]
    rcases hv with hv | hv
    · rw [h.fderiv_footLift_eq hv]
      rfl
    · have e := step_one_of_shift _ hv
      simp only [Progress.spatial] at e ⊢
      rw [e, sub_self]
      simp
  simp only [shift, hd, h.frame_eq]

/-- **Straightenings commute with maps of vertices.** -/
theorem straighten_spatial :
    (B.straighten ξ).spatial f = B'.straighten (ξ.spatial f) := by
  have hI := h.intervalsAt_eq ξ
  have hdom : ∀ v s, B'.InDom (ξ.spatial f) v s ↔ B.InDom ξ v (ExtSimplex.map f s) := fun v s ↦
    or_congr (h.mem_footRegion_iff v s) Iff.rfl
  have hM : ((B.straighten ξ).spatial f).M =
      (B'.graph (ξ.spatial f)).carrierIn (B'.intervalsAt (ξ.spatial f)) := Set.ext fun x ↦ by
    show Total.map f x ∈ (B.graph ξ).carrierIn (B.intervalsAt ξ) ↔ _
    rw [B.mem_carrierIn_iff, B'.mem_carrierIn_iff, hI, hdom, h.point_eq, h.coord_eq]
    rfl
  refine TangSimplex.ext_framing (PBordSimplex.ext hI.symm hM) fun s w hw hw' t ↦ ?_
  let p : (B.graph ξ).Points (B.intervalsAt ξ) := ⟨(w, ExtSimplex.map f s), hw⟩
  let p' : (B'.graph (ξ.spatial f)).Points (B'.intervalsAt (ξ.spatial f)) := ⟨(w, s), hw'⟩
  show B.planeAt ξ p t = B'.planeAt (ξ.spatial f) p' t
  have hv : B'.coordsOf (ξ.spatial f) p' = B.coordsOf ξ p := h.coord_eq ξ _ s
  have hd : B'.InDom (ξ.spatial f) (B.coordsOf ξ p) s := hv ▸ (B'.coordsOf_spec _ p').1
  refine pushPlane_congr_eq _ _ ?_ ?_
  · show _ = 1 + (1 - (t : ℝ)) • B'.shift (ξ.spatial f) (B'.coordsOf _ p') s
    rw [hv, h.shift_eq ξ hd]
  · have key : ∀ v' h', v' = (1 - ξ.step 2 (ExtSimplex.map f s)) • B.coordsOf ξ p →
        B.oldPlane _ _ (B.contract_mem_footRegion ξ p) t = B'.oldPlane v' s h' t := by
      rintro v' h' rfl
      refine pushPlane_congr_eq _ _ ?_ ?_
      · show _ = 1 + (-(1 - (t : ℝ))) •
          B'.shift ((Progress.upTo l 0).spatial f) _ s
        rw [h.shift_eq (Progress.upTo l 0) (Or.inl h')]
      · have hm : euclidVectorL _ (footLift B'.tangle.toPBordSimplex B'.centre B'.frame
            ((1 - ξ.step 2 (ExtSimplex.map f s)) • B.coordsOf ξ p, s.1)) ∈
              fibre B'.tangle.M s := (B'.footPoint _ s h').2
        show (B.tangle.framing (ExtSimplex.map f s)).toFun _ t = (B'.tangle.framing s).toFun _ t
        refine Eq.trans ?_ (TangSimplex.framing_congr_simplex h.tangle_eq.symm s _ ?_ _ t)
        swap
        · exact (congrArg (fun T : TangSimplex 0 k (n + 1) K m ↦ euclidVectorL _ (footLift
            B'.tangle.toPBordSimplex B'.centre B'.frame
              ((1 - ξ.step 2 (ExtSimplex.map f s)) • B.coordsOf ξ p, s.1)) ∈ fibre T.M s)
                h.tangle_eq).mp hm
        refine B.tangle.framing_congr_point _ ?_ _ _ t
        show euclidVectorL _ _ = euclidVectorL _ _
        rw [h.footLift_eq]
    exact key _ _ (by rw [hv]; rfl)

end StraightBowl

end TangleGeneral.Higher
