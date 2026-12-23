import Canon.TangleGeneral.Higher.Proofs.Box.Graph
import Canon.TangleGeneral.Higher.Proofs.Cap.Straight.Progress
import Canon.TangleGeneral.Higher.Proofs.Cap.Straight.Size
import Canon.TangleGeneral.Higher.Proofs.Members.CellMap

/-!
# The graphs of the straightening of a small bowl

A small bowl with paths of frames and a size runs through five stages: a paraboloid over the centre
plane is added to the height, then the bowl is flattened onto the paraboloid, then the planes of
the framing are contracted to the centre, then centre and intervals move to those of the cell, and
at last the size becomes four.  In each stage the members are graphs over the centre planes.

## Main definitions

* `TangleGeneral.Higher.StraightBowl g l`: the data, in the slot selected by `g`.
* `TangleGeneral.Higher.StraightBowl.centreAt`, `sizeAt`, `intervalsAt`: the moved data.
* `TangleGeneral.Higher.StraightBowl.point`, `graph`: the points and the graphs.

## Main results

* `TangleGeneral.Higher.StraightBowl.tangentMap_graph`: their differentials along the planes.
-/

open CategoryTheory Simplicial Opposite Set Filter Function HigherBord HigherTangle
open scoped ContDiff Topology

noncomputable section

namespace TangleGeneral.Higher

variable {k n : ℕ} {K : Fin (k + (n + 1)) → ℕ}

/-- **A small bowl ready to be straightened** onto the cell: frames along its turn, a size, and
the selection of intervals of the cell given by the sides of the centre. -/
structure StraightBowl (g : ∀ i, Fin (K i + 1) →o Fin (capLengths k n i + 1)) (l : ℕ) where
  /-- The family. -/
  tangle : TangSimplex 0 k (n + 1) K l
  /-- Its centres. -/
  centre : ExtSimplex l → Fin (k + (n + 1)) → ℝ
  /-- The paths of frames along the turns at the centres. -/
  frames : (smoothFrameSet k n : SSet.{0}).obj (op ⦋l⦌)
  /-- The size of the paraboloid. -/
  size : ExtSimplex l → ℝ
  /-- The size is smooth. -/
  smooth_size : ExtSimplex.IsSmooth size
  /-- The family is a small bowl framed by the starts of the paths. -/
  isFramedBowl :
    IsFramedBowl tangle.toPBordSimplex centre fun s ↦ frameTurn frames.1 (s, 0)
  /-- The planes of the framing at the centres are those of the paths. -/
  framing_centre : ∀ s hv t, (tangle.framing s).toFun ⟨euclidVectorL _ (centre s), hv⟩ t =
    normalPlaneOf (injective_frameTurn frames.1 (s, t))
  /-- The selection follows the sides of the centres. -/
  side : ∀ i j s, ((g i j : ℕ) = 0 → (tangle.I i).b j s < centre s i) ∧
    ((g i j : ℕ) = 1 → centre s i < (tangle.I i).a j s)
  /-- The size is a size. -/
  isBowlSize : ∀ s,
    IsBowlSize tangle.toPBordSimplex centre (fun s ↦ frameTurn frames.1 (s, 0)) s (size s)

namespace StraightBowl

variable {g : ∀ i, Fin (K i + 1) →o Fin (capLengths k n i + 1)} {l : ℕ} (B : StraightBowl g l)
  (ξ : Progress l)

/-- The frames of the planes at the centres. -/
def frame (s : ExtSimplex l) : (Fin (n + 1) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ) :=
  frameTurn B.frames.1 (s, 0)

/-- The family is a framed small bowl. -/
theorem framed : IsFramedBowl B.tangle.toPBordSimplex B.centre B.frame :=
  B.isFramedBowl

/-- The moved centres. -/
def centreAt (s : ExtSimplex l) : Fin (k + (n + 1)) → ℝ :=
  (1 - ξ.step 3 s) • B.centre s

/-- The moved size. -/
def sizeAt (s : ExtSimplex l) : ℝ :=
  B.size s + ξ.step 4 s * (4 - B.size s)

/-- The moved intervals. -/
def intervalsAt (i : Fin (k + (n + 1))) : IntSimplex (K i) l :=
  blendIntervals (ξ.step 3) (ξ.smooth 3) (ξ.mem_Icc 3) (B.tangle.I i)
    ((standardIntervals (capLengths k n i) l).reindex (g i))

/-- What the bowl adds to the foot. -/
def rest (v : Fin (n + 1) → ℝ) (s : ExtSimplex l) : Fin (k + (n + 1)) → ℝ :=
  footLift B.tangle.toPBordSimplex B.centre B.frame (v, s.1) - B.centre s - B.frame s v

/-- The offset of a point from the plane at the moved centre. -/
def disp (v : Fin (n + 1) → ℝ) (s : ExtSimplex l) : Fin (k + (n + 1)) → ℝ :=
  (1 - ξ.step 1 s) • B.rest v s +
    (ξ.step 0 s * B.sizeAt ξ s * sqLength (B.frame s v)) • lastUnit k n

/-- The point with given coordinates. -/
def point (v : Fin (n + 1) → ℝ) (s : ExtSimplex l) : Fin (k + (n + 1)) → ℝ :=
  B.centreAt ξ s + B.frame s v + B.disp ξ v s

/-- The coordinates which occur: those of feet, and all once the centre moves. -/
def InDom (v : Fin (n + 1) → ℝ) (s : ExtSimplex l) : Prop :=
  (v, s.1) ∈ footRegion B.tangle.toPBordSimplex B.centre B.frame ∨ ξ.step 3 s ≠ 0

/-- The coordinates of a vector from the moved centre. -/
def coord (w : Fin (k + (n + 1)) → ℝ) (s : ExtSimplex l) : Fin (n + 1) → ℝ :=
  leftInverse (B.frame s) (w - B.centreAt ξ s)

/-- The differential of the offset along the plane. -/
def dispSlope (v : Fin (n + 1) → ℝ) (s : ExtSimplex l) :
    (Fin (n + 1) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ) :=
  (1 - ξ.step 1 s) •
      ((fderiv ℝ (footLift B.tangle.toPBordSimplex B.centre B.frame) (v, s.1)).comp
        (ContinuousLinearMap.inl ℝ _ _) - B.frame s) +
    (ξ.step 0 s * B.sizeAt ξ s) •
      (fderiv ℝ (fun w ↦ sqLength (B.frame s w)) v).smulRight (lastUnit k n)

/-- The last unit vector has no coordinates along the planes. -/
theorem leftInverse_lastUnit (s : ExtSimplex l) :
    leftInverse (B.frame s) (lastUnit k n) = 0 := by
  have h : pairing (B.frame s) (lastUnit k n) = 0 := by
    funext j
    have he : B.frame s (Pi.single j 1) (Fin.last (k + n)) = 0 := B.framed.frame_last s _
    simp only [pairing, ContinuousLinearMap.coe_pi', FunLike.coe_sum, Finset.sum_apply,
      FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, Pi.zero_apply]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rcases eq_or_ne i (Fin.last (k + n) : Fin (k + (n + 1))) with rfl | hi
    · rw [he, zero_mul]
    · simp [lastUnit, hi]
  simp [leftInverse, h]

/-- On a moved centre the flattening is over. -/
theorem step_one_of_shift {s : ExtSimplex l} (h : ξ.step 3 s ≠ 0) : ξ.step 1 s = 1 :=
  ξ.eq_one_of_ne_zero (by decide) h

/-- **The offsets have no coordinates along the planes.** -/
theorem leftInverse_disp {v : Fin (n + 1) → ℝ} {s : ExtSimplex l} (h : B.InDom ξ v s) :
    leftInverse (B.frame s) (B.disp ξ v s) = 0 := by
  rw [disp, map_add, map_smul, map_smul, leftInverse_lastUnit, smul_zero, add_zero]
  rcases h with h | h
  · have hv := (B.framed.footLift_mem h).2
    rw [toSimplex_val] at hv
    rw [rest, map_sub, hv, B.framed.leftInverse_frame, sub_self, smul_zero]
  · rw [step_one_of_shift ξ h, sub_self, zero_smul]

/-- The coordinates of a point. -/
theorem coord_point {v : Fin (n + 1) → ℝ} {s : ExtSimplex l} (h : B.InDom ξ v s) :
    B.coord ξ (B.point ξ v s) s = v := by
  rw [coord, point, add_assoc, add_sub_cancel_left, map_add, B.leftInverse_disp ξ h, add_zero,
    B.framed.leftInverse_frame]

/-- The frames at the projected parameters are smooth. -/
theorem contDiff_frame : ContDiff ℝ ∞ fun y ↦ B.frame (toSimplex y) :=
  (contDiff_toSimplex_of_isSmooth B.framed.smooth_frame)

/-- The coordinates along the planes at the projected parameters are smooth. -/
theorem contDiff_leftInverse_frame : ContDiff ℝ ∞ fun y ↦ leftInverse (B.frame (toSimplex y)) :=
  contDiff_iff_contDiffAt.2 fun y ↦ ContDiffAt.comp (g := leftInverse)
    (f := fun y ↦ B.frame (toSimplex y)) y (contDiffAt_leftInverse (B.framed.injective_frame _))
    B.contDiff_frame.contDiffAt

/-- The moved centres at the projected parameters are smooth. -/
theorem contDiff_centreAt : ContDiff ℝ ∞ fun y ↦ B.centreAt ξ (toSimplex y) :=
  (contDiff_const.sub (contDiff_toSimplex_of_isSmooth (ξ.smooth 3))).smul
    (contDiff_pi.2 fun i ↦ (contDiff_toSimplex_of_isSmooth (B.framed.smooth i)))

/-- The moved sizes at the projected parameters are smooth. -/
theorem contDiff_sizeAt : ContDiff ℝ ∞ fun y ↦ B.sizeAt ξ (toSimplex y) :=
  (contDiff_toSimplex_of_isSmooth B.smooth_size).add
    ((contDiff_toSimplex_of_isSmooth (ξ.smooth 4)).mul
      (contDiff_const.sub (contDiff_toSimplex_of_isSmooth B.smooth_size)))

/-- The coordinates which occur are near such ones. -/
theorem isOpen_setOf_inDom :
    IsOpen ({q | B.InDom ξ q.1 (toSimplex q.2)} :
      Set ((Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ))) :=
  ((B.framed.isOpen_footRegion.preimage (continuous_fst.prodMk
    (contDiff_toSimplex.continuous.comp continuous_snd))).union
      (isOpen_ne_fun ((contDiff_toSimplex_of_isSmooth (ξ.smooth 3)).continuous.comp
        continuous_snd) continuous_const) :)

/-- **The points are smooth where the coordinates occur.** -/
theorem contDiffAt_point {q : (Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ)}
    (h : B.InDom ξ q.1 (toSimplex q.2)) :
    ContDiffAt ℝ ∞ (fun q : (Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ) ↦
      B.point ξ q.1 (toSimplex q.2)) q := by
  have hev : ContDiff ℝ ∞ fun q : (Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ) ↦
      B.frame (toSimplex q.2) q.1 := (B.contDiff_frame.comp contDiff_snd).clm_apply contDiff_fst
  have hl : ContDiff ℝ ∞ fun q : (Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ) ↦
      (ξ.step 0 (toSimplex q.2) * B.sizeAt ξ (toSimplex q.2) *
        sqLength (B.frame (toSimplex q.2) q.1)) • lastUnit k n :=
    ((((contDiff_toSimplex_of_isSmooth (ξ.smooth 0)).comp contDiff_snd).mul
      ((B.contDiff_sizeAt ξ).comp contDiff_snd)).mul (contDiff_sqLength.comp hev)).smul
        contDiff_const
  have hbase := ((B.contDiff_centreAt ξ).comp contDiff_snd).add hev
  have hr : ContDiffAt ℝ ∞ (fun q : (Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ) ↦
      (1 - ξ.step 1 (toSimplex q.2)) • B.rest q.1 (toSimplex q.2)) q := by
    rcases h with h | h
    · have hP : ContDiff ℝ ∞ fun q : (Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ) ↦
          (q.1, (toSimplex q.2).1) := contDiff_fst.prodMk (contDiff_toSimplex.comp contDiff_snd)
      refine ((contDiff_const.sub ((contDiff_toSimplex_of_isSmooth (ξ.smooth 1)).comp contDiff_snd))
        ).contDiffAt.smul (((ContDiffAt.comp (g := footLift B.tangle.toPBordSimplex B.centre
          B.frame) q ((B.framed.eventually_mem_and_contDiffAt h).2) hP.contDiffAt).sub ?_).sub
            hev.contDiffAt)
      exact ((contDiff_pi.2 fun i ↦ (contDiff_toSimplex_of_isSmooth (B.framed.smooth i))).comp
        contDiff_snd).contDiffAt
    · refine (contDiff_const (c := (0 : Fin (k + (n + 1)) → ℝ))).contDiffAt.congr_of_eventuallyEq ?_
      filter_upwards [((contDiff_toSimplex_of_isSmooth (ξ.smooth 3)).continuous.comp
        continuous_snd).continuousAt.eventually_ne h] with b hb
      rw [step_one_of_shift ξ hb, sub_self, zero_smul]
  exact hbase.contDiffAt.add (hr.add hl.contDiffAt)

/-- **The graphs** over the planes at the centres. -/
def graph : Graph k (n + 1) l where
  u y := leftInverse (B.frame (toSimplex y))
  sheet q := B.point ξ (q.1 - leftInverse (B.frame (toSimplex q.2)) (B.centreAt ξ (toSimplex q.2)))
    (toSimplex q.2)
  dom := {q | B.InDom ξ
    (q.1 - leftInverse (B.frame (toSimplex q.2)) (B.centreAt ξ (toSimplex q.2))) (toSimplex q.2)}
  smooth_u := B.contDiff_leftInverse_frame
  isOpen_dom := (B.isOpen_setOf_inDom ξ).preimage ((continuous_fst.sub
    ((B.contDiff_leftInverse_frame.continuous.comp continuous_snd).clm_apply
      ((B.contDiff_centreAt ξ).continuous.comp continuous_snd))).prodMk continuous_snd)
  smooth_sheet q hq := (ContDiffAt.comp
    (g := fun p : (Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ) ↦ B.point ξ p.1 (toSimplex p.2))
    (f := fun q : (Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ) ↦
      (q.1 - leftInverse (B.frame (toSimplex q.2)) (B.centreAt ξ (toSimplex q.2)), q.2))
    q (B.contDiffAt_point ξ hq) ((contDiff_fst.sub ((B.contDiff_leftInverse_frame.comp
      contDiff_snd).clm_apply ((B.contDiff_centreAt ξ).comp contDiff_snd))).prodMk
        contDiff_snd).contDiffAt).contDiffWithinAt
  pairing q hq := by
    have h := B.coord_point ξ hq
    rw [coord, map_sub] at h
    exact sub_left_inj.1 h

/-- The coordinates of a position are those from the moved centre. -/
theorem param_sub_eq_coord (w : Fin (k + (n + 1)) → ℝ) (s : ExtSimplex l) :
    ((B.graph ξ).param (w, s.1)).1 - leftInverse (B.frame s) (B.centreAt ξ s) =
      B.coord ξ w s := by
  simp [Graph.param, graph, coord]

/-- **The positions on a graph** are the points of coordinates which occur. -/
theorem mem_carrier_iff (w : Fin (k + (n + 1)) → ℝ) (s : ExtSimplex l) :
    (w, s.1) ∈ (B.graph ξ).carrier ↔
      B.InDom ξ (B.coord ξ w s) s ∧ w = B.point ξ (B.coord ξ w s) s := by
  rw [← B.param_sub_eq_coord ξ w s]
  simp only [Graph.carrier, Graph.param, graph, mem_ofPred_eq, toSimplex_val]

/-- The offsets are differentiable along the planes, by their slopes. -/
theorem hasFDerivAt_disp {v : Fin (n + 1) → ℝ} {s : ExtSimplex l} (h : B.InDom ξ v s) :
    HasFDerivAt (fun w ↦ B.disp ξ w s) (B.dispSlope ξ v s) v := by
  have hl : HasFDerivAt (fun w ↦
      (ξ.step 0 s * B.sizeAt ξ s * sqLength (B.frame s w)) • lastUnit k n)
      ((ξ.step 0 s * B.sizeAt ξ s) •
        (fderiv ℝ (fun w ↦ sqLength (B.frame s w)) v).smulRight (lastUnit k n)) v := by
    refine (((((contDiff_sqLength.comp (B.frame s).contDiff).differentiable (by simp)) v
      ).hasFDerivAt.const_mul (ξ.step 0 s * B.sizeAt ξ s)).smul_const
        (lastUnit k n)).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun w ↦ ?_
    simp [smul_smul, Function.comp_def]
  refine HasFDerivAt.add ?_ hl
  by_cases hr : ξ.step 1 s = 1
  · simp only [hr, sub_self, zero_smul]
    exact hasFDerivAt_const _ _
  have hf := h.resolve_right fun h' ↦ hr (step_one_of_shift ξ h')
  have hp : HasFDerivAt (fun w : Fin (n + 1) → ℝ ↦ (w, s.1))
      (ContinuousLinearMap.inl ℝ (Fin (n + 1) → ℝ) (Fin (l + 1) → ℝ)) v :=
    (hasFDerivAt_id v).prodMk (hasFDerivAt_const s.1 v)
  exact (((HasFDerivAt.comp (g := footLift B.tangle.toPBordSimplex B.centre B.frame) v
    ((B.framed.eventually_mem_and_contDiffAt hf).2.differentiableAt (by simp)).hasFDerivAt
      hp).sub_const (B.centre s)).sub (B.frame s).hasFDerivAt).const_smul (1 - ξ.step 1 s)

/-- **The differentials of the graphs along the planes.** -/
theorem tangentMap_graph {w : Fin (k + (n + 1)) → ℝ} {s : ExtSimplex l}
    (h : B.InDom ξ (B.coord ξ w s) s) :
    (B.graph ξ).tangentMap ((B.graph ξ).param (w, s.1)) =
      B.frame s + B.dispSlope ξ (B.coord ξ w s) s := by
  have hq : (B.graph ξ).param (w, s.1) ∈ (B.graph ξ).dom := by
    show B.InDom ξ (((B.graph ξ).param (w, s.1)).1 -
      leftInverse (B.frame (toSimplex s.1)) (B.centreAt ξ (toSimplex s.1))) (toSimplex s.1)
    rw [toSimplex_val, B.param_sub_eq_coord]
    exact h
  set τ := ((B.graph ξ).param (w, s.1)).1
  have h₁ : HasFDerivAt (fun τ' ↦ (B.graph ξ).sheet (τ', s.1))
      ((B.graph ξ).tangentMap ((B.graph ξ).param (w, s.1))) τ :=
    HasFDerivAt.comp (g := (B.graph ξ).sheet) τ
      (((B.graph ξ).differentiableAt_sheet hq).hasFDerivAt :
        HasFDerivAt _ (fderiv ℝ (B.graph ξ).sheet ((B.graph ξ).param (w, s.1))) (τ, s.1))
      ((hasFDerivAt_id τ).prodMk (hasFDerivAt_const s.1 τ))
  have hv : τ - leftInverse (B.frame s) (B.centreAt ξ s) = B.coord ξ w s :=
    B.param_sub_eq_coord ξ w s
  have h₂ : HasFDerivAt (fun τ' ↦ B.centreAt ξ s +
        B.frame s (τ' - leftInverse (B.frame s) (B.centreAt ξ s)) +
          B.disp ξ (τ' - leftInverse (B.frame s) (B.centreAt ξ s)) s)
      (B.frame s + B.dispSlope ξ (B.coord ξ w s) s) τ := by
    have hs : HasFDerivAt (fun τ' ↦ τ' - leftInverse (B.frame s) (B.centreAt ξ s))
        (ContinuousLinearMap.id ℝ (Fin (n + 1) → ℝ)) τ := (hasFDerivAt_id τ).sub_const _
    have hd : HasFDerivAt (fun v ↦ B.disp ξ v s) (B.dispSlope ξ (B.coord ξ w s) s)
        (τ - leftInverse (B.frame s) (B.centreAt ξ s)) := by
      rw [hv]
      exact B.hasFDerivAt_disp ξ h
    exact ((((B.frame s).hasFDerivAt.comp τ hs).const_add _).add
      (HasFDerivAt.comp (g := fun v ↦ B.disp ξ v s) τ hd hs)).congr_fderiv rfl
  refine h₁.unique ?_
  simpa only [graph, point, toSimplex_val] using h₂

end StraightBowl

end TangleGeneral.Higher
