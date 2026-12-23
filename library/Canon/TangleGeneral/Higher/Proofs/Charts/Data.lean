import Canon.CobordismGeneral.Generation.Proofs.Classes.Disjoint
import Canon.TangleGeneral.Higher.Proofs.Charts.Basic
import Canon.TangleGeneral.Higher.Proofs.Classes.Basic

/-!
# The data at a horizontal point read in a chart

In a chart of a family of tangles of dimension `n + 1` a frame of a vertical space gives a frame
chart of the member, whose Hessian is the differential of the slope of the height.  So allowed data
at a horizontal point are read in every chart; data with a nondegenerate Hessian, as those of Morse
points, make the point persist as a smooth section over the parameter.

## Main definitions

* `TangleGeneral.Higher.framePoint k n`, `frameCoord q v`, `frameChartAt x q g v`.

## Main results

* `TangleGeneral.Higher.IsSheetChart.isFrameChart`: the chart of a frame.
* `TangleGeneral.Higher.IsSheetChart.hessian_frameChartAt`: its Hessian.
* `TangleGeneral.Higher.IsSheetChart.exists_horizontalSection_of_data`: persistence from data.
-/

open Set Filter Metric HigherBord CobordismGeneral
open TangleGeneral.FramedFunctions (HasDataAt IsFrameIn)
open scoped ContDiff Topology

noncomputable section

namespace CobordismGeneral.CriticalData

variable {m i : ℕ} {J : CriticalData m}

/-- The Hessian of a Morse point is nondegenerate. -/
theorem IsMorse.exists_hessian_ne_zero (hJ : J.IsRegular) (h : J.IsMorse i) {u : Fin m → ℝ}
    (hu : u ≠ 0) : ∃ w, J.hessian u w ≠ 0 := by
  obtain ⟨_, P, hP, hpos, -⟩ := h
  by_contra! h0
  have hPu : P u = 0 := by
    by_contra hne
    have h1 := h0 (P u)
    have h2 : J.hessian (u - P u) (P u) = 0 := (hP.orth u u).2
    have h3 := hP.neg u hne
    simp only [hJ.hessian_eq, sub_dotProduct] at h1 h2 h3
    linarith
  exact (hpos u hPu hu).ne' (h0 u)

end CobordismGeneral.CriticalData

namespace TangleGeneral.Higher

variable {k n l : ℕ} {K : Fin (k + (n + 1)) → ℕ} {G : Type*} [NormedAddCommGroup G]
  [NormedSpace ℝ G]

/-- A position as a vector with `k` coordinates of space. -/
def framePoint (k n : ℕ) :
    (Fin 0 → ℝ) × (Fin (k + (n + 1)) → ℝ) →L[ℝ] Canon.Bordism.Ambient (n + 1) :=
  (Canon.Bordism.prependTimesEquiv k (n + 1)).toContinuousLinearMap.comp
    ((ContinuousLinearMap.inr ℝ (ℕ → ℝ) (Fin (k + (n + 1)) → ℝ)).comp
      (ContinuousLinearMap.snd ℝ (Fin 0 → ℝ) (Fin (k + (n + 1)) → ℝ)))

/-- The position of a vector with `k` coordinates of space gives it back. -/
theorem framePoint_coordVector {v : Canon.Bordism.Ambient (n + 1)}
    (hv : ∀ j, k ≤ j → v.1 j = 0) : framePoint k n (0, coordVector v) = v := by
  let P := Canon.Bordism.prependTimesEquiv k (n + 1)
  obtain ⟨p, rfl⟩ := P.surjective v
  have hp : p.1 = 0 := funext fun j ↦ by
    have h := hv (j + k) (Nat.le_add_left k j)
    rw [Canon.Bordism.prependTimesEquiv_fst, dif_neg (by omega), Nat.add_sub_cancel] at h
    exact h
  show P (0, (P.symm (P p)).2) = P p
  rw [P.symm_apply_apply, ← hp]

/-- The values of the projection on the combinations of a frame. -/
def frameCoord (q : (Fin 0 → ℝ) × (Fin (k + (n + 1)) → ℝ) →L[ℝ] G)
    (v : Fin (n + 1) → Canon.Bordism.Ambient (n + 1)) : (Fin (n + 1) → ℝ) →L[ℝ] G :=
  ∑ i, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) ↦ ℝ) i).smulRight
    (q (0, coordVector (v i)))

/-- The coordinates in a frame are a linear combination of the images of its vectors. -/
theorem frameCoord_apply (q : (Fin 0 → ℝ) × (Fin (k + (n + 1)) → ℝ) →L[ℝ] G)
    (v : Fin (n + 1) → Canon.Bordism.Ambient (n + 1)) (u : Fin (n + 1) → ℝ) :
    frameCoord q v u = ∑ i, u i • q (0, coordVector (v i)) := by
  simp [frameCoord]

/-- The graph of a chart read in the coordinates of a frame at the point. -/
def frameChartAt (x : Total 0 (k + (n + 1)) l)
    (q : (Fin 0 → ℝ) × (Fin (k + (n + 1)) → ℝ) →L[ℝ] G)
    (g : G × (Fin (l + 1) → ℝ) → (Fin 0 → ℝ) × (Fin (k + (n + 1)) → ℝ))
    (v : Fin (n + 1) → Canon.Bordism.Ambient (n + 1)) (ξ : Fin (n + 1) → ℝ) :
    Canon.Bordism.Ambient (n + 1) :=
  framePoint k n (g (q (x.1, x.2.1) + frameCoord q v ξ, x.2.2.1))

/-- The last time of a position is its last coordinate. -/
theorem framePoint_last (p : (Fin 0 → ℝ) × (Fin (k + (n + 1)) → ℝ)) :
    (framePoint k n p).2 (Fin.last n) = p.2 (Fin.natAdd k (Fin.last n)) := by
  simp [framePoint, Canon.Bordism.prependTimesEquiv]

namespace IsSheetChart

variable {σ : PBordSimplex 0 (n + 1) (k + (n + 1)) K l} {x : Total 0 (k + (n + 1)) l}
  {q : (Fin 0 → ℝ) × (Fin (k + (n + 1)) → ℝ) →L[ℝ] G}
  {g : G × (Fin (l + 1) → ℝ) → (Fin 0 → ℝ) × (Fin (k + (n + 1)) → ℝ)} {δ ε : ℝ}
  (h : IsSheetChart σ.M x q g δ ε) {v : Fin (n + 1) → Canon.Bordism.Ambient (n + 1)}
  {U : Set (Canon.Bordism.Ambient (k + (n + 1)))}
include h

/-- The differential of the graph gives back the vectors of a frame of the vertical space. -/
theorem velocity_coordVector (hG : Module.finrank ℝ G = n + 1)
    (hvert : ∀ i, ((0 : Fin 0 → ℝ), coordVector (v i)) ∈ verticalSpace σ.M x) (i : Fin (n + 1)) :
    chartVelocity g (q (x.1, x.2.1), x.2.2.1) (q (0, coordVector (v i))) =
      (0, coordVector (v i)) := by
  have hb := mem_ball_self (x := ((q (x.1, x.2.1), x.2.2.1) : G × (Fin (l + 1) → ℝ))) h.pos
  have hrange := h.verticalSpace_eq_range hG (s := x.2.2) hb
  have hx' : ((g (q (x.1, x.2.1), x.2.2.1)).1, (g (q (x.1, x.2.1), x.2.2.1)).2, x.2.2) = x := by
    rw [h.apply_centre]
  rw [hx'] at hrange
  obtain ⟨w, hw⟩ := hrange ▸ hvert i
  change chartVelocity g (q (x.1, x.2.1), x.2.2.1) w = _ at hw
  rw [← hw, h.proj_velocity hb w]

/-- The frame is read injectively in the chart. -/
theorem injective_frameCoord [FiniteDimensional ℝ G] (hG : Module.finrank ℝ G = n + 1)
    (hv : IsFrameIn k v) (hvert : ∀ i, ((0 : Fin 0 → ℝ), coordVector (v i)) ∈ verticalSpace σ.M x) :
    Function.Injective (frameCoord q v) := by
  refine (injective_iff_map_eq_zero _).2 fun u hu ↦ ?_
  have h0 := congrArg (fun w ↦ framePoint k n (chartVelocity g (q (x.1, x.2.1), x.2.2.1) w)) hu
  simp only [frameCoord_apply, map_sum, map_smul, h.velocity_coordVector hG hvert,
    framePoint_coordVector (hv.2 _), map_zero] at h0
  exact funext (Fintype.linearIndependent_iff.1 hv.1 u h0)

/-- **A frame of the vertical space has a chart** in every chart of the family. -/
theorem isFrameChart [FiniteDimensional ℝ G] (hG : Module.finrank ℝ G = n + 1)
    (hU : ∀ y, ((0 : Fin 0 → ℝ), y, x.2.2) ∈ σ.M → ((0 : ℕ → ℝ), y) ∈ U)
    (hv : IsFrameIn k v) (hvert : ∀ i, ((0 : Fin 0 → ℝ), coordVector (v i)) ∈ verticalSpace σ.M x) :
    IsFrameChart (Canon.Bordism.prependTimesEquiv k (n + 1) '' U)
      (Canon.Bordism.prependTimesEquiv k (n + 1) (0, x.2.1)) v (frameChartAt x q g v) := by
  let γ : (Fin (n + 1) → ℝ) → (Fin 0 → ℝ) × (Fin (k + (n + 1)) → ℝ) := fun ξ ↦
    g (q (x.1, x.2.1) + frameCoord q v ξ, x.2.2.1)
  have hb := mem_ball_self (x := ((q (x.1, x.2.1), x.2.2.1) : G × (Fin (l + 1) → ℝ))) h.pos
  have hg : HasFDerivAt g (fderiv ℝ g (q (x.1, x.2.1), x.2.2.1))
      (q (x.1, x.2.1) + frameCoord q v 0, x.2.2.1) := by
    simpa using (h.differentiableAt hb).hasFDerivAt
  have hd : HasFDerivAt γ ((chartVelocity g (q (x.1, x.2.1), x.2.2.1)).comp (frameCoord q v)) 0 :=
    (hg.comp 0 (((frameCoord q v).hasFDerivAt.const_add _).prodMk
      (hasFDerivAt_const x.2.2.1 (0 : Fin (n + 1) → ℝ)))).congr_fderiv
        (ContinuousLinearMap.ext fun u ↦ rfl)
  have hin : ContDiff ℝ ∞ fun ξ ↦ (q (x.1, x.2.1) + frameCoord q v ξ, x.2.2.1) :=
    (contDiff_const.add (frameCoord q v).contDiff).prodMk contDiff_const
  have hdom : ball (q (x.1, x.2.1), x.2.2.1) ε ∈
      𝓝 ((q (x.1, x.2.1) + frameCoord q v 0, x.2.2.1) : G × (Fin (l + 1) → ℝ)) := by
    simpa using ball_mem_nhds _ h.pos
  have hc : ContDiffAt ℝ ∞ γ 0 := (h.contDiffOn.contDiffAt hdom).comp 0 hin.contDiffAt
  have hcomb : ∀ u, framePoint k n (chartVelocity g (q (x.1, x.2.1), x.2.2.1)
      (frameCoord q v u)) = ∑ i, u i • v i := fun u ↦ by
    simp only [frameCoord_apply, map_sum, map_smul, h.velocity_coordVector hG hvert,
      framePoint_coordVector (hv.2 _)]
  let T : (Fin 0 → ℝ) × (Fin (k + (n + 1)) → ℝ) →L[ℝ] Fin (n + 1) → ℝ :=
    (ContinuousLinearMap.snd ℝ (ℕ → ℝ) (Fin (n + 1) → ℝ)).comp (framePoint k n)
  let S : ℕ → ((Fin 0 → ℝ) × (Fin (k + (n + 1)) → ℝ) →L[ℝ] ℝ) := fun j ↦
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ℕ ↦ ℝ) j).comp
      (ContinuousLinearMap.fst ℝ (ℕ → ℝ) (Fin (n + 1) → ℝ))).comp (framePoint k n)
  refine ⟨?_, ?_, fun j ↦ (S j).contDiff.contDiffAt.comp 0 hc, T.contDiff.contDiffAt.comp 0 hc,
    fun j w ↦ ?_, fun w ↦ ?_⟩
  · simp [frameChartAt, h.apply_centre, framePoint]
  · filter_upwards [hin.continuous.continuousAt.preimage_mem_nhds hdom] with ξ hξ
    refine mem_image_of_mem _ (hU _ ?_)
    have hm := h.apply_mem _ x.2.2 hξ
    rwa [show (g (q (x.1, x.2.1) + frameCoord q v ξ, x.2.2.1)).1 = 0 from
      Subsingleton.elim _ _] at hm
  · refine (DFunLike.congr_fun (((S j).hasFDerivAt.comp 0 hd).fderiv) w).trans ?_
    simp [S, hcomb]
  · refine (DFunLike.congr_fun ((T.hasFDerivAt.comp 0 hd).fderiv) w).trans ?_
    simp [T, hcomb]

omit h in
/-- Near the point the height in the chart of a frame is the height on the graph. -/
theorem last_frameChartAt (ξ : Fin (n + 1) → ℝ) :
    (frameChartAt x q g v ξ).2 (Fin.last n) =
      (g (q (x.1, x.2.1) + frameCoord q v ξ, x.2.2.1)).2 (Fin.natAdd k (Fin.last n)) :=
  framePoint_last _

/-- In the chart of a frame the differential of the height is the slope. -/
theorem fderiv_frameChartAt :
    ∀ᶠ ξ in 𝓝 0, fderiv ℝ (fun η ↦ (frameChartAt x q g v η).2 (Fin.last n)) ξ =
      (chartSlope g (Fin.natAdd k (Fin.last n))
        (q (x.1, x.2.1) + frameCoord q v ξ, x.2.2.1)).comp (frameCoord q v) := by
  have hc : Continuous fun ξ ↦ (q (x.1, x.2.1) + frameCoord q v ξ, x.2.2.1) :=
    (continuous_const.add (frameCoord q v).continuous).prodMk continuous_const
  filter_upwards [hc.continuousAt.preimage_mem_nhds (show ball (q (x.1, x.2.1), x.2.2.1) ε ∈ _ by
    simpa using ball_mem_nhds _ h.pos)] with ξ hξ
  simp only [last_frameChartAt]
  exact ((((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (k + (n + 1)) ↦ ℝ)
    (Fin.natAdd k (Fin.last n))).comp (ContinuousLinearMap.snd ℝ (Fin 0 → ℝ)
      (Fin (k + (n + 1)) → ℝ))).hasFDerivAt).comp ξ ((h.differentiableAt hξ).hasFDerivAt.comp ξ
    (((frameCoord q v).hasFDerivAt.const_add _).prodMk (hasFDerivAt_const _ _)))).fderiv.trans
      (ContinuousLinearMap.ext fun u ↦ rfl)

/-- At a horizontal point the height is critical in the chart of a frame. -/
theorem fderiv_frameChartAt_zero
    (h0 : chartSlope g (Fin.natAdd k (Fin.last n)) (q (x.1, x.2.1), x.2.2.1) = 0) :
    fderiv ℝ (fun η ↦ (frameChartAt x q g v η).2 (Fin.last n)) 0 = 0 := by
  rw [h.fderiv_frameChartAt.self_of_nhds, map_zero, add_zero, h0, ContinuousLinearMap.zero_comp]

/-- **The Hessian in the chart of a frame** is the differential of the slope. -/
theorem hessian_frameChartAt {L : Type} (a : L) (u w : Fin (n + 1) → ℝ) :
    (criticalData (frameChartAt x q g v) a).hessian u w =
      fderiv ℝ (chartSlope g (Fin.natAdd k (Fin.last n))) (q (x.1, x.2.1), x.2.2.1)
        (frameCoord q v u, 0) (frameCoord q v w) := by
  show fderiv ℝ (fun ξ ↦ fderiv ℝ (fun η ↦ (frameChartAt x q g v η).2 (Fin.last n)) ξ w) 0 u = _
  rw [EventuallyEq.fderiv_eq (h.fderiv_frameChartAt.mono fun ξ hξ ↦ DFunLike.congr_fun hξ w)]
  have hs : HasFDerivAt (chartSlope g (Fin.natAdd k (Fin.last n)))
      (fderiv ℝ (chartSlope g (Fin.natAdd k (Fin.last n))) (q (x.1, x.2.1), x.2.2.1))
      ((fun ξ ↦ (q (x.1, x.2.1) + frameCoord q v ξ, x.2.2.1)) 0) := by
    simpa using (((h.contDiffOn_chartSlope _).contDiffAt (isOpen_ball.mem_nhds
      (mem_ball_self h.pos))).differentiableAt (by simp)).hasFDerivAt
  exact DFunLike.congr_fun (((ContinuousLinearMap.apply ℝ ℝ (frameCoord q v w)).hasFDerivAt.comp
    (0 : Fin (n + 1) → ℝ) (hs.comp (0 : Fin (n + 1) → ℝ)
      (((frameCoord q v).hasFDerivAt.const_add (q (x.1, x.2.1))).prodMk
        (hasFDerivAt_const x.2.2.1 (0 : Fin (n + 1) → ℝ))))).fderiv) u

/-- Allowed data at a horizontal point are those of the chart of the frame. -/
theorem data_of_hasDataAt [FiniteDimensional ℝ G] (hG : Module.finrank ℝ G = n + 1) {L : Type}
    {a : L} {Q : CriticalData (n + 1) L → Prop}
    (hU : ∀ y, ((0 : Fin 0 → ℝ), y, x.2.2) ∈ σ.M → ((0 : ℕ → ℝ), y) ∈ U)
    (hv : IsFrameIn k v) (hvert : ∀ i, ((0 : Fin 0 → ℝ), coordVector (v i)) ∈ verticalSpace σ.M x)
    (h0 : chartSlope g (Fin.natAdd k (Fin.last n)) (q (x.1, x.2.1), x.2.2.1) = 0)
    (hQ : HasDataAt Q (Canon.Bordism.prependTimesEquiv k (n + 1) '' U)
      (Canon.Bordism.prependTimesEquiv k (n + 1) (0, x.2.1)) (v, a)) :
    Q (criticalData (frameChartAt x q g v) a) :=
  hQ _ (h.isFrameChart hG hU hv hvert) (h.fderiv_frameChartAt_zero h0)

/-- **Nondegenerate data persist**: near a horizontal point with nondegenerate Hessian in the
chart of a frame the horizontal points are a smooth section over the parameter. -/
theorem exists_horizontalSection_of_data [FiniteDimensional ℝ G]
    (hG : Module.finrank ℝ G = n + 1) {L : Type} {a : L} (hv : IsFrameIn k v)
    (hvert : ∀ i, ((0 : Fin 0 → ℝ), coordVector (v i)) ∈ verticalSpace σ.M x)
    (h0 : chartSlope g (Fin.natAdd k (Fin.last n)) (q (x.1, x.2.1), x.2.2.1) = 0)
    (hnd : ∀ u : Fin (n + 1) → ℝ, u ≠ 0 →
      ∃ w, (criticalData (frameChartAt x q g v) a).hessian u w ≠ 0) :
    ∃ (θ η : ℝ) (p : (Fin (l + 1) → ℝ) → (Fin 0 → ℝ) × (Fin (k + (n + 1)) → ℝ)), 0 < θ ∧ 0 < η ∧
      ContDiffOn ℝ ∞ p (ball x.2.2.1 η) ∧ p x.2.2.1 = (x.1, x.2.1) ∧
      (∀ s : ExtSimplex l, s.1 ∈ ball x.2.2.1 η → ((p s.1).1, (p s.1).2, s) ∈ σ.M ∧
        ∀ u ∈ verticalSpace σ.M ((p s.1).1, (p s.1).2, s),
          u.2 (Fin.natAdd k (Fin.last n)) = 0) ∧
      ∀ y ∈ σ.M, y.2.2.1 ∈ ball x.2.2.1 η → dist (y.1, y.2.1) (x.1, x.2.1) < θ →
        (∀ u ∈ verticalSpace σ.M y, u.2 (Fin.natAdd k (Fin.last n)) = 0) →
          (y.1, y.2.1) = p y.2.2.1 := by
  have hinj := h.injective_frameCoord hG hv hvert
  have hsurj : Function.Surjective (frameCoord q v) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp [hG])
      (f := (frameCoord q v).toLinearMap)).1 hinj
  refine h.exists_horizontalSection hG h0 fun z z' hz ↦ sub_eq_zero.1 ?_
  obtain ⟨u, hu⟩ := hsurj (z - z')
  by_contra hne
  obtain ⟨w, hw⟩ := hnd u fun hu0 ↦ hne (by rw [← hu, hu0, map_zero])
  refine hw ?_
  rw [h.hessian_frameChartAt, hu,
    show ((z - z', 0) : G × (Fin (l + 1) → ℝ)) = (z, 0) - (z', 0) by simp, map_sub, sub_apply]
  exact sub_eq_zero.2 (DFunLike.congr_fun hz _)

end IsSheetChart

end TangleGeneral.Higher
