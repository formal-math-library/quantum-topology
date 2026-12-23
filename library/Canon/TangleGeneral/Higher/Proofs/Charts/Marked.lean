import Canon.CobordismGeneral.Generation.Proofs.Forms.MorseData
import Canon.TangleGeneral.Higher.Proofs.Charts.Data
import Canon.TangleGeneral.Higher.Proofs.Classes.Frames

/-!
# The data of a mark at a horizontal point of a chart

Every subspace of dimension `n + 1` has a frame which is orthonormal for the inner product of a
mark.  At a horizontal point of a family whose mark has allowed data, those of every such frame of
the vertical space are read in every chart, and their Hessian does not depend on the chart.  So a
point which is new in the middle of a step is a Morse point of the index of the step in every
chart, and persists as a smooth section over the parameter.

## Main results

* `TangleGeneral.Higher.exists_isOrthoFrame`: orthonormal frames of a subspace.
* `TangleGeneral.Higher.IsSheetChart.exists_data_of_hasFrameData`: marked data in a chart.
* `TangleGeneral.Higher.IsSheetChart.hessian_eq_of_isFrameChart`: all charts have one Hessian.
* `TangleGeneral.Higher.IsSheetChart.exists_isMorse_of_new`: new points are Morse points.
* `TangleGeneral.Higher.IsSheetChart.exists_horizontalSection_of_new`: they persist.
-/

open Set Filter Metric HigherBord CobordismGeneral
open TangleGeneral.FramedFunctions (HasDataAt IsFrameIn)
open scoped ContDiff Topology Matrix

noncomputable section

namespace TangleGeneral.Higher

variable {k n l : ℕ}

section Product

variable {g : InnerProduct (k + (n + 1))}

/-- The inner product of a mark is additive. -/
theorem weightedDot_add_left (u u' y : Fin (k + (n + 1)) → ℝ) :
    weightedDot g (u + u') y = weightedDot g u y + weightedDot g u' y := by
  simp [weightedDot, add_dotProduct]

/-- The inner product of a mark is homogeneous. -/
theorem weightedDot_smul_left (c : ℝ) (u y : Fin (k + (n + 1)) → ℝ) :
    weightedDot g (c • u) y = c * weightedDot g u y := by
  simp [weightedDot, smul_dotProduct]

/-- The inner product of a mark is definite. -/
theorem weightedDot_self_pos {u : Fin (k + (n + 1)) → ℝ} (hu : u ≠ 0) :
    0 < weightedDot g u u := by
  simpa [weightedDot] using g.2.dotProduct_mulVec_pos hu

/-- The coordinates of a position give it back. -/
theorem coordVector_framePoint (p : (Fin 0 → ℝ) × (Fin (k + (n + 1)) → ℝ)) :
    coordVector (k := k) (framePoint k n p) = p.2 := by
  simp [framePoint, coordVector]

/-- A position has `k` coordinates of space. -/
theorem framePoint_fst_eq_zero (p : (Fin 0 → ℝ) × (Fin (k + (n + 1)) → ℝ)) {j : ℕ} (hj : k ≤ j) :
    (framePoint k n p).1 j = 0 := by
  simp [framePoint, Canon.Bordism.prependTimesEquiv_fst, not_lt.2 hj]

/-- **Orthonormal frames exist**: a subspace of dimension `n + 1` has a frame which is orthonormal
for the inner product of a mark. -/
theorem exists_isOrthoFrame (g : InnerProduct (k + (n + 1)))
    {W : Submodule ℝ (Fin (k + (n + 1)) → ℝ)} (hW : Module.finrank ℝ W = n + 1) :
    ∃ f, IsOrthoFrame g f ∧ IsFrameIn k f ∧ ∀ i, coordVector (k := k) (f i) ∈ W := by
  let B : LinearMap.BilinForm ℝ W :=
    LinearMap.mk₂ ℝ (fun u v ↦ weightedDot g u.1 v.1)
      (fun u u' v ↦ weightedDot_add_left u.1 u'.1 v.1)
      (fun c u v ↦ weightedDot_smul_left c u.1 v.1)
      (fun u v v' ↦ by
        rw [Submodule.coe_add, weightedDot_comm, weightedDot_add_left, weightedDot_comm,
          weightedDot_comm v'.1])
      fun c u v ↦ by
        rw [Submodule.coe_smul, weightedDot_comm, weightedDot_smul_left, weightedDot_comm]; rfl
  obtain ⟨b, hb⟩ := LinearMap.BilinForm.exists_orthogonal_basis (B := B)
    ⟨fun u v ↦ weightedDot_comm u.1 v.1⟩
  let e : Module.Basis (Fin (n + 1)) ℝ W := b.reindex (finCongr hW)
  have hne : ∀ i, (e i).1 ≠ 0 := fun i h ↦ e.ne_zero i (Subtype.ext h)
  let u : Fin (n + 1) → Fin (k + (n + 1)) → ℝ := fun i ↦
    (Real.sqrt (weightedDot g (e i).1 (e i).1))⁻¹ • (e i).1
  have horth : ∀ i j, i ≠ j → weightedDot g (e i).1 (e j).1 = 0 := fun i j hij ↦ by
    simp only [e, Module.Basis.reindex_apply]
    exact hb (fun h ↦ hij ((finCongr hW).symm.injective h))
  have hdot : ∀ i j, weightedDot g (u i) (u j) = if i = j then 1 else 0 := fun i j ↦ by
    simp only [u]
    rw [weightedDot_smul_left, weightedDot_comm (e i).1 (_ • _), weightedDot_smul_left,
      weightedDot_comm (e j).1 (e i).1]
    split_ifs with h
    · subst h
      have hpos := weightedDot_self_pos (g := g) (hne i)
      rw [← mul_assoc, ← mul_inv, Real.mul_self_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']
    · rw [horth i j h, mul_zero, mul_zero]
  let f : Fin (n + 1) → Canon.Bordism.Ambient (n + 1) := fun i ↦ framePoint k n (0, u i)
  have hf : IsOrthoFrame g f :=
    ⟨fun i j hj ↦ framePoint_fst_eq_zero _ hj, fun i j ↦ by
      simp only [f, coordVector_framePoint, hdot]⟩
  refine ⟨f, hf, ⟨hf.linearIndependent, hf.eq_zero⟩, fun i ↦ ?_⟩
  simp only [f, coordVector_framePoint]
  exact W.smul_mem _ (e i).2

/-- The positions of a frame chart are smooth and have the frame as differential. -/
theorem hasFDerivAt_position {S : Set (Canon.Bordism.Ambient (n + 1))}
    {e : Canon.Bordism.Ambient (n + 1)} {v : Fin (n + 1) → Canon.Bordism.Ambient (n + 1)}
    {c : (Fin (n + 1) → ℝ) → Canon.Bordism.Ambient (n + 1)} (hc : IsFrameChart S e v c) :
    ContDiffAt ℝ ∞ (fun ξ ↦ coordVector (k := k) (c ξ)) 0 ∧
      HasFDerivAt (fun ξ ↦ coordVector (k := k) (c ξ))
        (∑ i, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) ↦ ℝ) i).smulRight
          (coordVector (k := k) (v i))) 0 := by
  have hpos : ContDiffAt ℝ ∞ (fun ξ ↦ coordVector (k := k) (c ξ)) 0 := by
    refine contDiffAt_pi.2 fun i ↦ ?_
    simp only [coordVector_eq_append]
    refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i
    · simpa using hc.contDiffAt_fst j
    · simpa using contDiffAt_pi.1 hc.contDiffAt_snd j
  refine ⟨hpos, (hpos.differentiableAt (by simp)).hasFDerivAt.congr_fderiv
    (ContinuousLinearMap.ext fun u ↦ funext fun i ↦ ?_)⟩
  rw [fderiv_pi fun i ↦ differentiableAt_pi.1 (hpos.differentiableAt (by simp)) i]
  simp only [ContinuousLinearMap.coe_pi', FunLike.coe_sum, Finset.sum_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply, Pi.smul_apply,
    coordVector_eq_append]
  refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i
  · simp [hc.fderiv_fst]
  · simp only [Fin.append_right]
    have he := congrFun (hc.fderiv_snd u) j
    rw [fderiv_pi fun i ↦ differentiableAt_pi.1 (hc.contDiffAt_snd.differentiableAt (by simp)) i,
      ContinuousLinearMap.coe_pi'] at he
    simpa [Finset.sum_apply] using he

end Product

/-- A vertical space as a subspace of the coordinates. -/
def verticalCoords {r d : ℕ} (M : Set (Total r d l)) (x : Total r d l) :
    Submodule ℝ (Fin d → ℝ) :=
  (verticalSpace M x).map (LinearMap.snd ℝ (Fin r → ℝ) (Fin d → ℝ))

/-- The coordinates of the vertical space have the dimension of the members. -/
theorem finrank_verticalCoords {d m : ℕ} {K : Fin d → ℕ} (σ : PBordSimplex 0 m d K l)
    {x : Total 0 d l} (hx : x ∈ σ.M) : Module.finrank ℝ (verticalCoords σ.M x) = m := by
  exact (Submodule.equivMapOfInjective (LinearMap.snd ℝ (Fin 0 → ℝ) (Fin d → ℝ))
    (fun a b h ↦ Prod.ext (Subsingleton.elim _ _) h) (verticalSpace σ.M x)).finrank_eq.symm.trans
      (σ.finrank_verticalSpace hx)

/-- The vectors of a frame chart at the point are vertical. -/
theorem coordVector_mem_verticalSpace {M : Set (Total 0 (k + (n + 1)) l)}
    {x : Total 0 (k + (n + 1)) l} {U : Set (Canon.Bordism.Ambient (k + (n + 1)))}
    (hU : ∀ e ∈ U, e.1 = 0 ∧ ((0 : Fin 0 → ℝ), e.2, x.2.2) ∈ M)
    {v : Fin (n + 1) → Canon.Bordism.Ambient (n + 1)}
    {c : (Fin (n + 1) → ℝ) → Canon.Bordism.Ambient (n + 1)}
    (hc : IsFrameChart (Canon.Bordism.prependTimesEquiv k (n + 1) '' U)
      (Canon.Bordism.prependTimesEquiv k (n + 1) (0, x.2.1)) v c) (i : Fin (n + 1)) :
    ((0 : Fin 0 → ℝ), coordVector (v i)) ∈ verticalSpace M x := by
  obtain ⟨-, hd⟩ := hasFDerivAt_position (k := k) hc
  have hline : HasDerivAt (fun t : ℝ ↦ t • (Pi.single i 1 : Fin (n + 1) → ℝ))
      (Pi.single i 1) 0 := by
    simpa using
      (hasDerivAt_id (0 : ℝ)).smul_const (Pi.single i (1 : ℝ) : Fin (n + 1) → ℝ)
  have hγ : HasDerivAt
      (fun t : ℝ ↦ coordVector (k := k) (c (t • (Pi.single i 1 : Fin (n + 1) → ℝ))))
      (coordVector (v i)) 0 := by
    simpa [Pi.single_apply, Function.comp_def] using
      hd.comp_hasDerivAt_of_eq 0 hline (by simp)
  show ((0, coordVector (v i), 0) : Ambient 0 (k + (n + 1)) l) ∈ tangentSpace _ _
  refine mem_tangentSpace_of_hasDerivAt
    (γ := fun t ↦
      ((0 : Fin 0 → ℝ), coordVector (c (t • (Pi.single i 1 : Fin (n + 1) → ℝ))), x.2.2.1))
    ((hasDerivAt_const 0 _).prodMk (hγ.prodMk (hasDerivAt_const 0 _)))
    (Prod.ext (Subsingleton.elim _ _) (Prod.ext (by simp [hc.apply_zero, coordVector,
      Total.toAmbient]) rfl)) ?_
  have ht : Tendsto (fun t : ℝ ↦ t • (Pi.single i 1 : Fin (n + 1) → ℝ)) (𝓝 0) (𝓝 0) := by
    simpa using hline.continuousAt.tendsto
  filter_upwards [ht.eventually hc.eventually_mem] with t hmem
  obtain ⟨e, he, hec⟩ := hmem
  exact ⟨_, (hU e he).2, by simp [← hec, coordVector, Total.toAmbient]⟩

variable {K : Fin (k + (n + 1)) → ℕ} {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
  [FiniteDimensional ℝ G]

namespace IsSheetChart

variable {σ : PBordSimplex 0 (n + 1) (k + (n + 1)) K l} {x : Total 0 (k + (n + 1)) l}
  {q : (Fin 0 → ℝ) × (Fin (k + (n + 1)) → ℝ) →L[ℝ] G}
  {g : G × (Fin (l + 1) → ℝ) → (Fin 0 → ℝ) × (Fin (k + (n + 1)) → ℝ)} {δ ε : ℝ}
  (h : IsSheetChart σ.M x q g δ ε) (hG : Module.finrank ℝ G = n + 1)
  {U : Set (Canon.Bordism.Ambient (k + (n + 1)))}
  (hh : ∀ u ∈ verticalSpace σ.M x, u.2 (Fin.natAdd k (Fin.last n)) = 0)
include h hG

/-- At a horizontal point the slope of the height vanishes. -/
theorem chartSlope_centre
    (hh : ∀ u ∈ verticalSpace σ.M x, u.2 (Fin.natAdd k (Fin.last n)) = 0) :
    chartSlope g (Fin.natAdd k (Fin.last n)) (q (x.1, x.2.1), x.2.2.1) = 0 := by
  refine (h.horizontal_iff hG (mem_ball_self h.pos) _).1 ?_
  rwa [show ((g (q (x.1, x.2.1), x.2.2.1)).1, (g (q (x.1, x.2.1), x.2.2.1)).2, x.2.2) = x by
    rw [h.apply_centre]]

include hh

/-- **The data of a mark are read in a chart**: some frame of the vertical space is orthonormal
for the mark, and in every such frame the chart has allowed data. -/
theorem exists_data_of_hasFrameData (hx : x ∈ σ.M)
    (hU : ∀ y, ((0 : Fin 0 → ℝ), y, x.2.2) ∈ σ.M → ((0 : ℕ → ℝ), y) ∈ U) {w : Mark k n}
    {Q : CriticalData (n + 1) → Prop} (hQ : HasFrameData Q U (0, x.2.1) w) :
    ∃ f, IsOrthoFrame w.2.1 f ∧ IsFrameIn k f ∧
      (∀ i, ((0 : Fin 0 → ℝ), coordVector (f i)) ∈ verticalSpace σ.M x) ∧
        Q (criticalData (frameChartAt x q g f) (readLabels w f)) := by
  obtain ⟨f, hf, hfi, hfW⟩ := exists_isOrthoFrame w.2.1 (finrank_verticalCoords σ hx)
  have hvert : ∀ i, ((0 : Fin 0 → ℝ), coordVector (f i)) ∈ verticalSpace σ.M x := fun i ↦ by
    obtain ⟨p, hp, hpi⟩ := hfW i
    rwa [← show p = ((0 : Fin 0 → ℝ), coordVector (f i)) from
      Prod.ext (Subsingleton.elim _ _) hpi]
  exact ⟨f, hf, hfi, hvert,
    h.data_of_hasDataAt hG hU hfi hvert (h.chartSlope_centre hG hh) (hQ f hf)⟩

/-- **All charts of a frame have one Hessian** at a horizontal point. -/
theorem hessian_eq_of_isFrameChart
    (hU : ∀ e ∈ U, e.1 = 0 ∧ ((0 : Fin 0 → ℝ), e.2, x.2.2) ∈ σ.M)
    {v : Fin (n + 1) → Canon.Bordism.Ambient (n + 1)}
    {c : (Fin (n + 1) → ℝ) → Canon.Bordism.Ambient (n + 1)}
    (hc : IsFrameChart (Canon.Bordism.prependTimesEquiv k (n + 1) '' U)
      (Canon.Bordism.prependTimesEquiv k (n + 1) (0, x.2.1)) v c) {L : Type} (a : L) :
    (criticalData c a).hessian = (criticalData (frameChartAt x q g v) a).hessian := by
  let pos : (Fin (n + 1) → ℝ) → (Fin 0 → ℝ) × (Fin (k + (n + 1)) → ℝ) :=
    fun ξ ↦ (0, coordVector (c ξ))
  obtain ⟨hcoord, hcd⟩ := hasFDerivAt_position (k := k) hc
  have hpos : ContDiffAt ℝ ∞ pos 0 := contDiffAt_const.prodMk hcoord
  have hpos0 : pos 0 = (x.1, x.2.1) :=
    Prod.ext (Subsingleton.elim _ _) (by simp [pos, hc.apply_zero, coordVector])
  let φ : (Fin (n + 1) → ℝ) → G := fun ξ ↦ q (pos ξ)
  have hφ : ContDiffAt ℝ ∞ φ 0 := q.contDiff.contDiffAt.comp 0 hpos
  have hφd : fderiv ℝ φ 0 = frameCoord q v := by
    refine ((q.hasFDerivAt.comp 0 ((hasFDerivAt_const (0 : Fin 0 → ℝ) (0 : Fin (n + 1) → ℝ)).prodMk
      hcd)).congr_fderiv (ContinuousLinearMap.ext fun u ↦ ?_)).fderiv
    simp only [frameCoord_apply, ← map_smul, ← map_sum]
    exact congrArg q (Prod.ext (Subsingleton.elim _ _) (by simp [Prod.snd_sum]))
  have hφ0 : φ 0 = q (x.1, x.2.1) := congrArg q hpos0
  let H : G → ℝ := fun a ↦ (g (a, x.2.2.1)).2 (Fin.natAdd k (Fin.last n))
  have hwin : ∀ᶠ ξ in 𝓝 0, (φ ξ, x.2.2.1) ∈ ball (q (x.1, x.2.1), x.2.2.1) ε ∧
      dist (pos ξ) (x.1, x.2.1) < δ := by
    refine Filter.Eventually.and
      ((hφ.continuousAt.prodMk continuousAt_const).preimage_mem_nhds ?_)
      (hpos.continuousAt.tendsto.eventually (?_ : ball (x.1, x.2.1) δ ∈ 𝓝 (pos 0)))
    · rw [hφ0]
      exact ball_mem_nhds _ h.pos
    · rw [hpos0]
      exact ball_mem_nhds _ (h.pos.trans_le h.le)
  have hlast : (fun ξ ↦ (c ξ).2 (Fin.last n)) =ᶠ[𝓝 0] fun ξ ↦ H (φ ξ) := by
    filter_upwards [hwin, hc.eventually_mem] with ξ hξ ⟨e, he, hec⟩
    obtain ⟨he0, heM⟩ := hU e he
    have hp : pos ξ = ((0 : Fin 0 → ℝ), e.2) := by
      simp [pos, ← hec, coordVector]
    have hM : ((pos ξ).1, (pos ξ).2, x.2.2) ∈ σ.M := by rwa [hp]
    have hg := (h.mem_iff ((pos ξ).1, (pos ξ).2, x.2.2) hξ.1 hξ.2).1 hM
    change pos ξ = g (φ ξ, x.2.2.1) at hg
    show _ = (g (φ ξ, x.2.2.1)).2 _
    rw [← hg]
    show _ = coordVector (c ξ) _
    rw [coordVector_eq_append, Fin.append_right]
  have hs0 := h.chartSlope_centre hG hh
  have hev : ∀ᶠ ξ in 𝓝 0, fderiv ℝ (fun η ↦ (c η).2 (Fin.last n)) ξ =
      (chartSlope g (Fin.natAdd k (Fin.last n)) (φ ξ, x.2.2.1)).comp (fderiv ℝ φ ξ) := by
    filter_upwards [hlast.eventuallyEq_nhds, hwin,
      (hφ.of_le (m := 1) (by simp)).eventually (by simp)] with ξ hξ hξw hξφ
    rw [hξ.fderiv_eq, chartSlope_eq_fderiv (h.differentiableAt hξw.1)]
    refine (((((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (k + (n + 1)) ↦ ℝ)
      (Fin.natAdd k (Fin.last n))).comp (ContinuousLinearMap.snd ℝ (Fin 0 → ℝ)
        (Fin (k + (n + 1)) → ℝ))).hasFDerivAt.comp (φ ξ)
        ((h.differentiableAt hξw.1).hasFDerivAt.comp
          (φ ξ) (hasFDerivAt_prodMk_left (φ ξ) x.2.2.1))).differentiableAt.hasFDerivAt).comp ξ
      (hξφ.differentiableAt one_ne_zero).hasFDerivAt).fderiv
  funext u w
  rw [h.hessian_frameChartAt]
  show fderiv ℝ (fun ξ ↦ fderiv ℝ (fun η ↦ (c η).2 (Fin.last n)) ξ w) 0 u = _
  rw [EventuallyEq.fderiv_eq (hev.mono fun ξ hξ ↦ DFunLike.congr_fun hξ w)]
  have hsd : HasFDerivAt (fun ξ ↦ chartSlope g (Fin.natAdd k (Fin.last n)) (φ ξ, x.2.2.1))
      ((fderiv ℝ (chartSlope g (Fin.natAdd k (Fin.last n))) (q (x.1, x.2.1), x.2.2.1)).comp
        ((fderiv ℝ φ 0).prod 0)) 0 := by
    have hs : HasFDerivAt (chartSlope g (Fin.natAdd k (Fin.last n)))
        (fderiv ℝ (chartSlope g (Fin.natAdd k (Fin.last n))) (q (x.1, x.2.1), x.2.2.1))
        ((fun ξ ↦ (φ ξ, x.2.2.1)) 0) := by
      show HasFDerivAt _ _ (φ 0, x.2.2.1)
      rw [hφ0]
      exact (((h.contDiffOn_chartSlope _).contDiffAt (isOpen_ball.mem_nhds
        (mem_ball_self h.pos))).differentiableAt (by simp)).hasFDerivAt
    exact hs.comp (0 : Fin (n + 1) → ℝ) ((hφ.differentiableAt (by simp)).hasFDerivAt.prodMk
      (hasFDerivAt_const x.2.2.1 (0 : Fin (n + 1) → ℝ)))
  have hDφ : DifferentiableAt ℝ (fun ξ ↦ fderiv ℝ φ ξ w) 0 :=
    (((hφ.of_le (show ((2 : ℕ∞) : WithTop ℕ∞) ≤ ∞ from WithTop.coe_le_coe.2 le_top)).fderiv_right
      (m := 1) (by norm_num)).differentiableAt one_ne_zero).clm_apply (differentiableAt_const w)
  simp only [ContinuousLinearMap.comp_apply]
  rw [(hsd.clm_apply hDφ.hasFDerivAt).fderiv]
  simp only [Fin.natAdd_last] at hs0 ⊢
  simp [hφ0, hs0, hφd]

/-- **New points are Morse points**: in the middle of step `j` a point whose mark is not in the
step before is a Morse point of index `j` in the charts of a frame orthonormal for the mark. -/
theorem exists_isMorse_of_new
    (hU : ∀ e, e ∈ U ↔ e.1 = 0 ∧ ((0 : Fin 0 → ℝ), e.2, x.2.2) ∈ σ.M) {w : Mark k n} {j : ℕ}
    (hQ : HasFrameData (fun J ↦ J.IsBeforeBirths j) U (0, x.2.1) w)
    (hnew : ¬ HasFrameData (CriticalData.IsInFiltration j) U (0, x.2.1) w) :
    ∃ f, IsOrthoFrame w.2.1 f ∧ IsFrameIn k f ∧
      (∀ i, ((0 : Fin 0 → ℝ), coordVector (f i)) ∈ verticalSpace σ.M x) ∧
        (criticalData (frameChartAt x q g f) (readLabels w f)).IsMorse j := by
  have hU' : ∀ y, ((0 : Fin 0 → ℝ), y, x.2.2) ∈ σ.M → ((0 : ℕ → ℝ), y) ∈ U :=
    fun y hy ↦ (hU (0, y)).2 ⟨rfl, hy⟩
  simp only [HasFrameData, not_forall] at hnew
  obtain ⟨f, hf, hnd⟩ := hnew
  simp only [HasDataAt, not_forall] at hnd
  obtain ⟨c, hc, hcrit, hnot⟩ := hnd
  have hfi : IsFrameIn k f := ⟨hf.linearIndependent, hf.eq_zero⟩
  have hvert : ∀ i, ((0 : Fin 0 → ℝ), coordVector (f i)) ∈ verticalSpace σ.M x := fun i ↦
    coordVector_mem_verticalSpace (fun e he ↦ (hU e).1 he) hc i
  refine ⟨f, hf, hfi, hvert, CriticalData.IsMorse.congr (J := criticalData c (readLabels w f))
    (h.hessian_eq_of_isFrameChart hG hh (fun e he ↦ (hU e).1 he) hc _).symm rfl
      (CriticalData.IsBeforeBirths.isMorse_of_not (hQ f hf c hc hcrit) hnot)⟩

/-- **New points persist**: in the middle of step `j` a point whose mark is not in the step before
is, with the nearby horizontal points of the members, a smooth section over the parameter. -/
theorem exists_horizontalSection_of_new
    (hU : ∀ e, e ∈ U ↔ e.1 = 0 ∧ ((0 : Fin 0 → ℝ), e.2, x.2.2) ∈ σ.M) {w : Mark k n} {j : ℕ}
    (hQ : HasFrameData (fun J ↦ J.IsBeforeBirths j) U (0, x.2.1) w)
    (hnew : ¬ HasFrameData (CriticalData.IsInFiltration j) U (0, x.2.1) w) :
    ∃ (θ η : ℝ) (p : (Fin (l + 1) → ℝ) → (Fin 0 → ℝ) × (Fin (k + (n + 1)) → ℝ)), 0 < θ ∧ 0 < η ∧
      ContDiffOn ℝ ∞ p (ball x.2.2.1 η) ∧ p x.2.2.1 = (x.1, x.2.1) ∧
      (∀ s : ExtSimplex l, s.1 ∈ ball x.2.2.1 η → ((p s.1).1, (p s.1).2, s) ∈ σ.M ∧
        ∀ u ∈ verticalSpace σ.M ((p s.1).1, (p s.1).2, s),
          u.2 (Fin.natAdd k (Fin.last n)) = 0) ∧
      ∀ y ∈ σ.M, y.2.2.1 ∈ ball x.2.2.1 η → dist (y.1, y.2.1) (x.1, x.2.1) < θ →
        (∀ u ∈ verticalSpace σ.M y, u.2 (Fin.natAdd k (Fin.last n)) = 0) →
          (y.1, y.2.1) = p y.2.2.1 := by
  obtain ⟨f, -, hfi, hvert, hM⟩ := h.exists_isMorse_of_new hG hh hU hQ hnew
  have hU' : ∀ y, ((0 : Fin 0 → ℝ), y, x.2.2) ∈ σ.M → ((0 : ℕ → ℝ), y) ∈ U :=
    fun y hy ↦ (hU (0, y)).2 ⟨rfl, hy⟩
  exact h.exists_horizontalSection_of_data hG hfi hvert (h.chartSlope_centre hG hh) fun _ hu ↦
    hM.exists_hessian_ne_zero
      (Generation.isRegular_criticalData (h.isFrameChart hG hU' hfi hvert).contDiffAt_snd _) hu

end IsSheetChart

end TangleGeneral.Higher
