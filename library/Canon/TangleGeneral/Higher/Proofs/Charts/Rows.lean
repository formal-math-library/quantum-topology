import Canon.TangleGeneral.Higher.Proofs.Charts.Marked

/-!
# The rows of the marks at Morse points vary continuously

At a Morse point the first covectors of the mark, projected to the negative directions, are rows in
the tangent space, read as vectors of the coordinates.  They do not depend on the frame which is
orthonormal for the mark nor on the chart, and they vary continuously with the point and the mark.

## Main definitions

* `TangleGeneral.Higher.coordRows f r`: rows in a frame as vectors of the coordinates.
* `TangleGeneral.Higher.markRows U e w j`: the rows of a mark at a point.

## Main results

* `TangleGeneral.Higher.exists_continuous_orthoFamily`: orthonormal families vary continuously.
* `TangleGeneral.Higher.IsSheetChart.markRows_eq`: the rows in every frame and chart.
* `TangleGeneral.Higher.IsSheetChart.continuous_markRows`: they vary continuously.
-/

open Set Filter Metric HigherBord CobordismGeneral Matrix
open CobordismGeneral.Generation (Coord)
open TangleGeneral.FramedFunctions (HasDataAt IsFrameIn)
open scoped ContDiff Topology Matrix

noncomputable section

namespace CobordismGeneral.Sites

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {H P M : Matrix ι ι ℝ} {r : ℕ}

/-- An orthogonal change of coordinates carries negative projections along. -/
theorem IsNegativeProjection.conj (h : IsNegativeProjection H r P) (hM : M * Mᵀ = 1) :
    IsNegativeProjection (M * H * Mᵀ) r (M * P * Mᵀ) := by
  have hM' : Mᵀ * M = 1 := mul_eq_one_comm.1 hM
  have hc : ∀ A B : Matrix ι ι ℝ, M * A * Mᵀ * (M * B * Mᵀ) = M * (A * B) * Mᵀ := fun A B ↦ by
    rw [show M * A * Mᵀ * (M * B * Mᵀ) = M * A * (Mᵀ * M) * B * Mᵀ by simp only [Matrix.mul_assoc],
      hM', Matrix.mul_one, Matrix.mul_assoc M A B]
  have hform : ∀ u v : ι → ℝ, (M *ᵥ u) ⬝ᵥ (M * H * Mᵀ) *ᵥ (M *ᵥ v) = u ⬝ᵥ H *ᵥ v := fun u v ↦ by
    rw [mulVec_mulVec, Matrix.mul_assoc (M * H), hM', Matrix.mul_one, ← mulVec_mulVec,
      dotProduct_mulVec, vecMul_mulVec, hM', vecMul_one]
  have hP : ∀ v, (M * P * Mᵀ) *ᵥ v = M *ᵥ (P *ᵥ (Mᵀ *ᵥ v)) := fun v ↦ by
    simp only [mulVec_mulVec, Matrix.mul_assoc]
  have hv : ∀ v, v = M *ᵥ (Mᵀ *ᵥ v) := fun v ↦ by rw [mulVec_mulVec, hM, one_mulVec]
  refine ⟨?_, by rw [hc, h.mul_self], by rw [hc, hc, h.commute], ?_, fun v ↦ ?_, fun v ↦ ?_⟩
  · rw [transpose_mul, transpose_mul, transpose_transpose, h.transpose_eq, Matrix.mul_assoc]
  · rw [trace_mul_comm, ← Matrix.mul_assoc, hM', Matrix.one_mul, h.trace_eq]
  · rw [hP, hform]
    exact h.nonpos _
  · have e : v - (M * P * Mᵀ) *ᵥ v = M *ᵥ (Mᵀ *ᵥ v - P *ᵥ (Mᵀ *ᵥ v)) := by
      rw [hP, mulVec_sub, ← hv v]
    rw [e, hform]
    exact h.nonneg _

/-- An orthogonal change of coordinates carries strictly negative projections along. -/
theorem IsNegativeOn.conj (h : IsNegativeOn H P) (hM : M * Mᵀ = 1) :
    IsNegativeOn (M * H * Mᵀ) (M * P * Mᵀ) := fun v hv hv0 ↦ by
  have hM' : Mᵀ * M = 1 := mul_eq_one_comm.1 hM
  have e : v = M *ᵥ (Mᵀ *ᵥ v) := by rw [mulVec_mulVec, hM, one_mulVec]
  have hu : P *ᵥ (Mᵀ *ᵥ v) = Mᵀ *ᵥ v := by
    nth_rewrite 2 [← hv]
    rw [mulVec_mulVec, mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hM', Matrix.one_mul]
  have hu0 : Mᵀ *ᵥ v ≠ 0 := fun h0 ↦ hv0 (by rw [e, h0, mulVec_zero])
  have h' := h _ hu hu0
  rw [dotProduct_mulVec] at h'
  rwa [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose,
    dotProduct_mulVec]

end CobordismGeneral.Sites

namespace CobordismGeneral.CriticalData

variable {m k : ℕ} {J J' : CriticalData m} {M : Matrix (Fin m) (Fin m) ℝ}

/-- The rows of a Morse point follow orthogonal changes of coordinates. -/
theorem IsMorse.framingRows_orthogonal (h : J.IsMorse k) (hJ : J.IsRegular) (hJ' : J'.IsRegular)
    (hM : M * Mᵀ = 1) (hH : ∀ u w, J'.hessian u w = J.hessian (Mᵀ *ᵥ u) (Mᵀ *ᵥ w))
    (hl : ∀ a, J'.label a = M *ᵥ J.label a) (i : Fin k) :
    J'.framingRows k i = M *ᵥ J.framingRows k i := by
  obtain ⟨hk, P, hP, hneg, -⟩ := (isMorse_iff hJ).1 h
  have he : J'.hessianMatrix = M * J.hessianMatrix * Mᵀ := by
    ext a b
    rw [apply_eq_dotProduct J'.hessianMatrix, ← hJ'.hessian_eq, hH, hJ.hessian_mulVec,
      ← apply_eq_dotProduct, transpose_transpose]
  rw [framingRows_eq hk, framingRows_eq hk, hl,
    framingProjection_eq (M := M * P * Mᵀ) (he ▸ Sites.IsNegativeProjection.conj hP hM)
      (Or.inl (he ▸ Sites.IsNegativeOn.conj hneg hM)),
    framingProjection_eq hP (Or.inl hneg), mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc,
    mul_eq_one_comm.1 hM, Matrix.mul_one]

/-- The rows only see the Hessian and the label. -/
theorem framingRows_congr (hh : J'.hessian = J.hessian) (hl : J'.label = J.label) :
    J'.framingRows k = J.framingRows k := by
  funext i
  simp only [framingRows, framingProjection, hessianMatrix, hh, hl]

end CobordismGeneral.CriticalData

namespace TangleGeneral.Higher

variable {k n l : ℕ}

/-- **Orthonormal families vary continuously**: independent vectors which vary continuously have,
continuously, an orthonormal family in their span for continuously varying products. -/
theorem exists_continuous_orthoFamily {X : Type*} [TopologicalSpace X] :
    ∀ {m : ℕ} {w : X → Mark k n} {u : X → Fin m → Fin (k + (n + 1)) → ℝ}, Continuous w →
      Continuous u → (∀ x, LinearIndependent ℝ (u x)) →
      ∃ e : X → Fin m → Fin (k + (n + 1)) → ℝ, Continuous e ∧
        (∀ x i j, weightedDot (w x).2.1 (e x i) (e x j) = if i = j then 1 else 0) ∧
        ∀ x i, e x i ∈ Submodule.span ℝ (range (u x)) := by
  intro m
  induction m with
  | zero => exact fun _ _ _ ↦ ⟨fun _ i ↦ i.elim0, continuous_const, fun _ i ↦ i.elim0,
      fun _ i ↦ i.elim0⟩
  | succ m ih =>
    intro w u hw hu hli
    obtain ⟨e, he, hortho, hspan⟩ := ih hw
      (continuous_pi fun i : Fin m ↦ (continuous_apply i.castSucc).comp hu) fun x ↦
        (hli x).comp _ (Fin.castSucc_injective m)
    let v : X → Fin (k + (n + 1)) → ℝ := fun x ↦
      u x (Fin.last m) - ∑ i, weightedDot (w x).2.1 (u x (Fin.last m)) (e x i) • e x i
    have hdot : ∀ {f f' : X → Fin (k + (n + 1)) → ℝ}, Continuous f → Continuous f' →
        Continuous fun x ↦ weightedDot (w x).2.1 (f x) (f' x) := fun hf hf' ↦
      hf.dotProduct ((continuous_subtype_val.comp hw.snd.fst).matrix_mulVec hf')
    have hv : Continuous v := ((continuous_apply _).comp hu).sub (continuous_finsetSum _ fun i _ ↦
      (hdot ((continuous_apply _).comp hu) ((continuous_apply i).comp he)).smul
        ((continuous_apply i).comp he))
    have hsub : ∀ x, Submodule.span ℝ (range fun i : Fin m ↦ u x i.castSucc) ≤
        Submodule.span ℝ (range (u x)) := fun x ↦
      Submodule.span_mono (range_comp_subset_range Fin.castSucc (u x))
    have hv0 : ∀ x, v x ≠ 0 := fun x h0 ↦ by
      have hmem : u x (Fin.last m) ∈
          Submodule.span ℝ ((u x) '' (range Fin.castSucc)) := by
        rw [← range_comp, sub_eq_zero.1 h0]
        exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (hspan x i)
      exact (hli x).notMem_span_image (by simp) hmem
    have hvspan : ∀ x, v x ∈ Submodule.span ℝ (range (u x)) := fun x ↦
      Submodule.sub_mem _ (Submodule.subset_span (mem_range_self _))
        (Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (hsub x (hspan x i)))
    have horth : ∀ x i, weightedDot (w x).2.1 (v x) (e x i) = 0 := fun x i ↦ by
      have hs : weightedDot (w x).2.1
          (∑ j, weightedDot (w x).2.1 (u x (Fin.last m)) (e x j) • e x j)
          (e x i) = weightedDot (w x).2.1 (u x (Fin.last m)) (e x i) := by
        let L : (Fin (k + (n + 1)) → ℝ) →ₗ[ℝ] ℝ :=
          { toFun := fun a ↦ weightedDot (w x).2.1 a (e x i)
            map_add' := fun a b ↦ weightedDot_add_left a b _
            map_smul' := fun c a ↦ weightedDot_smul_left c a _ }
        show L _ = _
        simp [map_sum, L, hortho]
      have := weightedDot_add_left (g := (w x).2.1) (v x)
        (∑ j, weightedDot (w x).2.1 (u x (Fin.last m)) (e x j) • e x j) (e x i)
      simp only [v, sub_add_cancel, hs] at this
      linarith
    let a : X → ℝ := fun x ↦ (Real.sqrt (weightedDot (w x).2.1 (v x) (v x)))⁻¹
    have ha : Continuous a := (hdot hv hv).sqrt.inv₀ fun x ↦
      (Real.sqrt_pos.2 (weightedDot_self_pos (hv0 x))).ne'
    refine ⟨fun x ↦ Fin.snoc (e x) (a x • v x), continuous_pi fun i ↦ ?_, fun x i j ↦ ?_,
      fun x i ↦ ?_⟩
    · cases i using Fin.lastCases with
      | last => simpa [Pi.smul_def'] using ha.smul hv
      | cast i => simpa [Function.comp_def] using (continuous_apply i).comp he
    · cases i using Fin.lastCases with
      | last =>
        cases j using Fin.lastCases with
        | last =>
          have hpos := weightedDot_self_pos (g := (w x).2.1) (hv0 x)
          simp only [Fin.snoc_last, a, if_true]
          rw [weightedDot_smul_left, weightedDot_comm (v x) (_ • _), weightedDot_smul_left,
            ← mul_assoc, ← mul_inv, Real.mul_self_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']
        | cast j => simp [weightedDot_smul_left, horth, (Fin.castSucc_lt_last j).ne']
      | cast i =>
        cases j using Fin.lastCases with
        | last =>
          simp [weightedDot_comm (e x i) (_ • _), weightedDot_smul_left, horth,
            (Fin.castSucc_lt_last i).ne]
        | cast j => simp [hortho]
    · cases i using Fin.lastCases with
      | last => simpa using Submodule.smul_mem _ _ (hvspan x)
      | cast i => simpa using hsub x (hspan x i)

/-- Rows in the coordinates of a frame as vectors of the coordinates. -/
def coordRows {j : ℕ} (f : Fin (n + 1) → Canon.Bordism.Ambient (n + 1))
    (r : Fin j → Coord (n + 1)) (i : Fin j) : Fin (k + (n + 1)) → ℝ :=
  ∑ a, r i a • coordVector (f a)

open scoped Classical in
/-- **The rows of a mark** at a point: the first covectors on the negative directions, in some
chart of a frame which is orthonormal for the mark, as vectors of the coordinates. -/
def markRows (U : Set (Canon.Bordism.Ambient (k + (n + 1))))
    (e : Canon.Bordism.Ambient (k + (n + 1))) (w : Mark k n) (j : ℕ) :
    Fin j → Fin (k + (n + 1)) → ℝ :=
  if h : ∃ fc : (Fin (n + 1) → Canon.Bordism.Ambient (n + 1)) ×
      ((Fin (n + 1) → ℝ) → Canon.Bordism.Ambient (n + 1)),
      IsOrthoFrame w.2.1 fc.1 ∧ IsFrameChart (Canon.Bordism.prependTimesEquiv k (n + 1) '' U)
        (Canon.Bordism.prependTimesEquiv k (n + 1) e) fc.1 fc.2 ∧
        fderiv ℝ (fun ξ ↦ (fc.2 ξ).2 (Fin.last n)) 0 = 0
  then coordRows h.choose.1
    ((criticalData h.choose.2 (readLabels w h.choose.1)).framingRows j)
  else 0

variable {K : Fin (k + (n + 1)) → ℕ} {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
  [FiniteDimensional ℝ G]

omit [FiniteDimensional ℝ G] in
/-- A chart is one at every point of its window, with the same graph. -/
theorem IsSheetChart.exists_recentre {r d : ℕ} {M : Set (Total r d l)} {x : Total r d l}
    {q : (Fin r → ℝ) × (Fin d → ℝ) →L[ℝ] G}
    {g : G × (Fin (l + 1) → ℝ) → (Fin r → ℝ) × (Fin d → ℝ)} {δ ε : ℝ}
    (h : IsSheetChart M x q g δ ε) {a : G} {s : ExtSimplex l}
    (ha : (a, s.1) ∈ ball (q (x.1, x.2.1), x.2.2.1) ε) :
    ∃ δ' ε', IsSheetChart M ((g (a, s.1)).1, (g (a, s.1)).2, s) q g δ' ε' := by
  have hq : q ((g (a, s.1)).1, (g (a, s.1)).2) = a := h.proj_apply _ ha
  have hδ : 0 < δ := h.pos.trans_le h.le
  have hN : ball (q (x.1, x.2.1), x.2.2.1) ε ∩ g ⁻¹' ball (g (a, s.1)) (δ / 4) ∈
      𝓝 ((a, s.1) : G × (Fin (l + 1) → ℝ)) :=
    inter_mem (isOpen_ball.mem_nhds ha)
      ((h.differentiableAt ha).continuousAt.preimage_mem_nhds (ball_mem_nhds _ (by linarith)))
  obtain ⟨ε', hε', hsub⟩ := Metric.mem_nhds_iff.1 hN
  have hb : ball ((a, s.1) : G × (Fin (l + 1) → ℝ)) (min ε' (δ / 2)) ⊆
      ball (q (x.1, x.2.1), x.2.2.1) ε ∩ g ⁻¹' ball (g (a, s.1)) (δ / 4) :=
    (ball_subset_ball (min_le_left _ _)).trans hsub
  refine ⟨δ / 2, min ε' (δ / 2), lt_min hε' (half_pos hδ), min_le_right _ _, ?_, ?_, fun b hb' ↦ ?_,
    fun b hb' ↦ ?_, fun b t hb' ↦ ?_, fun y hy hyd ↦ ?_⟩
  · rw [hq]; exact h.contDiffOn.mono fun b hb' ↦ (hb hb').1
  · rw [hq]
  · rw [hq] at hb'
    have := mem_ball.1 (hb hb').2
    change dist (g b) (g (a, s.1)) < _ at this
    change dist (g b) (g (a, s.1)) < _
    linarith
  · rw [hq] at hb'; exact h.proj_apply _ (hb hb').1
  · rw [hq] at hb'; exact h.apply_mem b t (hb hb').1
  · rw [hq] at hy
    refine h.mem_iff y (hb hy).1 ((dist_triangle _ (g (a, s.1)) _).trans_lt ?_)
    change dist (y.1, y.2.1) (g (a, s.1)) < δ / 2 at hyd
    have := h.dist_lt _ ha
    linarith

namespace IsSheetChart

variable {σ : PBordSimplex 0 (n + 1) (k + (n + 1)) K l} {x : Total 0 (k + (n + 1)) l}
  {q : (Fin 0 → ℝ) × (Fin (k + (n + 1)) → ℝ) →L[ℝ] G}
  {g : G × (Fin (l + 1) → ℝ) → (Fin 0 → ℝ) × (Fin (k + (n + 1)) → ℝ)} {δ ε : ℝ}
  (h : IsSheetChart σ.M x q g δ ε) (hG : Module.finrank ℝ G = n + 1)
include h hG

omit [FiniteDimensional ℝ G] h hG in
/-- Orthogonally changed frames have orthogonally changed coordinates. -/
theorem frameCoord_orthogonal {f f' : Fin (n + 1) → Canon.Bordism.Ambient (n + 1)}
    {M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hf' : f' = fun a ↦ ∑ b, M a b • f b)
    (u : Fin (n + 1) → ℝ) : frameCoord q f' u = frameCoord q f (Mᵀ *ᵥ u) := by
  have hadd : ∀ a, coordVector (k := k) (f' a) = ∑ b, M a b • coordVector (k := k) (f b) :=
    fun a ↦ by rw [hf', coordVector_sum]
  simp only [frameCoord_apply, ← map_smul, ← map_sum]
  refine congrArg q (Prod.ext (Subsingleton.elim _ _) ?_)
  simp only [Prod.snd_sum, Prod.smul_snd, hadd, mulVec, dotProduct, transpose_apply,
    Finset.smul_sum, Finset.sum_smul, smul_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun b _ ↦ by rw [mul_comm]

/-- Frames of the vertical space orthonormal for one product differ by orthogonal matrices. -/
theorem exists_orthogonal_of_vertical {g' : _}
    {f f' : Fin (n + 1) → Canon.Bordism.Ambient (n + 1)} (hf : IsOrthoFrame g' f)
    (hvert : ∀ i, ((0 : Fin 0 → ℝ), coordVector (f i)) ∈ verticalSpace σ.M x)
    (hf' : IsOrthoFrame (k := k) g' f')
    (hvert' : ∀ i, ((0 : Fin 0 → ℝ), coordVector (f' i)) ∈ verticalSpace σ.M x) :
    ∃ M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ, M * Mᵀ = 1 ∧ f' = fun a ↦ ∑ b, M a b • f b := by
  have hfi : IsFrameIn k f := ⟨hf.linearIndependent, hf.eq_zero⟩
  refine hf.exists_orthogonal hf' fun a ↦ ?_
  obtain ⟨u, hu⟩ := ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by simp [hG]) (f := (frameCoord q f).toLinearMap)).1 (h.injective_frameCoord hG hfi hvert))
    (q (0, coordVector (f' a)))
  change frameCoord q f u = _ at hu
  have e := congrArg
    (fun z ↦ framePoint k n (chartVelocity g (q (x.1, x.2.1), x.2.2.1) z)) hu
  simp only [frameCoord_apply, map_sum, map_smul, h.velocity_coordVector hG hvert,
    h.velocity_coordVector hG hvert', framePoint_coordVector (hfi.2 _),
    framePoint_coordVector (hf'.eq_zero _)] at e
  exact e ▸ Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _
    (Submodule.subset_span (mem_range_self i))

/-- **One frame decides**: if the data in one orthonormal vertical frame are those of a Morse point
of index `j`, so are those in every other one in which they are before the births of that step. -/
theorem isMorse_of_isMorse_frame {w : Mark k n} {j : ℕ}
    {f f' : Fin (n + 1) → Canon.Bordism.Ambient (n + 1)} (hf : IsOrthoFrame w.2.1 f)
    (hvert : ∀ i, ((0 : Fin 0 → ℝ), coordVector (f i)) ∈ verticalSpace σ.M x)
    (hf' : IsOrthoFrame w.2.1 f')
    (hvert' : ∀ i, ((0 : Fin 0 → ℝ), coordVector (f' i)) ∈ verticalSpace σ.M x)
    (hM : (criticalData (frameChartAt x q g f') (readLabels w f')).IsMorse j)
    (hd : (criticalData (frameChartAt x q g f) (readLabels w f)).IsBeforeBirths j) :
    (criticalData (frameChartAt x q g f) (readLabels w f)).IsMorse j := by
  refine CriticalData.IsBeforeBirths.isMorse_of_not hd fun hfil ↦ ?_
  let U : Set (Canon.Bordism.Ambient (k + (n + 1))) :=
    {e | e.1 = 0 ∧ ((0 : Fin 0 → ℝ), e.2, x.2.2) ∈ σ.M}
  have hc := h.isFrameChart hG (U := U) (fun y hy ↦ ⟨rfl, hy⟩)
    ⟨hf'.linearIndependent, hf'.eq_zero⟩ hvert'
  obtain ⟨M, hMM, hf'M⟩ := h.exists_orthogonal_of_vertical hG hf hvert hf' hvert'
  refine hM.not_isInFiltration (Generation.isRegular_criticalData hc.contDiffAt_snd _) le_rfl ?_
  have hM' : Mᵀ * M = 1 := mul_eq_one_comm.1 hMM
  refine FramedFunctions.isInFiltration_of_isometry (e := Matrix.toLin'OfInv hMM hM')
    (fun u v ↦ ?_) (fun u v ↦ ?_) (fun u ↦ ?_) (fun a ↦ ?_) hfil
  · change (Mᵀ *ᵥ u) ⬝ᵥ (Mᵀ *ᵥ v) = _
    rw [dotProduct_mulVec, vecMul_mulVec, transpose_transpose, hMM, vecMul_one]
  · show _ = _
    rw [h.hessian_frameChartAt, h.hessian_frameChartAt, frameCoord_orthogonal hf'M,
      frameCoord_orthogonal hf'M]
    rfl
  · show iteratedDeriv 3 _ 0 = iteratedDeriv 3 _ 0
    simp only [last_frameChartAt, frameCoord_orthogonal hf'M, map_smul, mulVec_smul]
    rfl
  · show readLabels w f a = Mᵀ *ᵥ readLabels w f' a
    rw [hf'M, readLabels_combination, mulVec_mulVec, hM', one_mulVec]

/-- **The rows of a mark in every frame and chart** at a Morse point. -/
theorem markRows_eq (hh : ∀ u ∈ verticalSpace σ.M x, u.2 (Fin.natAdd k (Fin.last n)) = 0)
    {U : Set (Canon.Bordism.Ambient (k + (n + 1)))}
    (hU : ∀ e, e ∈ U ↔ e.1 = 0 ∧ ((0 : Fin 0 → ℝ), e.2, x.2.2) ∈ σ.M) {w : Mark k n} {j : ℕ}
    {f : Fin (n + 1) → Canon.Bordism.Ambient (n + 1)} (hf : IsOrthoFrame w.2.1 f)
    (hvert : ∀ i, ((0 : Fin 0 → ℝ), coordVector (f i)) ∈ verticalSpace σ.M x)
    (hM : (criticalData (frameChartAt x q g f) (readLabels w f)).IsMorse j) :
    markRows U (0, x.2.1) w j =
      coordRows f ((criticalData (frameChartAt x q g f) (readLabels w f)).framingRows j) := by
  have hU' : ∀ y, ((0 : Fin 0 → ℝ), y, x.2.2) ∈ σ.M → ((0 : ℕ → ℝ), y) ∈ U :=
    fun y hy ↦ (hU (0, y)).2 ⟨rfl, hy⟩
  have hfi : IsFrameIn k f := ⟨hf.linearIndependent, hf.eq_zero⟩
  have hc := h.isFrameChart hG hU' hfi hvert
  have h0 := h.chartSlope_centre hG hh
  unfold markRows
  split
  case isFalse hne => exact absurd ⟨(f, frameChartAt x q g f), hf, hc,
    h.fderiv_frameChartAt_zero h0⟩ hne
  case isTrue hex =>
    obtain ⟨hf', hc', -⟩ := hex.choose_spec
    set f' := hex.choose.1
    set c' := hex.choose.2
    have hvert' : ∀ i, ((0 : Fin 0 → ℝ), coordVector (f' i)) ∈ verticalSpace σ.M x :=
      coordVector_mem_verticalSpace (fun e he ↦ (hU e).1 he) hc'
    obtain ⟨M, hMM, hf'M⟩ := h.exists_orthogonal_of_vertical hG hf hvert hf' hvert'
    rw [CriticalData.framingRows_congr (J := criticalData (frameChartAt x q g f') (readLabels w f'))
      (h.hessian_eq_of_isFrameChart hG hh (fun e he ↦ (hU e).1 he) hc' _) rfl]
    have hreg := Generation.isRegular_criticalData hc.contDiffAt_snd (readLabels w f)
    have hreg' := Generation.isRegular_criticalData
      (h.isFrameChart hG hU' ⟨hf'.linearIndependent, hf'.eq_zero⟩ hvert').contDiffAt_snd
      (readLabels w f')
    have hlab : ∀ a, readLabels w f' a = M *ᵥ readLabels w f a :=
      fun a ↦ by rw [hf'M, readLabels_combination]
    have hrow : ∀ i, (criticalData (frameChartAt x q g f') (readLabels w f')).framingRows j i =
        M *ᵥ (criticalData (frameChartAt x q g f) (readLabels w f)).framingRows j i :=
      hM.framingRows_orthogonal hreg hreg' hMM
        (fun u v ↦ by rw [h.hessian_frameChartAt, h.hessian_frameChartAt,
          frameCoord_orthogonal hf'M, frameCoord_orthogonal hf'M]) hlab
    funext i
    have hMt : ∀ z : Coord (n + 1), Mᵀ *ᵥ (M *ᵥ z) = z := fun z ↦ by
      rw [mulVec_mulVec, mul_eq_one_comm.1 hMM, one_mulVec]
    simp only [coordRows, hrow]
    conv_rhs => rw [← hMt ((criticalData (frameChartAt x q g f) (readLabels w f)).framingRows j i)]
    rw [hf'M]
    simp only [coordVector_sum, Finset.smul_sum, mulVec, dotProduct, transpose_apply,
      Finset.sum_smul, smul_smul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by rw [mul_comm]

/-- **The rows vary continuously** along horizontal points of a chart which are Morse for their
marks. -/
theorem continuous_markRows {T : Type*} [TopologicalSpace T] {a : T → G} {s : T → ExtSimplex l}
    {w : T → Mark k n} {j : ℕ} (ha : Continuous a) (hs : Continuous s) (hw : Continuous w)
    (hdom : ∀ t, (a t, (s t).1) ∈ ball (q (x.1, x.2.1), x.2.2.1) ε)
    (hhor : ∀ t, ∀ u ∈ verticalSpace σ.M ((g (a t, (s t).1)).1, (g (a t, (s t).1)).2, s t),
      u.2 (Fin.natAdd k (Fin.last n)) = 0)
    {U : T → Set (Canon.Bordism.Ambient (k + (n + 1)))}
    (hU : ∀ t e, e ∈ U t ↔ e.1 = 0 ∧ ((0 : Fin 0 → ℝ), e.2, s t) ∈ σ.M)
    (hnew : ∀ t, HasFrameData (fun J ↦ J.IsBeforeBirths j) (U t) (0, (g (a t, (s t).1)).2) (w t) ∧
      ¬ HasFrameData (CriticalData.IsInFiltration j) (U t) (0, (g (a t, (s t).1)).2) (w t)) :
    Continuous fun t ↦ markRows (U t) (0, (g (a t, (s t).1)).2) (w t) j := by
  let e := Module.finBasisOfFinrankEq ℝ G hG
  have hb : Continuous fun t ↦ (a t, (s t).1) := ha.prodMk (continuous_subtype_val.comp hs)
  have hvel : Continuous fun t ↦ chartVelocity g (a t, (s t).1) :=
    (((contDiffOn_infty_iff_fderiv_of_isOpen
      isOpen_ball).1 h.contDiffOn).2.continuousOn.comp_continuous
      hb hdom).clm_comp continuous_const
  let y : T → Total 0 (k + (n + 1)) l := fun t ↦ ((g (a t, (s t).1)).1, (g (a t, (s t).1)).2, s t)
  have hqy : ∀ t, q ((y t).1, (y t).2.1) = a t := fun t ↦ h.proj_apply _ (hdom t)
  obtain ⟨u, hu, horth, hspan⟩ := exists_continuous_orthoFamily hw
    (u := fun t i ↦ (chartVelocity g (a t, (s t).1) (e i)).2)
    (continuous_pi fun i ↦ continuous_snd.comp (hvel.clm_apply continuous_const))
    fun t ↦ e.linearIndependent.map' (((LinearMap.snd ℝ (Fin 0 → ℝ) _).comp
      (chartVelocity g (a t, (s t).1)).toLinearMap)) (LinearMap.ker_eq_bot.2 fun z z' hz ↦ by
        rw [← h.proj_velocity (hdom t) z, ← h.proj_velocity (hdom t) z']
        exact congrArg q (Prod.ext (Subsingleton.elim _ _) hz))
  let f : T → Fin (n + 1) → Canon.Bordism.Ambient (n + 1) := fun t i ↦ framePoint k n (0, u t i)
  have hf : ∀ t, IsOrthoFrame (w t).2.1 (f t) := fun t ↦
    ⟨fun i j hj ↦ framePoint_fst_eq_zero _ hj, fun i j ↦ by
      simp only [f, coordVector_framePoint, horth]⟩
  have hfu : ∀ t i, coordVector (k := k) (f t i) = u t i := fun t i ↦ coordVector_framePoint _
  have hvert : ∀ t i, ((0 : Fin 0 → ℝ), coordVector (f t i)) ∈ verticalSpace σ.M (y t) :=
      fun t i ↦ by
    rw [hfu]
    have hmem : u t i ∈ verticalCoords σ.M (y t) := by
      refine Submodule.span_le.2 ?_ (hspan t i)
      rintro _ ⟨b, rfl⟩
      exact ⟨_, h.velocity_mem (hdom t) (e b), rfl⟩
    obtain ⟨p, hp, hpi⟩ := hmem
    rwa [← show p = ((0 : Fin 0 → ℝ), u t i) from Prod.ext (Subsingleton.elim _ _) hpi]
  let J : T → CriticalData (n + 1) := fun t ↦
    { criticalData (frameChartAt (y t) q g (f t)) (readLabels (w t) (f t)) with cubic := fun _ ↦ 0 }
  have hchart := fun t ↦ h.exists_recentre (hdom t)
  have hU' : ∀ t z, ((0 : Fin 0 → ℝ), z, s t) ∈ σ.M → ((0 : ℕ → ℝ), z) ∈ U t :=
    fun t z hz ↦ (hU t (0, z)).2 ⟨rfl, hz⟩
  have hmorse : ∀ t, (criticalData (frameChartAt (y t) q g (f t))
      (readLabels (w t) (f t))).IsMorse j := fun t ↦ by
    obtain ⟨δ', ε', h'⟩ := hchart t
    obtain ⟨f', hf', hfi', hvert', hM'⟩ :=
      h'.exists_isMorse_of_new hG (hhor t) (hU t) (hnew t).1 (hnew t).2
    have hfi : IsFrameIn k (f t) := ⟨(hf t).linearIndependent, (hf t).eq_zero⟩
    have hd := h'.data_of_hasDataAt hG (hU' t) hfi (hvert t) (h'.chartSlope_centre hG (hhor t))
      ((hnew t).1 _ (hf t))
    exact h'.isMorse_of_isMorse_frame hG (hf t) (hvert t) hf' hvert' hM' hd
  have hJ : Generation.IsContinuousFamily J := by
    refine ⟨fun t ↦ ?_, ?_, continuous_const, ?_⟩
    · obtain ⟨δ', ε', h'⟩ := hchart t
      have hr := Generation.isRegular_criticalData (h'.isFrameChart hG (hU' t)
        ⟨(hf t).linearIndependent, (hf t).eq_zero⟩ (hvert t)).contDiffAt_snd
          (readLabels (w t) (f t))
      exact ⟨hr.hessian_eq, hr.transpose_eq, fun r _ ↦ by simp [J]⟩
    · have hD : Continuous fun t ↦
          fderiv ℝ (chartSlope g (Fin.natAdd k (Fin.last n))) (a t, (s t).1) :=
        ((contDiffOn_infty_iff_fderiv_of_isOpen isOpen_ball).1
          (h.contDiffOn_chartSlope _)).2.continuousOn.comp_continuous hb hdom
      have hF : ∀ v, Continuous fun t ↦ frameCoord q (f t) v := fun v ↦ by
        simp only [frameCoord_apply, hfu]
        exact continuous_finsetSum _ fun i _ ↦ (q.continuous.comp (continuous_const.prodMk
          ((continuous_apply i).comp hu))).const_smul _
      refine continuous_matrix fun i i' ↦ ?_
      simp only [J, CriticalData.hessianMatrix, Matrix.of_apply]
      simp only [show ∀ t, ∀ u v, (criticalData (frameChartAt (y t) q g (f t))
          (readLabels (w t) (f t))).hessian u v = fderiv ℝ
            (chartSlope g (Fin.natAdd k (Fin.last n))) (a t, (s t).1)
              (frameCoord q (f t) u, 0) (frameCoord q (f t) v) from fun t u v ↦ by
        obtain ⟨δ', ε', h'⟩ := hchart t
        rw [h'.hessian_frameChartAt, hqy]]
      exact (hD.clm_apply ((hF _).prodMk continuous_const)).clm_apply (hF _)
    · refine continuous_pi fun b ↦ continuous_pi fun i ↦ ?_
      simp only [J, criticalData, readLabels, hfu, dotProduct]
      exact continuous_finsetSum _ fun c _ ↦ ((continuous_apply c).comp ((continuous_apply b).comp
        (continuous_fst.comp hw))).mul ((continuous_apply c).comp ((continuous_apply i).comp hu))
  have hmem : ∀ t, t ∈ {t | (J t).IsMorse j ∨ (J t).IsBirth j ∨
      ∃ i, i + 1 = j ∧ (J t).IsBirth i} := fun t ↦
    Or.inl (CriticalData.IsMorse.congr (J := criticalData (frameChartAt (y t) q g (f t))
      (readLabels (w t) (f t))) (J' := J t) rfl rfl (hmorse t))
  have heq : (fun t ↦ markRows (U t) (0, (g (a t, (s t).1)).2) (w t) j) =
      fun t ↦ coordRows (f t) ((J t).framingRows j) := funext fun t ↦ by
    obtain ⟨δ', ε', h'⟩ := hchart t
    rw [CriticalData.framingRows_congr (J' := J t)
      (J := criticalData (frameChartAt (y t) q g (f t)) (readLabels (w t) (f t))) rfl rfl]
    exact h'.markRows_eq hG (hhor t) (hU t) (hf t) (hvert t) (hmorse t)
  rw [heq]
  refine continuous_pi fun i ↦ ?_
  simp only [coordRows, hfu]
  have hr : Continuous fun t ↦ (J t).framingRows j i := continuous_iff_continuousAt.2 fun t ↦
    (hJ.continuousOn_framingRows i).continuousAt
      (Filter.mem_of_superset Filter.univ_mem fun t' _ ↦ hmem t')
  exact continuous_finsetSum _ fun b _ ↦
    (Continuous.comp' (continuous_apply b) hr).smul (Continuous.comp' (continuous_apply b) hu)

end IsSheetChart

end TangleGeneral.Higher
