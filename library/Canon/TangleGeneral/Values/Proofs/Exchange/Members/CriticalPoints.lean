import Canon.CobordismGeneral.Generation.Proofs.Forms.AxisCurve
import Canon.CobordismLow.DimensionTwo.Proofs.Framed.ChartJets
import Canon.TangleGeneral.Higher.Proofs.Charts.Coordinates
import Canon.TangleGeneral.Higher.Proofs.Classes.Frames
import Canon.TangleGeneral.Values.Proofs.Exchange.Members.Height

/-!
# Critical data at the points of a graph

Near a point of a set in the graph of a function of the horizontal coordinates the height is that
function.  So the height is critical in a chart of an orthonormal frame only where the derivative
of the function vanishes, the frame is then horizontal, and in the frame of the horizontal axes
the Hessian is the second derivative of the function.  Hence the class of such a point for
covectors read on the horizontal axes is that of the second derivative and, on its kernel, the
third derivative along the lines.

## Main definitions

* `TangleGeneral.Values.horizontalFrame j n`: the horizontal axes as vectors.

## Main results

* `TangleGeneral.Values.hasFrameData_of_graph`: the class of a point of a graph.
-/

open Set Filter Canon.Bordism CobordismGeneral HigherTangle
open TangleGeneral.Higher
open TangleGeneral.FramedFunctions (HasDataAt)
open scoped ContDiff Topology Matrix

noncomputable section

namespace TangleGeneral.Values

variable {j n : ℕ}

/-- The standard inner product of some coordinates. -/
def standardProduct (m : ℕ) : InnerProduct m :=
  ⟨1, Matrix.PosDef.one⟩

/-- Its value is the dot product. -/
theorem weightedDot_standardProduct {m : ℕ} (u v : Fin m → ℝ) :
    weightedDot (standardProduct m) u v = u ⬝ᵥ v := by
  simp [weightedDot, standardProduct]

/-- The horizontal axes of the plane as vectors. -/
def horizontalFrame (j n : ℕ) (a : Fin (n + 1)) : Canon.Bordism.Ambient (n + 1) :=
  prependTimesEquiv (j + 1) (n + 1) (0, Pi.single (horizontalAxis j a) 1)

/-- Their coordinates. -/
theorem coordVector_horizontalFrame (a : Fin (n + 1)) :
    coordVector (k := j + 1) (horizontalFrame j n a) = Pi.single (horizontalAxis j a) 1 := by
  simp [coordVector, horizontalFrame]

/-- Different horizontal axes are different directions. -/
theorem horizontalAxis_injective (j n : ℕ) : Function.Injective (horizontalAxis (n := n) j) :=
  fun a b h ↦ Fin.ext (by simpa [horizontalAxis] using h)

/-- They are orthonormal for the standard inner product. -/
theorem isOrthoFrame_horizontalFrame :
    IsOrthoFrame (k := j + 1) (standardProduct (j + 1 + (n + 1))) (horizontalFrame j n) where
  eq_zero a i hi := by simp [horizontalFrame, prependTimesEquiv_fst, not_lt.2 hi]
  weightedDot_eq a b := by
    simp [coordVector_horizontalFrame, weightedDot_standardProduct, Pi.single_apply,
      (horizontalAxis_injective j (n + 1)).eq_iff, eq_comm]

/-- A point with height zero is the combination of the horizontal axes. -/
theorem graphPoint_zero_eq_sum (x : Fin n → ℝ) :
    graphPoint j x 0 = ∑ a, x a • (Pi.single (horizontalAxis j a) 1 : Fin (j + 1 + n) → ℝ) := by
  funext i
  rcases lt_or_exists_horizontalAxis i with h | ⟨b, rfl⟩ | rfl
  · rw [graphPoint_of_lt _ _ h, Finset.sum_apply, Finset.sum_eq_zero fun a _ ↦ ?_]
    simp [Fin.ext_iff, horizontalAxis, show (i : ℕ) ≠ j + a by omega]
  · simp [Finset.sum_apply, Pi.single_apply, (horizontalAxis_injective j n).eq_iff]
  · rw [graphPoint_topAxis, Finset.sum_apply, Finset.sum_eq_zero fun a _ ↦ ?_]
    simp [Fin.ext_iff, horizontalAxis, topAxis,
      show n ≠ (a : ℕ) by omega]

/-- The vector of a point with height zero. -/
theorem framePoint_graphPoint (x : Fin (n + 1) → ℝ) :
    framePoint (j + 1) n (0, graphPoint j x 0) = ∑ a, x a • horizontalFrame j n a := by
  simp only [graphPoint_zero_eq_sum, framePoint, horizontalFrame,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd', map_sum, map_smul]
  rfl

variable {U : Set (Canon.Bordism.Ambient (j + 1 + (n + 1)))}
  {e : Canon.Bordism.Ambient (j + 1 + (n + 1))} {F : (Fin (n + 1) → ℝ) → ℝ}
  {f : Fin (n + 1) → Canon.Bordism.Ambient (n + 1)}
  {c : (Fin (n + 1) → ℝ) → Canon.Bordism.Ambient (n + 1)}

/-- The horizontal coordinates along a chart. -/
def chartShadow (j : ℕ) (c : (Fin (n + 1) → ℝ) → Canon.Bordism.Ambient (n + 1))
    (ξ : Fin (n + 1) → ℝ) : Fin (n + 1) → ℝ :=
  horizontal j (n + 1) (coordVector (k := j + 1) (c ξ))

/-- The differential of the coordinates along a chart is the frame. -/
theorem fderiv_coordVector {k : ℕ} {S : Set (Canon.Bordism.Ambient (n + 1))}
    {x : Canon.Bordism.Ambient (n + 1)} (hc : IsFrameChart S x f c) (w : Fin (n + 1) → ℝ) :
    fderiv ℝ (fun ξ ↦ coordVector (k := k) (c ξ)) 0 w =
      ∑ i, w i • coordVector (k := k) (f i) := by
  simp [(hasFDerivAt_coordVector hc).fderiv]

variable (hU : ∀ y ∈ U, y.2 = graphPoint j (horizontal j (n + 1) y.2)
  (F (horizontal j (n + 1) y.2))) (he : e.1 = 0)
  (hc : IsFrameChart (prependTimesEquiv (j + 1) (n + 1) '' U)
    (prependTimesEquiv (j + 1) (n + 1) e) f c)

include hU hc

/-- The coordinates along a chart are those of the graph. -/
theorem eventually_coordVector_eq :
    ∀ᶠ ξ in 𝓝 0, coordVector (k := j + 1) (c ξ) =
      graphPoint j (chartShadow j c ξ) (F (chartShadow j c ξ)) := by
  filter_upwards [hc.eventually_mem] with ξ ⟨y, hy, hyc⟩
  have hv : coordVector (k := j + 1) (c ξ) = y.2 := by simp [coordVector, ← hyc]
  simpa [chartShadow, hv] using hU y hy

/-- Near the point the height along a chart is the function. -/
theorem eventually_last_eq :
    (fun ξ ↦ (c ξ).2 (Fin.last n)) =ᶠ[𝓝 0] fun ξ ↦ F (chartShadow j c ξ) := by
  filter_upwards [eventually_coordVector_eq hU hc] with ξ hξ
  rw [← coordVector_natAdd (k := j + 1),
    show Fin.natAdd (j + 1) (Fin.last n) = topAxis j (n + 1) from
    Fin.ext (by simp [topAxis]; omega), hξ, graphPoint_topAxis]

omit hU in
/-- A chart is centred over the horizontal coordinates of its point. -/
theorem chartShadow_zero : chartShadow j c 0 = horizontal j (n + 1) e.2 := by
  simp [chartShadow, hc.apply_zero, coordVector]

omit hU in
/-- The shadow of a chart is smooth. -/
theorem contDiffAt_chartShadow : ContDiffAt ℝ ∞ (chartShadow j c) 0 :=
  (horizontal j (n + 1)).contDiff.contDiffAt.comp 0 (contDiffAt_coordVector hc)

omit hU in
/-- Its differential is the horizontal part of the frame. -/
theorem fderiv_chartShadow (w : Fin (n + 1) → ℝ) :
    fderiv ℝ (chartShadow j c) 0 w =
      horizontal j (n + 1) (∑ i, w i • coordVector (k := j + 1) (f i)) := by
  rw [← fderiv_coordVector hc]
  exact DFunLike.congr_fun ((horizontal j (n + 1)).hasFDerivAt.comp 0
    ((contDiffAt_coordVector (k := j + 1) hc).differentiableAt (by simp)).hasFDerivAt).fderiv w

/-- **At a critical point of the height along an orthonormal chart** the function is critical and
the frame is horizontal. -/
theorem fderiv_eq_zero_of_critical (hF : ContDiff ℝ ∞ F)
    (hf : IsOrthoFrame (k := j + 1) (standardProduct (j + 1 + (n + 1))) f)
    (hcrit : fderiv ℝ (fun ξ ↦ (c ξ).2 (Fin.last n)) 0 = 0) :
    fderiv ℝ F (horizontal j (n + 1) e.2) = 0 ∧
      ∀ i, f i ∈ Submodule.span ℝ (range (horizontalFrame j n)) := by
  set L := fderiv ℝ (chartShadow j c) 0
  have hx := ((contDiffAt_chartShadow hc).differentiableAt (by simp)).hasFDerivAt
  have hFd : HasFDerivAt F (fderiv ℝ F (horizontal j (n + 1) e.2)) (chartShadow j c 0) := by
    rw [chartShadow_zero hc]
    exact (hF.differentiable (by simp) _).hasFDerivAt
  have hcomp : (fderiv ℝ F (horizontal j (n + 1) e.2)).comp L = 0 :=
    (hFd.comp 0 hx).fderiv.symm.trans ((eventually_last_eq hU hc).fderiv_eq.symm.trans hcrit)
  have hgraph : ∀ w, ∑ i, w i • coordVector (k := j + 1) (f i) = graphPoint j (L w) 0 := by
    intro w
    rw [← fderiv_coordVector hc, Filter.EventuallyEq.fderiv_eq (eventually_coordVector_eq hU hc)]
    have hlin : HasFDerivAt (fun ξ ↦ graphPoint j (chartShadow j c ξ) (F (chartShadow j c ξ)))
        (ContinuousLinearMap.pi fun i ↦ if h : j ≤ (i : ℕ) ∧ (i : ℕ) < j + (n + 1) then
          (ContinuousLinearMap.proj (⟨i - j, by omega⟩ : Fin (n + 1))).comp L
        else if (i : ℕ) < j then 0 else (fderiv ℝ F (horizontal j (n + 1) e.2)).comp L) 0 := by
      refine hasFDerivAt_pi.2 fun i ↦ ?_
      simp only [graphPoint]
      split_ifs with h h'
      · exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) ↦ ℝ)
          ⟨i - j, by omega⟩).hasFDerivAt.comp 0 hx
      · exact hasFDerivAt_const _ _
      · exact hFd.comp 0 hx
    rw [hlin.fderiv]
    funext i
    simp only [ContinuousLinearMap.coe_pi', hcomp, graphPoint]
    split_ifs <;> simp
  have hinj : Function.Injective L := (injective_iff_map_eq_zero _).2 fun w hw ↦ funext fun i ↦ by
    have h0 := hgraph w
    rw [hw, graphPoint_zero_eq_sum] at h0
    simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero] at h0
    have h1 := congrArg (fun u ↦ weightedDot (standardProduct (j + 1 + (n + 1))) u
      (coordVector (k := j + 1) (f i))) h0
    simp only [weightedDot_sum_left, hf.weightedDot_eq] at h1
    simpa [weightedDot_standardProduct] using h1
  refine ⟨ContinuousLinearMap.ext fun y ↦ ?_, fun i ↦ ?_⟩
  · obtain ⟨w, rfl⟩ := LinearMap.surjective_of_injective (f := L.toLinearMap) hinj y
    exact DFunLike.congr_fun hcomp w
  · have h0 : coordVector (k := j + 1) (f i) = graphPoint j (L (Pi.single i 1)) 0 := by
      simpa [Pi.single_apply] using hgraph (Pi.single i 1)
    rw [← framePoint_coordVector (k := j + 1) (hf.eq_zero i), h0, framePoint_graphPoint]
    exact Submodule.sum_mem _ fun a _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span (mem_range_self a))

omit hU hc in
/-- The shadow of a chart of the horizontal axes has the identity as differential. -/
theorem fderiv_chartShadow_horizontalFrame
    (hch : IsFrameChart (prependTimesEquiv (j + 1) (n + 1) '' U)
      (prependTimesEquiv (j + 1) (n + 1) e) (horizontalFrame j n) c) (w : Fin (n + 1) → ℝ) :
    fderiv ℝ (chartShadow j c) 0 w = w := by
  rw [fderiv_chartShadow hch]
  simp only [coordVector_horizontalFrame, map_sum, map_smul]
  funext b
  simp [Finset.sum_apply, horizontal, Pi.single_apply,
    (horizontalAxis_injective j (n + 1)).eq_iff]

omit hc in
/-- The Hessian in a chart of the horizontal axes is the second derivative of the function. -/
theorem hessian_criticalData_horizontal (hF : ContDiff ℝ ∞ F)
    (hch : IsFrameChart (prependTimesEquiv (j + 1) (n + 1) '' U)
      (prependTimesEquiv (j + 1) (n + 1) e) (horizontalFrame j n) c)
    (hd : fderiv ℝ F (horizontal j (n + 1) e.2) = 0) {L : Type} (a : L)
    (u w : Fin (n + 1) → ℝ) :
    (criticalData c a).hessian u w =
      fderiv ℝ (fderiv ℝ F) (horizontal j (n + 1) e.2) u w := by
  have hx := fderiv_chartShadow_horizontalFrame hch
  have hs : ContDiffAt ℝ ∞ (fun ξ ↦ F (chartShadow j c ξ)) 0 :=
    hF.contDiffAt.comp 0 (contDiffAt_chartShadow hch)
  show fderiv ℝ (fun ξ ↦ fderiv ℝ (fun η ↦ (c η).2 (Fin.last n)) ξ w) 0 u = _
  have he : (fun ξ ↦ fderiv ℝ (fun η ↦ (c η).2 (Fin.last n)) ξ w) =ᶠ[𝓝 0]
      fun ξ ↦ fderiv ℝ (fun η ↦ F (chartShadow j c η)) ξ w :=
    (eventually_last_eq hU hch).fderiv.mono fun ξ hξ ↦ DFunLike.congr_fun hξ w
  rw [he.fderiv_eq]
  have hd2 : DifferentiableAt ℝ (fderiv ℝ fun ξ ↦ F (chartShadow j c ξ)) 0 :=
    (hs.fderiv_right (m := 1) (WithTop.coe_le_coe.2 le_top)).differentiableAt (by simp)
  rw [fderiv_clm_apply hd2 (differentiableAt_const w)]
  simp only [fderiv_fun_const, Pi.zero_apply, ContinuousLinearMap.comp_zero, zero_add,
    ContinuousLinearMap.flip_apply]
  rw [show (fun ξ ↦ F (chartShadow j c ξ)) = F ∘ chartShadow j c from rfl,
    CobordismLow.DimensionTwo.Framed.fderiv_fderiv_comp_of_fderiv_eq_zero
      (hF.contDiffAt.of_le (WithTop.coe_le_coe.2 le_top))
      ((contDiffAt_chartShadow hch).of_le (WithTop.coe_le_coe.2 le_top))
      (by rwa [chartShadow_zero hch]), hx, hx, chartShadow_zero hch]

omit hc in
/-- On the kernel of the Hessian the cubic term in a chart of the horizontal axes is the third
derivative of the function along the line. -/
theorem cubic_criticalData_horizontal (hF : ContDiff ℝ ∞ F)
    (hch : IsFrameChart (prependTimesEquiv (j + 1) (n + 1) '' U)
      (prependTimesEquiv (j + 1) (n + 1) e) (horizontalFrame j n) c)
    (hd : fderiv ℝ F (horizontal j (n + 1) e.2) = 0) {L : Type} (a : L) {u : Fin (n + 1) → ℝ}
    (hu : fderiv ℝ (fderiv ℝ F) (horizontal j (n + 1) e.2) u = 0) :
    (criticalData c a).cubic u =
      iteratedDeriv 3 (fun r : ℝ ↦ F (horizontal j (n + 1) e.2 + r • u)) 0 := by
  have htend : Tendsto (fun r : ℝ ↦ r • u) (𝓝 0) (𝓝 0) := by
    simpa using (show Continuous fun r : ℝ ↦ r • u by fun_prop).tendsto 0
  show iteratedDeriv 3 (fun r : ℝ ↦ (c (r • u)).2 (Fin.last n)) 0 = _
  have hev : (fun r : ℝ ↦ (c (r • u)).2 (Fin.last n)) =ᶠ[𝓝 0]
      fun r ↦ F (chartShadow j c (r • u)) := htend.eventually (eventually_last_eq hU hch)
  rw [hev.iteratedDeriv_eq 3]
  have hF3 : ContDiff ℝ 3 F := hF.of_le (WithTop.coe_le_coe.2 le_top)
  have hT : HasFDerivAt (chartShadow j c) (fderiv ℝ (chartShadow j c) 0) 0 :=
    ((contDiffAt_chartShadow hch).differentiableAt (by simp)).hasFDerivAt
  have h₁ := CobordismGeneral.Sites.iteratedDeriv_three_comp_curve (f := F)
    (c := fun r : ℝ ↦ chartShadow j c (r • u)) (r := 0) (w := u) hF3.contDiffAt
    (ContDiffAt.comp (g := chartShadow j c) (f := fun r : ℝ ↦ r • u) 0
      (by simpa using (contDiffAt_chartShadow hch).of_le (m := 3) (WithTop.coe_le_coe.2 le_top))
      (contDiff_id.smul contDiff_const).contDiffAt)
    ((hT.comp_hasDerivAt_of_eq 0 ((hasDerivAt_id (0 : ℝ)).smul_const u) (by simp)).deriv.trans
      (by simp [fderiv_chartShadow_horizontalFrame hch]))
    (by simpa [chartShadow_zero hch] using hd) (by simpa [chartShadow_zero hch] using hu)
  have h₂ := CobordismGeneral.Sites.iteratedDeriv_three_comp_curve (f := F)
    (c := fun r : ℝ ↦ horizontal j (n + 1) e.2 + r • u) (r := 0) (w := u) hF3.contDiffAt
    (contDiff_const.add (contDiff_id.smul contDiff_const)).contDiffAt
    ((((hasDerivAt_id (0 : ℝ)).smul_const u).const_add _).deriv.trans (one_smul ℝ u))
    (by simpa using hd) (by simpa using hu)
  simp only [zero_smul, add_zero, chartShadow_zero hch] at h₁ h₂
  exact h₁.trans h₂.symm

omit hc in
/-- **The class of a point of a graph** for the standard inner product is read off the
second derivative of the function and, on its kernel, the third along the lines, with the
covectors on the horizontal axes, where the function is critical. -/
theorem hasFrameData_of_graph (hF : ContDiff ℝ ∞ F) {i : ℕ} {w : Mark (j + 1) n}
    (hw : w.2.1 = standardProduct _)
    (hQ : fderiv ℝ F (horizontal j (n + 1) e.2) = 0 → ∀ J : CriticalData (n + 1),
      (∀ u v, J.hessian u v = fderiv ℝ (fderiv ℝ F) (horizontal j (n + 1) e.2) u v) →
      (∀ a b, J.label a b = w.1 a (horizontalAxis j b)) → J.IsRegular →
      (∀ u, fderiv ℝ (fderiv ℝ F) (horizontal j (n + 1) e.2) u = 0 → J.cubic u =
        iteratedDeriv 3 (fun r : ℝ ↦ F (horizontal j (n + 1) e.2 + r • u)) 0) →
      CriticalData.IsInFiltration i J) :
    HasFrameData (CriticalData.IsInFiltration i) U e w := by
  intro f' hf' c' hc' hcrit
  rw [hw] at hf'
  obtain ⟨hd, hspan⟩ := fderiv_eq_zero_of_critical hU hc' hF hf' hcrit
  obtain ⟨M, hM, rfl⟩ :=
    (isOrthoFrame_horizontalFrame (j := j) (n := n)).exists_orthogonal hf' hspan
  have h : HasDataAt (CriticalData.IsInFiltration i) (prependTimesEquiv (j + 1) (n + 1) '' U)
      (prependTimesEquiv (j + 1) (n + 1) e)
      (horizontalFrame j n, readLabels w (horizontalFrame j n)) :=
    fun c hc _ ↦ hQ hd _ (hessian_criticalData_horizontal hU hF hc hd _) (fun a b ↦ by
      simp [criticalData, readLabels, coordVector_horizontalFrame])
      (Generation.isRegular_criticalData hc.contDiffAt_snd _)
      fun _ ↦ cubic_criticalData_horizontal hU hF hc hd _
  have h' := FramedFunctions.HasDataAt.orthogonal hM h
  rw [← readLabels_combination] at h'
  exact h' c' hc' hcrit

end TangleGeneral.Values
