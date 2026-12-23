import Canon.TangleGeneral.Higher.Proofs.Members.Points
import Canon.TangleGeneral.Higher.Proofs.Morse.Straight.StagedPath

/-!
# The data of a graph at its centre

In a frame chart a critical point of the last time of a parametrised sheet lies over a critical
point of the height, the frame is the differential of the parametrisation read by the chart, and
the Hessian is the second differential of the height read in the same way.  For the graph of a
saddle the only critical point is the centre, with the tangent plane of the frame and the tilt.

## Main results

* `TangleGeneral.Higher.exists_criticalData_of_parametrisation`: the data in a chart of a sheet.
* `TangleGeneral.Higher.SaddleGraph.exists_criticalData_centre`: those of a graph at its centre.
-/

open Set Filter Canon.Bordism HigherBord CobordismGeneral
open scoped ContDiff Topology Matrix

noncomputable section

-- The second derivative is valued in a space of linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

variable {k n j l : ℕ} {S : Set (Canon.Bordism.Ambient (n + 1))}
  {x : Canon.Bordism.Ambient (n + 1)} {f : Fin (n + 1) → Canon.Bordism.Ambient (n + 1)}
  {c : (Fin (n + 1) → ℝ) → Canon.Bordism.Ambient (n + 1)}

/-- **The data of a parametrised sheet at a critical point in a chart**: the point lies over a
critical point of the height, and the frame and the Hessian are the differentials read by the
chart. -/
theorem exists_criticalData_of_parametrisation {P : (Fin (n + 1) → ℝ) → Fin (k + (n + 1)) → ℝ}
    {A : (Fin (k + (n + 1)) → ℝ) → Fin (n + 1) → ℝ} (hP : ContDiff ℝ ∞ P)
    (hA : ContDiff ℝ ∞ A) (hAP : ∀ τ, A (P τ) = τ)
    (hS : ∀ y ∈ S, ∃ τ, coordVector (k := k) y = P τ) {w : Mark k n} (hf : IsOrthoFrame w.2.1 f)
    (hc : IsFrameChart S x f c) (hcrit : fderiv ℝ (fun ξ ↦ (c ξ).2 (Fin.last n)) 0 = 0)
    {L : Type} (a : L) :
    ∃ (τ₀ : Fin (n + 1) → ℝ) (E : (Fin (n + 1) → ℝ) ≃ₗ[ℝ] (Fin (n + 1) → ℝ)),
      coordVector (k := k) x = P τ₀ ∧ fderiv ℝ (fun τ ↦ P τ (Fin.last (k + n))) τ₀ = 0 ∧
      (∀ u, ∑ i, u i • coordVector (k := k) (f i) = fderiv ℝ P τ₀ (E u)) ∧
      ∀ u v, (criticalData c a).hessian u v =
        fderiv ℝ (fderiv ℝ fun τ ↦ P τ (Fin.last (k + n))) τ₀ (E u) (E v) := by
  set D := ∑ i, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) ↦ ℝ) i).smulRight
    (coordVector (k := k) (f i)) with hD
  let y : (Fin (n + 1) → ℝ) → Fin (k + (n + 1)) → ℝ := fun ξ ↦ coordVector (k := k) (c ξ)
  let g : (Fin (n + 1) → ℝ) → ℝ := fun τ ↦ P τ (Fin.last (k + n))
  let T : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) := fun ξ ↦ A (y ξ)
  have hy : HasFDerivAt y D 0 := hasFDerivAt_coordVector hc
  have hT : HasFDerivAt T ((fderiv ℝ A (y 0)).comp D) 0 :=
    ((hA.differentiable (by simp)) (y 0)).hasFDerivAt.comp 0 hy
  have hT2 : ContDiffAt ℝ 2 T 0 :=
    (hA.contDiffAt.comp 0 (contDiffAt_coordVector hc)).of_le (WithTop.coe_le_coe.2 le_top)
  have hg : ContDiff ℝ ∞ g := (contDiff_apply ℝ ℝ (Fin.last (k + n))).comp hP
  have hg2 : ContDiff ℝ 2 g := hg.of_le (WithTop.coe_le_coe.2 le_top)
  have hyP : ∀ᶠ ξ in 𝓝 0, y ξ = P (T ξ) := hc.eventually_mem.mono fun ξ hξ ↦ by
    obtain ⟨τ, hτ⟩ := hS _ hξ
    show y ξ = P (A (y ξ))
    rw [show y ξ = P τ from hτ, hAP]
  have hDu : ∀ u, D u = fderiv ℝ P (T 0) (fderiv ℝ A (y 0) (D u)) :=
    DFunLike.congr_fun (hy.unique ((((hP.differentiable (by simp)) (T 0)).hasFDerivAt.comp 0
      hT).congr_of_eventuallyEq hyP))
  have hinj : Function.Injective ((fderiv ℝ A (y 0)).comp D).toLinearMap := by
    refine (injective_iff_map_eq_zero _).2 fun u hu ↦ eq_zero_of_coordVector hf ?_
    have h := hDu u
    rw [show fderiv ℝ A (y 0) (D u) = 0 from hu] at h
    simpa [hD] using h
  let E := LinearEquiv.ofBijective _ ⟨hinj, LinearMap.injective_iff_surjective.1 hinj⟩
  have hE : ∀ u, E u = fderiv ℝ A (y 0) (D u) := fun _ ↦ rfl
  have hheight : (fun ξ ↦ (c ξ).2 (Fin.last n)) =ᶠ[𝓝 0] g ∘ T := hyP.mono fun ξ hξ ↦ by
    show (c ξ).2 (Fin.last n) = P (T ξ) (Fin.last (k + n))
    rw [← hξ, ← coordVector_natAdd (k := k) (c ξ) (Fin.last n), Fin.natAdd_last]
  have hg₁ : fderiv ℝ g (T 0) = 0 := by
    refine ContinuousLinearMap.ext fun v ↦ ?_
    obtain ⟨u, rfl⟩ := E.surjective v
    have h := DFunLike.congr_fun hcrit u
    rw [hheight.fderiv_eq, fderiv_comp 0 (hg.differentiable (by simp) _) hT.differentiableAt,
      hT.fderiv] at h
    exact h
  refine ⟨T 0, E, ?_, hg₁, fun u ↦ ?_, fun u v ↦ ?_⟩
  · rw [← hc.apply_zero]
    exact hyP.self_of_nhds
  · rw [hE, ← hDu]
    simp [hD]
  · show fderiv ℝ (fun ξ ↦ fderiv ℝ (fun η ↦ (c η).2 (Fin.last n)) ξ v) 0 u = _
    have hev : (fun ξ ↦ fderiv ℝ (fun η ↦ (c η).2 (Fin.last n)) ξ v) =ᶠ[𝓝 0]
        fun ξ ↦ fderiv ℝ (g ∘ T) ξ v :=
      hheight.fderiv.mono fun ξ h ↦ congrArg (fun F : (Fin (n + 1) → ℝ) →L[ℝ] ℝ ↦ F v) h
    rw [hev.fderiv_eq, fderiv_clm_apply ((((hg2.contDiffAt.comp 0 hT2).fderiv_right (m := 1)
        (by norm_num))).differentiableAt (by simp)) (differentiableAt_const v)]
    simp only [fderiv_fun_const, Pi.zero_apply, ContinuousLinearMap.comp_zero, zero_add,
      ContinuousLinearMap.flip_apply]
    rw [FramedFunctions.fderiv_fderiv_comp hg2.contDiffAt hT2, hT.fderiv, hg₁]
    simp [hE, g]

namespace SaddleGraph

variable (Γ : SaddleGraph k n j l) (s : ExtSimplex l)

/-- **The data of a graph at its centre**: a critical point of a chart is over the centre, the
frame lies in the tangent plane there and the Hessian is that at the centre. -/
theorem exists_criticalData_centre (hS : ∀ y ∈ S, ∃ v, coordVector (k := k) y = Γ.point v s)
    {w : Mark k n} (hf : IsOrthoFrame w.2.1 f) (hc : IsFrameChart S x f c)
    (hcrit : fderiv ℝ (fun ξ ↦ (c ξ).2 (Fin.last n)) 0 = 0) {L : Type} (a : L) :
    ∃ E : (Fin (n + 1) → ℝ) ≃ₗ[ℝ] (Fin (n + 1) → ℝ), coordVector (k := k) x = Γ.centre s ∧
      (∀ u, ∑ i, u i • coordVector (k := k) (f i) =
        (Γ.planeMatrix s + Γ.tiltMatrix s) *ᵥ E u) ∧
      ∀ u v, (criticalData c a).hessian u v = E u ⬝ᵥ Γ.hessianMatrix s *ᵥ E v := by
  have hP : ContDiff ℝ ∞ fun v ↦ Γ.point v s := by
    simpa [Function.comp_def, toSimplex_val] using
      Γ.contDiff_point.comp (contDiff_id.prodMk (contDiff_const (c := s.1)))
  have hA : ContDiff ℝ ∞ fun y ↦ Γ.coord y s :=
    (leftInverse (Γ.frame s)).contDiff.comp (contDiff_id.sub contDiff_const)
  have hlast : (fun v ↦ Γ.point v s (Fin.last (k + n))) =
      fun v ↦ Γ.centre s (Fin.last (k + n)) + Γ.height s v := funext fun v ↦ Γ.point_last v s
  have hd : fderiv ℝ (fun v ↦ Γ.point v s) 0 = Γ.frame s + Γ.restSlope 0 s :=
    (((Γ.frame s).hasFDerivAt.const_add (Γ.centre s)).add (Γ.hasFDerivAt_rest 0 s)).fderiv
  obtain ⟨τ₀, E, hx, hcr, hframe, hH⟩ := exists_criticalData_of_parametrisation hP hA
    (fun v ↦ Γ.coord_point v s) hS hf hc hcrit a
  obtain rfl : τ₀ = 0 := by
    rw [hlast, fderiv_const_add] at hcr
    exact (Γ.fderiv_height_eq_zero_iff s τ₀).1 hcr
  refine ⟨E, hx.trans (Γ.point_zero s), fun u ↦ ?_, fun u v ↦ ?_⟩
  · rw [hframe, hd, Matrix.add_mulVec, planeMatrix, tiltMatrix, LinearMap.toMatrix'_mulVec,
      LinearMap.toMatrix'_mulVec]
    rfl
  · have hconst : (fderiv ℝ fun v ↦ Γ.centre s (Fin.last (k + n)) + Γ.height s v) =
        fderiv ℝ (Γ.height s) := funext fun v ↦ fderiv_const_add (Γ.centre s (Fin.last (k + n)))
    rw [hH, ← matrixForm_apply, matrixForm_hessianMatrix, hlast, hconst]
    rfl

end SaddleGraph

end TangleGeneral.Higher

end
