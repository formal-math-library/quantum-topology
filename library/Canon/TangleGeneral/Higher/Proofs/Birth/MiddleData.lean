import Canon.TangleGeneral.Higher.Proofs.Birth.AxisData
import Canon.TangleGeneral.Higher.Proofs.Birth.Canonical
import Canon.TangleGeneral.Higher.Proofs.Charts.Marked

/-!
# The middle of a step along a birth chart

At a point of a family with an aligned birth chart the Hessian of the height in the charts of any
frame is the second differential of the height of the birth chart, read in the coordinates of the
frame.  So, where the mark has data allowed at the end of the step of index `p + 1`, they are in
the middle of the step exactly when the profile is not degenerate at the point, and in the step
before exactly when it has a minimum there.  Away from the critical points of the profile on the
axis there is no critical chart, so nothing is asked.

## Main results

* `TangleGeneral.Higher.IsBirthChart.exists_hessian_eq`: the Hessian in the chart of a frame.
* `TangleGeneral.Higher.IsBirthChart.hasFrameData_middle_iff`,
  `hasFrameData_old_iff`: the two classes along the chart.
-/

open Set Filter Canon.Bordism HigherBord CobordismGeneral
open TangleGeneral.FramedFunctions (HasDataAt IsFrameIn)
open CobordismGeneral (IsAxisFunction axisRestriction)
open scoped ContDiff Topology Matrix

noncomputable section

-- The third derivative is valued in a space of iterated linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

variable {k n l : ℕ} {p : Fin (n + 1)} {K : Fin (k + (n + 1)) → ℕ}
  {σ : PBordSimplex 0 (n + 1) (k + (n + 1)) K l} {M : Set (Total 0 (k + (n + 1)) l)}
  {dom : Set ((Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ))}
  {φ : (Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ) → Fin (k + (n + 1)) → ℝ}
  {F : (Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ) → ℝ}
  {sh : ℝ × (Fin (l + 1) → ℝ) → Fin (n + 1) → ℝ} {x : Fin (n + 1) → ℝ} {s : ExtSimplex l}
  {U : Set (Canon.Bordism.Ambient (k + (n + 1)))}

namespace IsBirthChart

variable (h : IsBirthChart p M dom φ F sh) (hM : M ⊆ σ.M) (hx : (x, s.1) ∈ dom)
  (hU : ∀ e, e ∈ U ↔ e.1 = 0 ∧ ((0 : Fin 0 → ℝ), e.2, s) ∈ σ.M)
include h hM hx

/-- Where the height of the chart is critical the point is horizontal. -/
theorem horizontal_of_critical (hcrit : fderiv ℝ (fun y ↦ F (y, s.1)) x = 0) :
    ∀ u ∈ verticalSpace σ.M ((0 : Fin 0 → ℝ), φ (x, s.1), s),
      u.2 (Fin.natAdd k (Fin.last n)) = 0 := by
  intro u hu
  have hu' : u.2 ∈ verticalCoords σ.M ((0 : Fin 0 → ℝ), φ (x, s.1), s) := ⟨u, hu, rfl⟩
  rw [h.verticalCoords_eq_range hM hx] at hu'
  obtain ⟨v, hv⟩ := hu'
  rw [← hv, Fin.natAdd_last]
  show fderiv ℝ (fun y ↦ φ (y, s.1)) x v (Fin.last (k + n)) = 0
  rw [h.fderiv_coord hx (r := Fin.last (k + n)) (f := fun y ↦ F (y, s.1))
    (fun y hy ↦ h.last_eq _ hy) v, hcrit]
  rfl

include hU

/-- **The Hessian in the chart of a frame** at a critical point of the birth chart is the second
differential of its height, read in the coordinates of the frame. -/
theorem exists_hessian_eq (hcrit : fderiv ℝ (fun y ↦ F (y, s.1)) x = 0)
    {f : Fin (n + 1) → Canon.Bordism.Ambient (n + 1)} (hf : IsFrameIn k f)
    (hvert : ∀ i, ((0 : Fin 0 → ℝ), coordVector (f i)) ∈
      verticalSpace σ.M ((0 : Fin 0 → ℝ), φ (x, s.1), s)) :
    ∃ (N : Fin (n + 1) → Fin (n + 1) → ℝ)
      (c₀ : (Fin (n + 1) → ℝ) → Canon.Bordism.Ambient (n + 1)), LinearIndependent ℝ N ∧
      IsFrameChart (prependTimesEquiv k (n + 1) '' U)
        (prependTimesEquiv k (n + 1) (0, φ (x, s.1))) f c₀ ∧
      fderiv ℝ (fun ξ ↦ (c₀ ξ).2 (Fin.last n)) 0 = 0 ∧
      ∀ (c : (Fin (n + 1) → ℝ) → Canon.Bordism.Ambient (n + 1)),
        IsFrameChart (prependTimesEquiv k (n + 1) '' U)
          (prependTimesEquiv k (n + 1) (0, φ (x, s.1))) f c →
        ∀ {L : Type} (a : L) u w, (criticalData c a).hessian u w =
          fderiv ℝ (fderiv ℝ fun y ↦ F (y, s.1)) x (frameMap N u) (frameMap N w) := by
  set D := fderiv ℝ (fun y ↦ φ (y, s.1)) x with hD
  set z : Total 0 (k + (n + 1)) l := ((0 : Fin 0 → ℝ), φ (x, s.1), s) with hz
  have hzM : z ∈ σ.M := hM ((h.mem_iff _ s).2 ⟨x, hx, rfl⟩)
  obtain ⟨L₀, hL₀⟩ := LinearMap.exists_leftInverse_of_injective D.toLinearMap
    (LinearMap.ker_eq_bot.2 (h.injective_fderiv _ hx))
  let L : (Fin (k + (n + 1)) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ) := L₀.toContinuousLinearMap
  have hL : ∀ v, L (D v) = v := fun v ↦ LinearMap.congr_fun hL₀ v
  have hV := h.verticalCoords_eq_range hM hx
  have hDL : ∀ u ∈ verticalSpace σ.M z, D (L u.2) = u.2 := fun u hu ↦ by
    obtain ⟨v, hv⟩ : u.2 ∈ LinearMap.range D.toLinearMap := hV ▸ ⟨u, hu, rfl⟩
    change D v = u.2 at hv
    rw [← hv, hL]
  let N : Fin (n + 1) → Fin (n + 1) → ℝ := fun i ↦ L (coordVector (f i))
  have hDN : ∀ i, D (N i) = coordVector (f i) := fun i ↦ hDL _ (hvert i)
  have hN : LinearIndependent ℝ N := Fintype.linearIndependent_iff.2 fun c hc i ↦ by
    have h0 := congrArg (fun v ↦ framePoint k n ((0 : Fin 0 → ℝ), D v)) hc
    simp only [map_sum, map_smul, hDN, map_zero] at h0
    rw [show ((0 : Fin 0 → ℝ), ∑ a, c a • coordVector (k := k) (f a)) =
      ∑ a, c a • ((0 : Fin 0 → ℝ), coordVector (k := k) (f a)) from
        Prod.ext (Subsingleton.elim _ _) (by simp [Prod.snd_sum])] at h0
    simp only [map_sum, map_smul, framePoint_coordVector (hf.2 _),
      show ((0 : Fin 0 → ℝ), (0 : Fin (k + (n + 1)) → ℝ)) = 0 from rfl, map_zero] at h0
    exact Fintype.linearIndependent_iff.1 hf.1 c h0 i
  have hFs : ContDiff ℝ ∞ fun y ↦ F (y, s.1) :=
    h.contDiff_height.comp (contDiff_id.prodMk contDiff_const)
  let γ : (Fin (n + 1) → ℝ) → (Fin 0 → ℝ) × (Fin (k + (n + 1)) → ℝ) := fun ξ ↦
    (0, φ (x + frameMap N ξ, s.1))
  let c₀ : (Fin (n + 1) → ℝ) → Canon.Bordism.Ambient (n + 1) := fun ξ ↦ framePoint k n (γ ξ)
  have hline : ContDiff ℝ ∞ fun ξ ↦ x + frameMap N ξ := contDiff_const.add (frameMap N).contDiff
  have hdom : ∀ᶠ ξ in 𝓝 (0 : Fin (n + 1) → ℝ), (x + frameMap N ξ, s.1) ∈ dom :=
    (hline.continuous.tendsto' 0 x (by simp)).eventually (h.eventually_mem hx)
  have hγc : ContDiffAt ℝ ∞ γ 0 := contDiffAt_const.prodMk
    (ContDiffAt.comp (g := fun y ↦ φ (y, s.1)) (0 : Fin (n + 1) → ℝ)
      (show ContDiffAt ℝ ∞ (fun y ↦ φ (y, s.1)) (x + frameMap N 0) by
        simpa using h.contDiffAt_slice hx) hline.contDiffAt)
  have hγd : HasFDerivAt γ ((ContinuousLinearMap.inr ℝ (Fin 0 → ℝ) _).comp
      (D.comp (frameMap N))) 0 := by
    have hφ : HasFDerivAt (fun y ↦ φ (y, s.1)) D (x + frameMap N 0) := by
      simpa [hD] using ((h.contDiffAt_slice hx).differentiableAt (by simp)).hasFDerivAt
    exact ((hasFDerivAt_const (0 : Fin 0 → ℝ) _).prodMk
      (hφ.comp 0 ((frameMap N).hasFDerivAt.const_add x))).congr_fderiv
        (ContinuousLinearMap.ext fun u ↦ rfl)
  have hcomb : ∀ u, framePoint k n ((0 : Fin 0 → ℝ), D (frameMap N u)) =
      ∑ i, u i • f i := fun u ↦ by
    rw [show ((0 : Fin 0 → ℝ), D (frameMap N u)) =
      ∑ i, u i • ((0 : Fin 0 → ℝ), coordVector (k := k) (f i)) from
        Prod.ext (Subsingleton.elim _ _) (by simp [frameMap_apply, hDN, Prod.snd_sum])]
    simp only [map_sum, map_smul, framePoint_coordVector (hf.2 _)]
  let T : (Fin 0 → ℝ) × (Fin (k + (n + 1)) → ℝ) →L[ℝ] Fin (n + 1) → ℝ :=
    (ContinuousLinearMap.snd ℝ (ℕ → ℝ) (Fin (n + 1) → ℝ)).comp (framePoint k n)
  let S : ℕ → ((Fin 0 → ℝ) × (Fin (k + (n + 1)) → ℝ) →L[ℝ] ℝ) := fun j ↦
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ℕ ↦ ℝ) j).comp
      (ContinuousLinearMap.fst ℝ (ℕ → ℝ) (Fin (n + 1) → ℝ))).comp (framePoint k n)
  have hc₀ : IsFrameChart (prependTimesEquiv k (n + 1) '' U)
      (prependTimesEquiv k (n + 1) (0, φ (x, s.1))) f c₀ := by
    refine ⟨by simp [c₀, γ, framePoint], ?_, fun j ↦ (S j).contDiff.contDiffAt.comp 0 hγc,
      T.contDiff.contDiffAt.comp 0 hγc, fun j w ↦ ?_, fun w ↦ ?_⟩
    · filter_upwards [hdom] with ξ hξ
      exact ⟨(0, φ (x + frameMap N ξ, s.1)),
        (hU _).2 ⟨rfl, hM ((h.mem_iff _ s).2 ⟨_, hξ, rfl⟩)⟩, rfl⟩
    · refine (DFunLike.congr_fun ((S j).hasFDerivAt.comp 0 hγd).fderiv w).trans ?_
      show (framePoint k n ((0 : Fin 0 → ℝ), D (frameMap N w))).1 j = _
      rw [hcomb]
      simp [Prod.fst_sum, Finset.sum_apply]
    · refine (DFunLike.congr_fun (T.hasFDerivAt.comp 0 hγd).fderiv w).trans ?_
      show (framePoint k n ((0 : Fin 0 → ℝ), D (frameMap N w))).2 = _
      rw [hcomb]
      simp [Prod.snd_sum]
  have hlast : (fun ξ ↦ (c₀ ξ).2 (Fin.last n)) =ᶠ[𝓝 0] fun ξ ↦ F (x + frameMap N ξ, s.1) :=
    hdom.mono fun ξ hξ ↦ (framePoint_last _).trans (by
      simpa [γ, Fin.natAdd_last] using h.last_eq _ hξ)
  have hder : ∀ ξ, fderiv ℝ (fun η ↦ F (x + frameMap N η, s.1)) ξ =
      (fderiv ℝ (fun y ↦ F (y, s.1)) (x + frameMap N ξ)).comp (frameMap N) := fun ξ ↦
    (((hFs.differentiable (by simp)) _).hasFDerivAt.comp ξ
      ((frameMap N).hasFDerivAt.const_add x)).fderiv
  refine ⟨N, c₀, hN, hc₀, ?_, fun c hc {L'} a u w ↦ ?_⟩
  · rw [hlast.fderiv_eq, hder, map_zero, add_zero, hcrit, ContinuousLinearMap.zero_comp]
  let q := L.comp (ContinuousLinearMap.snd ℝ (Fin 0 → ℝ) (Fin (k + (n + 1)) → ℝ))
  have hq : Function.Bijective (q.toLinearMap.domRestrict (verticalSpace σ.M z)) := by
    refine ⟨fun u₁ u₂ he ↦ Subtype.ext (Prod.ext (Subsingleton.elim _ _) ?_), fun v ↦ ?_⟩
    · rw [← hDL _ u₁.2, ← hDL _ u₂.2]
      exact congrArg D he
    · obtain ⟨u, hu, huv⟩ : D v ∈ verticalCoords σ.M z := hV ▸ ⟨v, rfl⟩
      exact ⟨⟨u, hu⟩, show L u.2 = v by rw [show u.2 = D v from huv, hL]⟩
  obtain ⟨δ, ε, g, hg⟩ := exists_isSheetChart σ hzM q hq
  have hG : Module.finrank ℝ (Fin (n + 1) → ℝ) = n + 1 := Module.finrank_fin_fun ℝ
  have hh := h.horizontal_of_critical hM hx hcrit
  rw [hg.hessian_eq_of_isFrameChart hG hh (fun e he ↦ (hU e).1 he) hc a,
    ← hg.hessian_eq_of_isFrameChart hG hh (fun e he ↦ (hU e).1 he) hc₀ a]
  show fderiv ℝ (fun ξ ↦ fderiv ℝ (fun η ↦ (c₀ η).2 (Fin.last n)) ξ w) 0 u = _
  rw [EventuallyEq.fderiv_eq (hlast.eventuallyEq_nhds.mono fun ξ hξ ↦ by
    show _ = fderiv ℝ (fun y ↦ F (y, s.1)) (x + frameMap N ξ) (frameMap N w)
    rw [hξ.fderiv_eq, hder]; rfl)]
  have h2 : HasFDerivAt (fderiv ℝ fun y ↦ F (y, s.1))
      (fderiv ℝ (fderiv ℝ fun y ↦ F (y, s.1)) x) (x + frameMap N 0) := by
    simpa using (((hFs.fderiv_right (m := 1) (WithTop.coe_le_coe.2 le_top)).differentiable
      one_ne_zero) x).hasFDerivAt
  exact DFunLike.congr_fun (((ContinuousLinearMap.apply ℝ ℝ (frameMap N w)).hasFDerivAt.comp
    (0 : Fin (n + 1) → ℝ) (h2.comp (0 : Fin (n + 1) → ℝ)
      ((frameMap N).hasFDerivAt.const_add x))).fderiv) u

variable (hax : x = Pi.single p (x p))
  (hg : deriv (axisRestriction (fun y ↦ F (y, s.1)) p) (x p) = 0) {w : Mark k n}
  (ha : HasFrameData (fun J ↦ J.IsAllowed ((p : ℕ) + 1)) U (0, φ (x, s.1)) w)
include hax hg ha

/-- A class which the data of each frame at the point read off the profile is asked exactly of the
profile. -/
theorem hasFrameData_axis_iff {Q : CriticalData (n + 1) → Prop} {P : Prop}
    (hQ : ∀ {J : CriticalData (n + 1)} {N : Fin (n + 1) → Fin (n + 1) → ℝ}, J.IsRegular →
      LinearIndependent ℝ N → (∀ u v, J.hessian u v = fderiv ℝ (fderiv ℝ fun y ↦ F (y, s.1))
        (Pi.single p (x p)) (frameMap N u) (frameMap N v)) → J.IsAllowed ((p : ℕ) + 1) →
          (Q J ↔ P)) :
    HasFrameData Q U (0, φ (x, s.1)) w ↔ P := by
  have hcrit := (h.critical_iff s.1).2 ⟨hax, hg⟩
  have key : ∀ (f : Fin (n + 1) → Canon.Bordism.Ambient (n + 1)), IsOrthoFrame w.2.1 f →
      ∀ c, IsFrameChart (prependTimesEquiv k (n + 1) '' U)
        (prependTimesEquiv k (n + 1) (0, φ (x, s.1))) f c →
        fderiv ℝ (fun ξ ↦ (c ξ).2 (Fin.last n)) 0 = 0 →
        (Q (criticalData c (readLabels w f)) ↔ P) := fun f hf c hc hc' ↦ by
    have hfi : IsFrameIn k f := ⟨hf.linearIndependent, hf.eq_zero⟩
    obtain ⟨N, -, hN, -, -, hH⟩ := h.exists_hessian_eq hM hx hU hcrit hfi fun i ↦
      coordVector_mem_verticalSpace (fun e he ↦ (hU e).1 he) hc i
    exact hQ (Generation.isRegular_criticalData hc.contDiffAt_snd _) hN
      (fun u v ↦ by rw [← hax]; exact hH c hc _ u v) (ha f hf c hc hc')
  refine ⟨fun hw ↦ ?_, fun hP f hf c hc hc' ↦ (key f hf c hc hc').2 hP⟩
  obtain ⟨f, hf, hfi, hfW⟩ := exists_isOrthoFrame w.2.1
    (finrank_verticalCoords σ (hM ((h.mem_iff _ s).2 ⟨x, hx, rfl⟩)))
  obtain ⟨N, c₀, -, hc₀, hcrit₀, -⟩ := h.exists_hessian_eq hM hx hU hcrit hfi fun i ↦ by
    obtain ⟨u, hu, hui⟩ := hfW i
    rwa [← show u = ((0 : Fin 0 → ℝ), coordVector (f i)) from
      Prod.ext (Subsingleton.elim _ _) hui]
  exact (key f hf c₀ hc₀ hcrit₀).1 (hw f hf c₀ hc₀ hcrit₀)

/-- **The middle of the step along a birth chart**: the profile is not degenerate. -/
theorem hasFrameData_middle_iff :
    HasFrameData (fun J ↦ J.IsBeforeBirths ((p : ℕ) + 1)) U (0, φ (x, s.1)) w ↔
      deriv (deriv (axisRestriction (fun y ↦ F (y, s.1)) p)) (x p) ≠ 0 :=
  h.hasFrameData_axis_iff hM hx hU hax hg ha fun hJ hN hH hall ↦
    isBeforeBirths_iff_axis hJ ((h.contDiff_height.comp (contDiff_id.prodMk contDiff_const)).of_le
      (WithTop.coe_le_coe.2 le_top)) (h.isAxisFunction s.1) hN hH hall

/-- **The step before along a birth chart**: the profile has a minimum. -/
theorem hasFrameData_old_iff :
    HasFrameData (CriticalData.IsInFiltration ((p : ℕ) + 1)) U (0, φ (x, s.1)) w ↔
      0 < deriv (deriv (axisRestriction (fun y ↦ F (y, s.1)) p)) (x p) :=
  h.hasFrameData_axis_iff hM hx hU hax hg ha fun hJ hN hH hall ↦
    (CriticalData.isInFiltration_succ _).trans (isAllowed_iff_axis hJ
      ((h.contDiff_height.comp (contDiff_id.prodMk contDiff_const)).of_le
        (WithTop.coe_le_coe.2 le_top)) (h.isAxisFunction s.1) hN hH hall)

end IsBirthChart

end TangleGeneral.Higher
