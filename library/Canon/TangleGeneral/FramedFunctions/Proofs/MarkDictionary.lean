import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Chart
import Canon.TangleGeneral.Continuous.Proofs.Heights
import Canon.TangleGeneral.FramedFunctions.Proofs.AdaptedJets
import Canon.TangleGeneral.FramedFunctions.Proofs.MarkReading
import Canon.TangleGeneral.FramedFunctions.Proofs.OneParameter
import Canon.TangleGeneral.Smoothing.Proofs.FramedCondition

/-!
# Framed marks as adapted data

A member of a family of curves without heights is read with the first directions as space.  A
frame of it there is one vector, whose velocity is that vector with space counted as time again.
A mark has framed height at a point exactly when the charts with that frame have adapted data,
the covector of the label taking at the vector of ones the value of the mark on the velocity.

## Main definitions

* `TangleGeneral.FramedFunctions.chartPath c`: the line of a chart, space counted as time.

## Main results

* `TangleGeneral.FramedFunctions.exists_isFrameChart_member`: a frame has a chart.
* `TangleGeneral.FramedFunctions.hasDataAt_isAdaptedData_iff`: the dictionary.
-/

open Set Filter Canon Canon.Bordism HigherBord CobordismGeneral
open CobordismGeneral.FramedFunctions (IsAdaptedData)
open TangleGeneral.Generation (IsFramedAt heightData heightDeriv framedHeightData)
open scoped ContDiff Topology Matrix

noncomputable section

namespace TangleGeneral.FramedFunctions

variable {k : ℕ}

/-- The times of a point with space counted as times again. -/
theorem symm_prependTimesEquiv_snd (q : Canon.Bordism.Ambient 1) :
    ((prependTimesEquiv k 1).symm q).2 = Fin.append (fun i : Fin k ↦ q.1 i) q.2 :=
  rfl

/-- A chart of one variable along its line, space counted as time. -/
def chartPath (c : (Fin 1 → ℝ) → Canon.Bordism.Ambient 1) (r : ℝ) : Fin (k + 1) → ℝ :=
  ((prependTimesEquiv k 1).symm (c (r • 1))).2

section Chart

variable {S : Set (Canon.Bordism.Ambient 1)} {x : Canon.Bordism.Ambient 1}
  {v : Fin 1 → Canon.Bordism.Ambient 1} {c : (Fin 1 → ℝ) → Canon.Bordism.Ambient 1}

/-- The line of a frame chart is smooth, with the velocity of the frame. -/
theorem chartPath_smooth (hc : IsFrameChart S x v c) :
    ContDiffAt ℝ ∞ (chartPath (k := k) c) 0 ∧ deriv (chartPath (k := k) c) 0 = frameVelocity v := by
  have key : ∀ (g : (Fin 1 → ℝ) → ℝ) (b : ℝ), ContDiffAt ℝ ∞ g 0 → fderiv ℝ g 0 1 = b →
      ContDiffAt ℝ ∞ (fun r : ℝ ↦ g (r • 1)) 0 ∧ HasDerivAt (fun r : ℝ ↦ g (r • 1)) b 0 :=
    fun g b hg hb ↦ ⟨ContDiffAt.comp (g := g) (0 : ℝ) (by simpa using hg) (by fun_prop),
      hb ▸ (hg.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ)
        (hasDerivAt_smul_one 0) (zero_smul ℝ (1 : Fin 1 → ℝ)).symm⟩
  have hi : ∀ i, ContDiffAt ℝ ∞ (fun r ↦ chartPath (k := k) c r i) 0 ∧
      HasDerivAt (fun r ↦ chartPath (k := k) c r i) (frameVelocity (k := k) v i) 0 := by
    refine Fin.addCases (fun j ↦ ?_) fun j ↦ ?_
    · simp only [chartPath, frameVelocity, symm_prependTimesEquiv_snd, Fin.append_left]
      exact key (fun ξ ↦ (c ξ).1 j) _ (hc.contDiffAt_fst j) (by simp [hc.fderiv_fst])
    · obtain rfl : j = 0 := Fin.fin_one_eq_zero j
      simp only [chartPath, frameVelocity, symm_prependTimesEquiv_snd, Fin.append_right]
      exact key (fun ξ ↦ (c ξ).2 0) _ (contDiffAt_pi.1 hc.contDiffAt_snd 0)
        (by simp [fderiv_time hc 0])
  exact ⟨contDiffAt_pi.2 fun i ↦ (hi i).1, (hasDerivAt_pi.2 fun i ↦ (hi i).2).deriv⟩

/-- The height data along the line of a chart. -/
theorem heightData_chartPath (hc : IsFrameChart S x v c) (w : Fin (k + 1) → ℝ) :
    heightData (chartPath (k := k) c) w =
      (timeDeriv c 1, timeDeriv c 2, timeDeriv c 3, w ⬝ᵥ frameVelocity v) := by
  have hlast : (fun r ↦ chartPath (k := k) c r (Fin.last k)) = fun r ↦ (c (r • 1)).2 0 :=
    funext fun r ↦ by
      rw [chartPath, symm_prependTimesEquiv_snd, show Fin.last k = Fin.natAdd k (0 : Fin 1) from
        Fin.ext rfl, Fin.append_right]
  rw [heightData, (chartPath_smooth hc).2]
  simp only [heightDeriv, timeDeriv, hlast]

end Chart

variable {K : Fin (k + 1) → ℕ} {μ : FamilyMember (k + 1) 1 K}
  {p : Canon.Bordism.Ambient (k + 1)} {v : Fin 1 → Canon.Bordism.Ambient 1}

/-- A frame in the first directions is its velocity, read without heights. -/
theorem prependTimesEquiv_frameVelocity (hv : IsFrameIn k v) :
    prependTimesEquiv k 1 (0, frameVelocity v) = v 0 := by
  rw [← (prependTimesEquiv k 1).apply_symm_apply (v 0)]
  refine congrArg _ (Prod.ext (funext fun j ↦ ?_) ?_)
  · exact (hv.2 0 (j + k) (Nat.le_add_left k j)).symm
  · simp [frameVelocity]

/-- The times of a member of a family of curves without heights are a fibrewise submanifold. -/
theorem isFibrewiseSubmanifold_times
    (hμ : IsMemberFamily 1 fun _ : TopologicalSimplex 0 ↦ μ) (h0 : ∀ q ∈ μ.union, q.1 = 0) :
    IsFibrewiseSubmanifold 1
      {q : (Fin (k + 1) → ℝ) × TopologicalSimplex 0 | (0, q.1) ∈ μ.union} := by
  obtain ⟨F, hF⟩ := hμ
  have hmem : ∀ q, q ∈ F.part 0 ↔ q.1 ∈ μ.union := fun q ↦ by
    rw [← congrFun hF q.2, FamilyMember.union, mem_iUnion, Unique.exists_iff]
    rfl
  obtain ⟨N, hN⟩ := F.isFamily 0
  have h := (Continuous.isParamFamilyIn_zero hN fun q hq ↦
    h0 q.1 ((hmem q).1 hq)).isFibrewiseSubmanifold
  refine Continuous.isFibrewiseSubmanifold_of_image
    (ContinuousLinearMap.inr ℝ (Fin 0 → ℝ) (Fin (k + 1) → ℝ))
    (ContinuousLinearMap.snd ℝ _ _) (fun _ ↦ rfl) ?_
  convert h using 1
  have hincl : ∀ q : ((Fin 0 → ℝ) × (Fin (k + 1) → ℝ)) × TopologicalSimplex 0,
      paramIncl 0 q = ((0, q.1.2), q.2) := fun q ↦
    Prod.ext (Prod.ext (funext fun j ↦ by simp [paramIncl]) rfl) rfl
  ext q
  refine ⟨?_, fun hq ↦ ?_⟩
  · rintro ⟨x, hx, rfl⟩
    change paramIncl 0 _ ∈ F.part 0
    rw [hincl, hmem]
    exact hx
  · rw [mem_preimage, hincl, hmem] at hq
    exact ⟨(q.1.2, q.2), hq, Prod.ext (Prod.ext (Subsingleton.elim _ _) rfl) rfl⟩

/-- **A frame spanning the tangent space has a chart.** -/
theorem exists_isFrameChart_member
    (hμ : IsMemberFamily 1 fun _ : TopologicalSimplex 0 ↦ μ) (h0 : ∀ q ∈ μ.union, q.1 = 0)
    (hp : p ∈ μ.union) (hv : IsFrameIn k v)
    (hspan : frameSpan k v = Submodule.span ℝ (tangentConeAt ℝ μ.union p)) :
    ∃ c, IsFrameChart (prependTimesEquiv k 1 '' μ.union) (prependTimesEquiv k 1 p) v c := by
  have hp0 : ((0, p.2) : Canon.Bordism.Ambient (k + 1)) = p := Prod.ext (h0 p hp).symm rfl
  let u : Fin (k + 1) → ℝ := frameVelocity v
  let A : (Fin 1 → ℝ) →L[ℝ] Fin (k + 1) → ℝ :=
    (ContinuousLinearMap.proj (0 : Fin 1) : (Fin 1 → ℝ) →L[ℝ] ℝ).smulRight u
  have hA : Function.Injective A := fun x y h ↦ by
    have h' : x 0 = y 0 := smul_left_injective ℝ (frameVelocity_ne_zero hv) (by simpa [A] using h)
    exact funext fun i ↦ by rwa [Fin.fin_one_eq_zero i]
  have hAT : ∀ y, A y ∈ Submodule.span ℝ
      (tangentConeAt ℝ {z : Fin (k + 1) → ℝ | (0, z) ∈ μ.union} p.2) := fun y ↦ by
    refine Submodule.smul_mem _ _ ?_
    let π : Canon.Bordism.Ambient (k + 1) →L[ℝ] Fin (k + 1) → ℝ := ContinuousLinearMap.snd ℝ _ _
    have hmem : (prependTimesEquiv k 1).symm (v 0) ∈
        Submodule.span ℝ (tangentConeAt ℝ μ.union p) :=
      hspan ▸ Submodule.mem_map_of_mem (Submodule.subset_span (mem_range_self 0))
    have himg : π '' μ.union = {z : Fin (k + 1) → ℝ | (0, z) ∈ μ.union} :=
      Subset.antisymm (by
        rintro _ ⟨q, hq, rfl⟩
        change (0, q.2) ∈ μ.union
        rwa [← h0 q hq]) fun z hz ↦ ⟨_, hz, rfl⟩
    have hle : (Submodule.span ℝ (tangentConeAt ℝ μ.union p)).map π.toLinearMap ≤
        Submodule.span ℝ (tangentConeAt ℝ (π '' μ.union) p.2) := by
      rw [Submodule.map_span]
      exact Submodule.span_mono (image_subset_iff.2 fun z hz ↦
        mapsTo_tangentConeAt π (mapsTo_image π μ.union) p hz)
    rw [← himg]
    exact hle (Submodule.mem_map_of_mem hmem)
  obtain ⟨ρ, φ, hρ, hφ, hφ0, hφd, hφS, -, -, -⟩ := CobordismLow.Sites.exists_centred_chart
    (isFibrewiseSubmanifold_times hμ h0) (ContinuousMap.const _ p.2)
    (fun _ ↦ show (0, p.2) ∈ μ.union from hp0.symm ▸ hp) (ContinuousMap.const _ A) (fun _ ↦ hA)
    fun _ y ↦ hAT y
  obtain ⟨s⟩ : Nonempty (TopologicalSimplex 0) := inferInstance
  have h0s : ((0, s) : (Fin 1 → ℝ) × TopologicalSimplex 0) ∈ Metric.ball 0 ρ ×ˢ univ :=
    ⟨Metric.mem_ball_self hρ, trivial⟩
  have hd : HasFDerivAt (fun ξ ↦ φ (ξ, s)) A 0 := by
    have h := hφ.hasFDerivAt (q := (0, s)) h0s
    rwa [hφd] at h
  have hs : ContDiffAt ℝ ∞ (fun ξ ↦ φ (ξ, s)) 0 := hφ.1 (0, s) h0s
  let E : (Fin (k + 1) → ℝ) →L[ℝ] Canon.Bordism.Ambient 1 :=
    (prependTimesEquiv k 1).toContinuousLinearMap.comp
      (ContinuousLinearMap.inr ℝ (ℕ → ℝ) (Fin (k + 1) → ℝ))
  have hE : ∀ z, E z = prependTimesEquiv k 1 (0, z) := fun _ ↦ rfl
  refine ⟨fun ξ ↦ E (φ (ξ, s)), ?_, ?_, fun j ↦ ?_, ?_, fun j w ↦ ?_, fun w ↦ ?_⟩
  · rw [hE, hφ0]
    exact congrArg _ hp0
  · filter_upwards [Metric.ball_mem_nhds (0 : Fin 1 → ℝ) hρ] with ξ hξ
    exact ⟨_, hφS (ξ, s) ⟨hξ, trivial⟩, (hE _).symm⟩
  · exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ℕ ↦ ℝ) j).comp
      ((ContinuousLinearMap.fst ℝ _ _).comp E)).contDiff.contDiffAt.comp 0 hs
  · exact ((ContinuousLinearMap.snd ℝ _ _).comp E).contDiff.contDiffAt.comp 0 hs
  · refine (DFunLike.congr_fun (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ℕ ↦ ℝ) j).comp
      ((ContinuousLinearMap.fst ℝ _ _).comp E)).hasFDerivAt.comp 0 hd).fderiv w).trans ?_
    simp [A, u, hE, prependTimesEquiv_frameVelocity hv]
  · refine (DFunLike.congr_fun
      (((ContinuousLinearMap.snd ℝ _ _).comp E).hasFDerivAt.comp 0 hd).fderiv w).trans ?_
    simp [A, u, hE, prependTimesEquiv_frameVelocity hv]

/-- **Framed marks are adapted data.** The charts of a member with a given frame have adapted data,
if critical, exactly when the mark has framed height at the point. -/
theorem hasDataAt_isAdaptedData_iff {L : Type}
    {π : L → (Fin 1 → ℝ) →L[ℝ] ℝ} {a : L} {w : Fin (k + 1) → ℝ}
    (hμ : IsMemberFamily 1 fun _ : TopologicalSimplex 0 ↦ μ) (h0 : ∀ q ∈ μ.union, q.1 = 0)
    (hp : p ∈ μ.union) (hv : IsFrameIn k v)
    (hspan : frameSpan k v = Submodule.span ℝ (tangentConeAt ℝ μ.union p))
    (hπ : π a 1 = w ⬝ᵥ frameVelocity v) :
    HasDataAt (IsAdaptedData π) (prependTimesEquiv k 1 '' μ.union) (prependTimesEquiv k 1 p)
        (v, a) ↔ (Continuous.framedCondition k).Good μ.union p w := by
  have hp0 : p.1 = 0 := h0 p hp
  have hpath : ∀ {c},
      IsFrameChart (prependTimesEquiv k 1 '' μ.union) (prependTimesEquiv k 1 p) v c →
      chartPath (k := k) c 0 = p.2 ∧
        ∀ᶠ r in 𝓝 0, (0, chartPath (k := k) c r) ∈ μ.union := fun {c} hc ↦ by
    refine ⟨by rw [chartPath, zero_smul, hc.apply_zero, ContinuousLinearEquiv.symm_apply_apply],
      ?_⟩
    have ht : Tendsto (fun r : ℝ ↦ r • (1 : Fin 1 → ℝ)) (𝓝 0) (𝓝 0) := by
      simpa using (hasDerivAt_smul_one 0).continuousAt.tendsto
    filter_upwards [ht.eventually hc.eventually_mem] with r hr
    obtain ⟨q, hq, hqc⟩ := hr
    rw [chartPath, ← hqc, ContinuousLinearEquiv.symm_apply_apply, ← h0 q hq]
    exact hq
  have hdata : ∀ {c},
      IsFrameChart (prependTimesEquiv k 1 '' μ.union) (prependTimesEquiv k 1 p) v c →
      (heightData (chartPath (k := k) c) w ∈ framedHeightData ↔
        (fderiv ℝ (fun ξ ↦ (c ξ).2 (Fin.last 0)) 0 = 0 →
          IsAdaptedData π (criticalData (n := 0) c a))) := fun {c} hc ↦ by
    rw [heightData_chartPath hc, ← hπ]
    exact lineData_mem_iff_isAdaptedData
      ((contDiffAt_pi.1 hc.contDiffAt_snd 0).of_le (by norm_cast)) a
  constructor
  · intro h
    obtain ⟨c, hc⟩ := exists_isFrameChart_member hμ h0 hp hv hspan
    obtain ⟨hc0, hcS⟩ := hpath hc
    obtain ⟨s⟩ : Nonempty (TopologicalSimplex 0) := inferInstance
    change IsFramedAt {y | (p.1, y) ∈ μ.union} p.2 w
    rw [hp0]
    refine Generation.isFramedAt_of_parameter (p := (p.2, s)) (isFibrewiseSubmanifold_times hμ h0)
      (show (0, p.2) ∈ μ.union by rw [← hp0]; exact hp) (chartPath_smooth hc).1 hc0
      ((chartPath_smooth hc).2 ▸ frameVelocity_ne_zero hv) hcS ((hdata hc).2 (h c hc))
  · intro h c hc
    obtain ⟨hc0, hcS⟩ := hpath hc
    refine (hdata hc).1 (h _ (chartPath_smooth hc).1 hc0
      ((chartPath_smooth hc).2 ▸ frameVelocity_ne_zero hv) ?_)
    rw [hp0]
    exact hcS

end TangleGeneral.FramedFunctions
