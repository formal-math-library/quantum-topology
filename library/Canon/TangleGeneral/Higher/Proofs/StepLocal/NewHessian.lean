import Canon.CobordismGeneral.Generation.Proofs.Forms.MorseData
import Canon.CobordismLow.DimensionTwo.Proofs.Framed.ChartJets
import Canon.TangleGeneral.Higher.Proofs.Charts.Data
import Canon.TangleGeneral.Higher.Proofs.Classes.Open
import Canon.TangleGeneral.Higher.Proofs.StepLocal.Nondegenerate

/-!
# The new points of the middle of a step are nondegenerate

Whether the Hessian of the height at a horizontal point of a member is injective does not depend
on the parametrisation of the member.  A point whose marks allow the data of the middle of a step
of index `j`, and not those of the filtration before it, has in some orthonormal frame a Morse
point of index `j`.  So it is horizontal and nondegenerate in every parametrisation.

## Main results

* `TangleGeneral.Higher.isHorizontalIn_iff_fderiv`: horizontal points are critical.
* `TangleGeneral.Higher.exists_timesParam`: the times of a frame chart.
* `TangleGeneral.Higher.isHorizontalIn_and_injective_hessian`: independence of parametrisations.
* `TangleGeneral.Higher.isHorizontalIn_and_injective_of_new`: the new points.
-/

open Set Filter Canon.Bordism HigherBord CobordismGeneral
open TangleGeneral.Generation (IsHorizontalIn)
open scoped ContDiff Topology

noncomputable section

-- The third derivative is valued in a space of iterated linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

variable {k n : ℕ} {P : Type} [TopologicalSpace P]

/-- **Independence of parametrisations.** A point of a member without heights at which one
parametrisation has a critical height with injective Hessian is horizontal, and every other
parametrisation there has an injective Hessian. -/
theorem isHorizontalIn_and_injective_hessian {K : Fin (k + 1) → ℕ}
    {v : P → FamilyMember (k + 1) 1 K} (hv : IsMemberFamily n v)
    (h0 : ∀ s, ∀ e ∈ (v s).part 0, e.1 = 0) {x : P} {e : Canon.Bordism.Ambient (k + 1)}
    (he : e ∈ (v x).part 0) {c₀ : (Fin n → ℝ) → Fin (k + 1) → ℝ} (hc₀ : ContDiffAt ℝ ∞ c₀ 0)
    (hc₀0 : c₀ 0 = e.2) (hc₀i : Function.Injective (fderiv ℝ c₀ 0))
    (hc₀m : ∀ᶠ ξ in 𝓝 0, ((0 : ℕ → ℝ), c₀ ξ) ∈ (v x).part 0)
    (hc₀1 : fderiv ℝ (fun ξ ↦ c₀ ξ (Fin.last k)) 0 = 0)
    (hc₀2 : Function.Injective (fderiv ℝ (fderiv ℝ fun ξ ↦ c₀ ξ (Fin.last k)) 0)) :
    IsHorizontalIn (v x) e ∧ ∀ c : (Fin n → ℝ) → Fin (k + 1) → ℝ, ContDiffAt ℝ ∞ c 0 →
      c 0 = e.2 → Function.Injective (fderiv ℝ c 0) →
      (∀ᶠ ξ in 𝓝 0, ((0 : ℕ → ℝ), c ξ) ∈ (v x).part 0) →
      fderiv ℝ (fun ξ ↦ c ξ (Fin.last k)) 0 = 0 →
        Function.Injective (fderiv ℝ (fderiv ℝ fun ξ ↦ c ξ (Fin.last k)) 0) := by
  obtain ⟨O, W, ρ, g, hO, hW, heW, hg, -, huniq⟩ := exists_memberGraph hv h0 he
  obtain ⟨ha, -, hhor⟩ := huniq e x heW he
  set t : (Fin n → ℝ) → ℝ := fun a ↦ g (a, x) (Fin.last k)
  have hgt : ContDiffAt ℝ ∞ (fun a ↦ g (a, x)) (ρ e) := hg.1 _ ha
  have ht : ContDiffAt ℝ 3 t (ρ e) :=
    (contDiffAt_pi.1 hgt (Fin.last k)).of_le (WithTop.coe_le_coe.2 le_top)
  let ψ : ((Fin n → ℝ) → Fin (k + 1) → ℝ) → (Fin n → ℝ) → Fin n → ℝ :=
    fun c ξ ↦ ρ ((0 : ℕ → ℝ), c ξ)
  have he0 : ((0 : ℕ → ℝ), e.2) = e := Prod.ext (h0 x e he).symm rfl
  -- every parametrisation factors through the graph, by a local diffeomorphism
  have key : ∀ c : (Fin n → ℝ) → Fin (k + 1) → ℝ, ContDiffAt ℝ ∞ c 0 → c 0 = e.2 →
      Function.Injective (fderiv ℝ c 0) →
      (∀ᶠ ξ in 𝓝 0, ((0 : ℕ → ℝ), c ξ) ∈ (v x).part 0) →
      ψ c 0 = ρ e ∧ ContDiffAt ℝ ∞ (ψ c) 0 ∧ Function.Bijective (fderiv ℝ (ψ c) 0) ∧
        (fun ξ ↦ c ξ (Fin.last k)) =ᶠ[𝓝 0] t ∘ ψ c := fun c hc hc0 hci hcm ↦ by
    have h₀ : ψ c 0 = ρ e := by
      show ρ _ = _
      rw [hc0, he0]
    let l : (Fin (k + 1) → ℝ) →L[ℝ] Fin n → ℝ := ρ.comp (ContinuousLinearMap.inr ℝ _ _)
    have hψ : ContDiffAt ℝ ∞ (ψ c) 0 := l.contDiff.contDiffAt.comp 0 hc
    have hev : c =ᶠ[𝓝 0] (fun a ↦ g (a, x)) ∘ ψ c := by
      have hin : ∀ᶠ ξ in 𝓝 (0 : Fin n → ℝ),
          ((((0 : ℕ → ℝ), c ξ) : Canon.Bordism.Ambient (k + 1)), x) ∈ W := by
        refine ((continuousAt_const.prodMk hc.continuousAt).prodMk
          continuousAt_const).eventually (hW.mem_nhds ?_)
        show ((((0 : ℕ → ℝ), c 0) : Canon.Bordism.Ambient (k + 1)), x) ∈ W
        rwa [hc0, he0]
      filter_upwards [hin, hcm] with ξ hξ hξm
      exact (huniq _ x hξ hξm).2.1.symm
    have hd : fderiv ℝ c 0 = (fderiv ℝ (fun a ↦ g (a, x)) (ρ e)).comp (fderiv ℝ (ψ c) 0) := by
      rw [hev.fderiv_eq, fderiv_comp 0 (by rw [h₀]; exact hgt.differentiableAt (by simp))
        (hψ.differentiableAt (by simp)), h₀]
    have hinj : Function.Injective (fderiv ℝ (ψ c) 0) := fun u w huw ↦ hci (by
      simp [hd, huw])
    exact ⟨h₀, hψ, ⟨hinj, LinearMap.injective_iff_surjective.1 hinj⟩,
      hev.fun_comp fun y : Fin (k + 1) → ℝ ↦ y (Fin.last k)⟩
  obtain ⟨h₀, hψ₀, hbij₀, hev₀⟩ := key c₀ hc₀ hc₀0 hc₀i hc₀m
  have h3 : (3 : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.2 le_top
  have hd : fderiv ℝ t (ρ e) = 0 := by
    have h := hc₀1
    rw [hev₀.fderiv_eq, fderiv_comp 0 (by rw [h₀]; exact ht.differentiableAt (by simp))
      (hψ₀.differentiableAt (by simp)), h₀] at h
    refine ContinuousLinearMap.ext fun y ↦ ?_
    obtain ⟨u, rfl⟩ := hbij₀.2 y
    exact DFunLike.congr_fun h u
  have hH : ∀ {c : (Fin n → ℝ) → Fin (k + 1) → ℝ}, ψ c 0 = ρ e → ContDiffAt ℝ ∞ (ψ c) 0 →
      (fun ξ ↦ c ξ (Fin.last k)) =ᶠ[𝓝 0] t ∘ ψ c → ∀ u w,
      fderiv ℝ (fderiv ℝ fun ξ ↦ c ξ (Fin.last k)) 0 u w =
        fderiv ℝ (fderiv ℝ t) (ρ e) (fderiv ℝ (ψ c) 0 u) (fderiv ℝ (ψ c) 0 w) :=
    fun {c} e₀ hψ hev u w ↦ by
      rw [hev.fderiv.fderiv_eq,
        CobordismLow.DimensionTwo.Framed.fderiv_fderiv_comp_of_fderiv_eq_zero (by rwa [e₀])
          (hψ.of_le h3) (by rwa [e₀]), e₀]
  refine ⟨hhor.2 hd, fun c hc hc0 hci hcm _ ↦ ?_⟩
  obtain ⟨h₁, hψ₁, hbij₁, hev₁⟩ := key c hc hc0 hci hcm
  refine (injective_iff_map_eq_zero _).2 fun u hu ↦ ?_
  obtain ⟨u₀, hu₀⟩ := hbij₀.2 (fderiv ℝ (ψ c) 0 u)
  have hzero : u₀ = 0 := hc₀2 <| (ContinuousLinearMap.ext fun w ↦ by
    obtain ⟨w₁, hw₁⟩ := hbij₁.2 (fderiv ℝ (ψ c₀) 0 w)
    rw [hH h₀ hψ₀ hev₀, hu₀, ← hw₁, ← hH h₁ hψ₁ hev₁, hu]
    rfl).trans (map_zero _).symm
  rw [hzero, map_zero] at hu₀
  exact hbij₁.1 (hu₀.symm.trans (map_zero _).symm)

/-- **Horizontal points are critical**: in every parametrisation of a member without heights the
height has derivative zero exactly at these. -/
theorem isHorizontalIn_iff_fderiv {K : Fin (k + 1) → ℕ} {v : P → FamilyMember (k + 1) 1 K}
    (hv : IsMemberFamily n v) (h0 : ∀ s, ∀ e ∈ (v s).part 0, e.1 = 0) {x : P}
    {e : Canon.Bordism.Ambient (k + 1)} (he : e ∈ (v x).part 0)
    {c : (Fin n → ℝ) → Fin (k + 1) → ℝ} (hc : ContDiffAt ℝ ∞ c 0) (hc0 : c 0 = e.2)
    (hci : Function.Injective (fderiv ℝ c 0))
    (hcm : ∀ᶠ ξ in 𝓝 0, ((0 : ℕ → ℝ), c ξ) ∈ (v x).part 0) :
    IsHorizontalIn (v x) e ↔ fderiv ℝ (fun ξ ↦ c ξ (Fin.last k)) 0 = 0 := by
  let T : Set (Fin (k + 1) → ℝ) := {y | (y, x) ∈ Generation.memberTimes v}
  have hd := hc.differentiableAt (by simp)
  have hle : LinearMap.range (fderiv ℝ c 0).toLinearMap ≤
      Submodule.span ℝ (tangentConeAt ℝ T e.2) := by
    rintro _ ⟨u, rfl⟩
    refine Submodule.subset_span (hc0 ▸ tangentConeAt_mono ?_
      (hd.hasFDerivAt.hasFDerivWithinAt.mapsTo_tangent_cone (s := {ξ | c ξ ∈ T})
        (tangentConeAt_of_mem_nhds (𝕜 := ℝ) hcm ▸ mem_univ u)))
    rintro _ ⟨ξ, hξ, rfl⟩
    exact hξ
  have hrange := Submodule.eq_of_le_of_finrank_eq hle (by
    rw [LinearMap.finrank_range_of_inj hci, Module.finrank_fin_fun]
    refine ((Generation.isFibrewiseSubmanifold_memberTimes hv h0).finrank_span_tangentConeAt
      (p := (e.2, x)) ?_).symm
    exact (show ((0 : ℕ → ℝ), e.2) = e from Prod.ext (h0 x e he).symm rfl) ▸ he)
  rw [Generation.isHorizontalIn_iff_span h0 he, ← hrange,
    fderiv_apply hd (Fin.last k), ContinuousLinearMap.ext_iff]
  exact ⟨fun h u ↦ h _ ⟨u, rfl⟩, fun h u ⟨w, hw⟩ ↦ hw ▸ h w⟩

/-- **The times of a frame chart** parametrise a set of points without heights. -/
theorem exists_timesParam {A : Set (Canon.Bordism.Ambient (k + (n + 1)))}
    (h0 : ∀ y ∈ A, y.1 = 0) {e : Canon.Bordism.Ambient (k + (n + 1))}
    {g : InnerProduct (k + (n + 1))} {f : Fin (n + 1) → Canon.Bordism.Ambient (n + 1)}
    (hf : IsOrthoFrame g f) {c₀ : (Fin (n + 1) → ℝ) → Canon.Bordism.Ambient (n + 1)}
    (hc : IsFrameChart (prependTimesEquiv k (n + 1) '' A) (prependTimesEquiv k (n + 1) e) f c₀) :
    ∃ c : (Fin (n + 1) → ℝ) → Fin (k + (n + 1)) → ℝ, ContDiffAt ℝ ∞ c 0 ∧ c 0 = e.2 ∧
      Function.Injective (fderiv ℝ c 0) ∧ (∀ᶠ ξ in 𝓝 0, ((0 : ℕ → ℝ), c ξ) ∈ A) ∧
      ∀ b, (fun ξ ↦ c ξ (Fin.natAdd k b)) = fun ξ ↦ (c₀ ξ).2 b := by
  let A' := prependTimesEquiv k (n + 1)
  let c : (Fin (n + 1) → ℝ) → Fin (k + (n + 1)) → ℝ := fun ξ ↦ (A'.symm (c₀ ξ)).2
  have hfun : ∀ i, (fun ξ ↦ c ξ i) = Fin.addCases (motive := fun _ ↦ (Fin (n + 1) → ℝ) → ℝ)
      (fun a ξ ↦ (c₀ ξ).1 a) (fun b ξ ↦ (c₀ ξ).2 b) i := fun i ↦ funext fun ξ ↦ by
    show Fin.append (fun a : Fin k ↦ (c₀ ξ).1 a) (c₀ ξ).2 i = _
    induction i using Fin.addCases <;> simp
  have hcs : ContDiffAt ℝ ∞ c 0 := contDiffAt_pi.2 fun i ↦ by
    rw [hfun]
    induction i using Fin.addCases with
    | left a => simpa using hc.contDiffAt_fst a
    | right b => simpa using contDiffAt_pi.1 hc.contDiffAt_snd b
  refine ⟨c, hcs, ?_, ?_, ?_, fun b ↦ (hfun _).trans (Fin.addCases_right _)⟩
  · show (A'.symm (c₀ 0)).2 = e.2
    rw [hc.apply_zero, A'.symm_apply_apply]
  · refine (injective_iff_map_eq_zero _).2 fun u hu ↦ funext
      (Fintype.linearIndependent_iff.1 hf.linearIndependent u ?_)
    have hdiff : ∀ i, DifferentiableAt ℝ (fun ξ ↦ c ξ i) 0 := fun i ↦
      (contDiffAt_pi.1 hcs i).differentiableAt (by simp)
    have hcomp : ∀ i, fderiv ℝ (fun ξ ↦ c ξ i) 0 u = 0 := fun i ↦ by
      have h := congrFun hu i
      rwa [fderiv_pi hdiff, ContinuousLinearMap.coe_pi'] at h
    refine Prod.ext (funext fun j ↦ ?_) (funext fun b ↦ ?_)
    · by_cases hj : j < k
      · have h := hcomp (Fin.castAdd (n + 1) ⟨j, hj⟩)
        rw [hfun, Fin.addCases_left, hc.fderiv_fst] at h
        simpa [Prod.fst_sum] using h
      · simp [Prod.fst_sum, hf.eq_zero _ j (not_lt.1 hj)]
    · have h := hcomp (Fin.natAdd k b)
      rw [hfun, Fin.addCases_right] at h
      have h' := congrFun (hc.fderiv_snd u) b
      rw [fderiv_pi fun i ↦ differentiableAt_pi.1
        (hc.contDiffAt_snd.differentiableAt (by simp)) i, ContinuousLinearMap.coe_pi'] at h'
      simp only [Prod.snd_sum, Finset.sum_apply, Prod.smul_snd] at h' ⊢
      exact h'.symm.trans h
  · filter_upwards [hc.eventually_mem] with ξ hξ
    obtain ⟨y, hy, hyc⟩ := hξ
    show ((0 : ℕ → ℝ), (A'.symm (c₀ ξ)).2) ∈ _
    rw [← hyc, A'.symm_apply_apply, ← h0 y hy]
    exact hy

variable {K : Fin (k + (n + 1)) → ℕ}

/-- **The new points of the middle of a step** are horizontal, and nondegenerate in every
parametrisation. -/
theorem isHorizontalIn_and_injective_of_new {v : P → FamilyMember (k + (n + 1)) 1 K}
    (hv : IsMemberFamily (n + 1) v) (h0 : ∀ s, ∀ e ∈ (v s).part 0, e.1 = 0) {x : P}
    {e : Canon.Bordism.Ambient (k + (n + 1))} (he : e ∈ (v x).part 0) {j : ℕ} {w : Mark k n}
    (hmid : HasFrameData (fun J : CriticalData (n + 1) ↦ J.IsBeforeBirths j) ((v x).part 0) e w)
    (hnew : ¬ HasFrameData (CriticalData.IsInFiltration j) ((v x).part 0) e w) :
    IsHorizontalIn (k := k + n) (v x) e ∧
      ∀ c : (Fin (n + 1) → ℝ) → Fin (k + n + 1) → ℝ, ContDiffAt ℝ ∞ c 0 → c 0 = e.2 →
        Function.Injective (fderiv ℝ c 0) →
        (∀ᶠ ξ in 𝓝 0, ((0 : ℕ → ℝ), c ξ) ∈ (v x).part 0) →
        fderiv ℝ (fun ξ ↦ c ξ (Fin.last (k + n))) 0 = 0 →
          Function.Injective (fderiv ℝ (fderiv ℝ fun ξ ↦ c ξ (Fin.last (k + n))) 0) := by
  simp only [HasFrameData, FramedFunctions.HasDataAt, not_forall] at hnew
  obtain ⟨f, hf, c₀, hc, hcrit, hnot⟩ := hnew
  have hM := (hmid f hf c₀ hc hcrit).isMorse_of_not hnot
  obtain ⟨c, hcs, hce, hci, hcm, hfun⟩ := exists_timesParam (h0 x) hf hc
  have hlast : (fun ξ ↦ c ξ (Fin.last (k + n))) = fun ξ ↦ (c₀ ξ).2 (Fin.last n) :=
    hfun (Fin.last n)
  refine isHorizontalIn_and_injective_hessian (k := k + n) (n := n + 1) hv h0 he (c₀ := c) hcs
    hce hci hcm ?_ ?_
  · rw [hlast]
    exact hcrit
  · rw [hlast]
    refine (injective_iff_map_eq_zero _).2 fun u hu ↦ ?_
    by_contra hne
    have hreg := Generation.isRegular_criticalData (c := c₀) hc.contDiffAt_snd (readLabels w f)
    obtain ⟨u', hu'⟩ := hM.exists_hessian_ne_zero hreg hne
    rw [criticalData_eq_ofJet hc.contDiffAt_snd] at hu'
    exact hu' (DFunLike.congr_fun hu u')

end TangleGeneral.Higher
