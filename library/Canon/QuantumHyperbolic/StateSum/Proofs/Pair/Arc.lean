/-
Subsets of a smooth 3-manifold which are smooth arcs near a point are straight there.
-/
import Canon.QuantumHyperbolic.StateSum.Proofs.StraightLink
import Mathlib.Analysis.LocallyConvex.SeparatingDual
import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# Smooth arcs are straight

If near a point a subset of a smooth 3-manifold is, in a chart, the image of a smooth curve with
non-zero velocity, the inverse function theorem gives a smooth chart in which it is an axis.

## Main definitions

* `SpineCalculus.IsStraightAt`: a smooth chart about the point makes the subset the axis.

## Main results

* `SpineCalculus.isStraightAt_of_arc`
-/

noncomputable section

open Set Function Filter Topology
open scoped Manifold ContDiff

namespace SpineCalculus

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- About the point `p` a smooth chart makes the set `X` the axis `x₀ = x₁ = 0`. -/
def IsStraightAt (X : Set M) (p : M) : Prop :=
  ∃ c : OpenPartialHomeomorph M (Fin 3 → ℝ),
    ContMDiffOn (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ c c.source ∧
    ContMDiffOn 𝓘(ℝ, Fin 3 → ℝ) (𝓡 3) ∞ c.symm c.target ∧
    p ∈ c.source ∧ c p 0 = 0 ∧ c p 1 = 0 ∧
    ∀ q ∈ c.source, q ∈ X ↔ c q 0 = 0 ∧ c q 1 = 0

/-- A set straight about each of its points is a straight link. -/
theorem isStraightLink_iff_forall_isStraightAt {X : Set M} :
    QuantumHyperbolic.IsStraightLink X ↔ ∀ p ∈ X, IsStraightAt X p :=
  Iff.rfl

/-- Straightness about a point depends only on the set near it. -/
theorem IsStraightAt.congr {X Y : Set M} {p : M} (h : IsStraightAt X p)
    (he : ∀ᶠ q in 𝓝 p, q ∈ X ↔ q ∈ Y) : IsStraightAt Y p := by
  obtain ⟨c, hc, hc', hp, h0, h1, hX⟩ := h
  obtain ⟨N, hN, hNo, hpN⟩ := eventually_nhds_iff.1 he
  refine ⟨c.restrOpen N hNo, hc.mono fun q hq => hq.1, hc'.mono fun y hy => hy.1,
    ⟨hp, hpN⟩, h0, h1, fun q hq => ?_⟩
  rw [← hN q hq.2]
  exact hX q hq.1

/-- A set which in a chart is near a point the image of a smooth curve with non-zero velocity is
straight about the point. -/
theorem isStraightAt_of_arc
    {φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))}
    (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M) {X : Set M} {p : M} (hp : p ∈ φ.source)
    {σ : M → ℝ} (hσ : ContinuousAt σ p) {γ : ℝ → EuclideanSpace ℝ (Fin 3)} {I : Set ℝ}
    (hI : IsOpen I) (hpI : σ p ∈ I) (hγ : ContDiffOn ℝ ∞ γ I) (hγ0 : deriv γ (σ p) ≠ 0)
    (hpγ : φ p = γ (σ p)) (hXγ : ∀ᶠ q in 𝓝 p, q ∈ X → φ q = γ (σ q))
    (hγX : ∀ᶠ τ in 𝓝 (σ p), γ τ ∈ φ.target ∧ φ.symm (γ τ) ∈ X) : IsStraightAt X p := by
  set s := σ p
  obtain ⟨A, hA⟩ := SeparatingDual.exists_continuousLinearEquiv_apply_eq (R := ℝ)
    (x := EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) (y := deriv γ s)
    (fun h => by simpa using congrArg (· (2 : Fin 3)) h) hγ0
  let B : (Fin 3 → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (EuclideanSpace.equiv (Fin 3) ℝ).symm.trans A
  let π : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 2
  let e₂ : Fin 3 → ℝ := Pi.single 2 1
  have hB2 : B e₂ = deriv γ s := by
    rw [← hA]
    exact congrArg A (PiLp.ext fun i => by fin_cases i <;> simp [e₂])
  -- coordinates in which the curve is the last axis
  let Φ : (Fin 3 → ℝ) → EuclideanSpace ℝ (Fin 3) := fun y => γ (s + y 2) + B (y - y 2 • e₂)
  let U : Set (Fin 3 → ℝ) := {y | s + y 2 ∈ I}
  have hU : IsOpen U := hI.preimage (continuous_const.add (continuous_apply 2))
  have hΦ : ContDiffOn ℝ ∞ Φ U :=
    (hγ.comp (contDiff_const.add π.contDiff).contDiffOn fun y hy => hy).add
      (B.contDiff.comp (contDiff_id.sub (π.contDiff.smul contDiff_const))).contDiffOn
  have h0U : (0 : Fin 3 → ℝ) ∈ U := by simpa [U] using hpI
  have hΦ0 : ContDiffAt ℝ ∞ Φ 0 := hΦ.contDiffAt (hU.mem_nhds h0U)
  have hderiv : HasFDerivAt Φ (B : (Fin 3 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 3)) 0 := by
    have h1 : HasFDerivAt (fun y : Fin 3 → ℝ => γ (s + y 2))
        ((ContinuousLinearMap.toSpanSingleton ℝ (deriv γ s)).comp π) 0 := by
      have hdγ : HasDerivAt γ (deriv γ s) s :=
        ((hγ.contDiffAt (hI.mem_nhds hpI)).differentiableAt (by simp)).hasDerivAt
      refine HasFDerivAt.comp (g := γ) 0 ?_ (π.hasFDerivAt.const_add s)
      simpa using hdγ.hasFDerivAt
    refine (h1.add (((B : (Fin 3 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 3)).comp
      (ContinuousLinearMap.id ℝ (Fin 3 → ℝ) - π.smulRight e₂)).hasFDerivAt)).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun y => ?_
    simp [π, map_smul, hB2]
  set Ψ := hΦ0.toOpenPartialHomeomorph Φ hderiv (by simp)
  have hΨ : ⇑Ψ = Φ := hΦ0.toOpenPartialHomeomorph_coe hderiv (by simp)
  have h0Ψ : (0 : Fin 3 → ℝ) ∈ Ψ.source :=
    hΦ0.mem_toOpenPartialHomeomorph_source hderiv (by simp)
  -- where the differential is invertible
  have hnd : ∀ᶠ y in 𝓝 (0 : Fin 3 → ℝ), y ∈ U ∧ ∃ L : (Fin 3 → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 3),
      HasFDerivAt Φ (L : (Fin 3 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 3)) y := by
    have hc : ContinuousAt (fderiv ℝ Φ) 0 := hΦ0.continuousAt_fderiv (by simp)
    filter_upwards [hc.preimage_mem_nhds
      (hderiv.fderiv ▸ ContinuousLinearEquiv.nhds B), hU.mem_nhds h0U] with y hy hyU
    obtain ⟨L, hL⟩ := hy
    exact ⟨hyU, L, hL.symm ▸
      ((hΦ.contDiffAt (hU.mem_nhds hyU)).differentiableAt (by simp)).hasFDerivAt⟩
  obtain ⟨V, hV, hVo, h0V⟩ := eventually_nhds_iff.1 hnd
  let Ψ₀ := (Ψ.restrOpen V hVo)
  have hΨ₀0 : Ψ₀ 0 = φ p := by
    show Ψ 0 = φ p
    rw [hΨ, hpγ]
    simp [Φ]
  have hsymm : ContDiffOn ℝ ∞ Ψ₀.symm Ψ₀.target := fun z hz => by
    obtain ⟨hU', L, hL⟩ := hV _ (Ψ₀.map_target hz).2
    refine (Ψ₀.contDiffAt_symm hz (f₀' := L) ?_ ?_).contDiffWithinAt
    · show HasFDerivAt Ψ _ _
      rw [hΨ]
      exact hL
    · show ContDiffAt ℝ ∞ Ψ _
      rw [hΨ]
      exact hΦ.contDiffAt (hU.mem_nhds hU')
  have hfwd : ContDiffOn ℝ ∞ Ψ₀ Ψ₀.source := fun y hy => by
    show ContDiffWithinAt ℝ ∞ Ψ _ _
    rw [hΨ]
    exact (hΦ.contDiffAt (hU.mem_nhds (hV y hy.2).1)).contDiffWithinAt
  let c₀ := φ.trans Ψ₀.symm
  have hpt : φ p ∈ Ψ₀.target := hΨ₀0 ▸ Ψ₀.map_source ⟨h0Ψ, h0V⟩
  have hcp : c₀ p = 0 := by
    show Ψ₀.symm (φ p) = 0
    rw [← hΨ₀0]
    exact Ψ₀.left_inv ⟨h0Ψ, h0V⟩
  have hpc : p ∈ c₀.source := ⟨hp, hpt⟩
  have haxis : ∀ y : Fin 3 → ℝ, y 0 = 0 → y 1 = 0 → Φ y = γ (s + y 2) := fun y h0 h1 => by
    have : y - y 2 • e₂ = 0 := funext fun i => by fin_cases i <;> simp [e₂, h0, h1]
    show γ (s + y 2) + B (y - y 2 • e₂) = γ (s + y 2)
    rw [this, map_zero, add_zero]
  -- near the point the set is the axis
  have hnear : ∀ᶠ q in 𝓝 p, q ∈ c₀.source → (q ∈ X ↔ c₀ q 0 = 0 ∧ c₀ q 1 = 0) := by
    have hc2 : Tendsto (fun q => s + c₀ q 2) (𝓝 p) (𝓝 s) := by
      simpa [hcp] using tendsto_const_nhds.add
        (((continuous_apply (2 : Fin 3)).continuousAt).comp (c₀.continuousAt hpc))
    have hcσ : Tendsto (fun q => (σ q - s) • e₂) (𝓝 p) (𝓝 0) := by
      simpa [s] using (hσ.sub (continuousAt_const (y := s))).smul_const e₂
    filter_upwards [hXγ, hc2.eventually hγX,
      hcσ.eventually ((Ψ₀.open_source.mem_nhds ⟨h0Ψ, h0V⟩))] with q hq1 hq2 hq3 hqc
    refine ⟨fun hqX => ?_, fun ⟨h0, h1⟩ => ?_⟩
    · have : Ψ₀ ((σ q - s) • e₂) = φ q := by
        show Ψ _ = _
        rw [hΨ, haxis _ (by simp [e₂]) (by simp [e₂]), hq1 hqX]
        simp [e₂]
      have hc : c₀ q = (σ q - s) • e₂ := by
        show Ψ₀.symm (φ q) = _
        rw [← this]
        exact Ψ₀.left_inv hq3
      simp [hc, e₂]
    · have : φ q = γ (s + c₀ q 2) := by
        rw [← haxis _ h0 h1, ← hΨ]
        exact (Ψ₀.right_inv hqc.2).symm
      rw [← φ.left_inv hqc.1, this]
      exact hq2.2
  obtain ⟨N, hN, hNo, hpN⟩ := eventually_nhds_iff.1 hnear
  refine ⟨c₀.restrOpen N hNo, ?_, ?_, ⟨hpc, hpN⟩, ?_, ?_, fun q hq => hN q hq.2 hq.1⟩
  · exact ((hsymm.contMDiffOn.comp (contMDiffOn_of_mem_maximalAtlas hφ |>.mono fun q hq => hq.1)
      fun q hq => hq.2).mono fun q hq => hq.1)
  · refine ((contMDiffOn_symm_of_mem_maximalAtlas hφ).comp
      (hfwd.contMDiffOn.mono fun y hy => ?_) fun y hy => ?_).mono fun y hy => hy.1
    · exact hy.1
    · exact hy.2
  · simp [hcp]
  · simp [hcp]

end SpineCalculus

end
