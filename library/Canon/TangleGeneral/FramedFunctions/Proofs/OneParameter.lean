import Canon.TangleGeneral.Smoothing.Proofs.GoodPoint
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# One parameter decides framed heights

In a continuous family of curves every parameter of a member through one of its points factors
through every other one, so the height at the point is framed as soon as the data of a single
parameter are.

## Main results

* `TangleGeneral.Generation.isFramedAt_of_parameter`: one parameter with framed data suffices.
-/

open Set Filter Canon.Bordism
open scoped ContDiff Topology

noncomputable section

namespace TangleGeneral.Generation

variable {k : ℕ} {P : Type} [TopologicalSpace P] {S : Set ((Fin (k + 1) → ℝ) × P)}
  {p : (Fin (k + 1) → ℝ) × P} {c c' : ℝ → Fin (k + 1) → ℝ}

/-- In a family of curves any two parameters through a point differ by a change of parameter. -/
theorem exists_eventuallyEq_comp (hS : IsFibrewiseSubmanifold 1 S) (hp : p ∈ S)
    (hc : ContDiffAt ℝ ∞ c 0) (hc0 : c 0 = p.1) (hcd : deriv c 0 ≠ 0)
    (hcS : ∀ᶠ t in 𝓝 0, (c t, p.2) ∈ S) (hc' : ContDiffAt ℝ ∞ c' 0) (hc'0 : c' 0 = p.1)
    (hc'd : deriv c' 0 ≠ 0) (hc'S : ∀ᶠ t in 𝓝 0, (c' t, p.2) ∈ S) :
    ∃ α : ℝ → ℝ, ContDiffAt ℝ ∞ α 0 ∧ α 0 = 0 ∧ deriv α 0 ≠ 0 ∧ c' =ᶠ[𝓝 0] c ∘ α := by
  let T := Submodule.span ℝ (tangentConeAt ℝ {e | (e, p.2) ∈ S} p.1)
  obtain ⟨π₀, hπ₀⟩ := LinearMap.exists_leftInverse_of_injective T.subtype T.ker_subtype
  let π : (Fin (k + 1) → ℝ) →L[ℝ] T := π₀.toContinuousLinearMap
  obtain ⟨O, W, sec, -, hW, hpW, hsec, -, huniq⟩ :=
    hS.exists_graph hp rfl π fun y ↦ DFunLike.congr_fun hπ₀ y
  have hnhds : ∀ {γ : ℝ → Fin (k + 1) → ℝ}, ContDiffAt ℝ ∞ γ 0 → γ 0 = p.1 →
      ∀ᶠ t in 𝓝 0, (γ t, p.2) ∈ W := fun {γ} hγ hγ0 ↦
    (hγ.continuousAt.prodMk continuousAt_const).eventually
      (hW.mem_nhds (show (γ 0, p.2) ∈ W by rw [hγ0]; exact hpW))
  -- the velocity of the parameter shows in the tangent line
  have hu : π (deriv c 0) ≠ 0 := fun h0 ↦ hcd <| by
    have hs : HasFDerivAt (fun e ↦ sec (e, p.2)) (fderiv ℝ (fun e ↦ sec (e, p.2)) (π p.1))
        (π (c 0)) := by
      rw [hc0]
      exact ((hsec.1 (π p.1, p.2) (huniq p hpW hp).1).differentiableAt (by simp)).hasFDerivAt
    have hπc := π.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hc.differentiableAt (by simp)).hasDerivAt
    have he : c =ᶠ[𝓝 0] fun t ↦ sec (π (c t), p.2) := by
      filter_upwards [hcS, hnhds hc hc0] with t ht htW
      exact (huniq _ htW ht).2.symm
    rw [he.deriv_eq]
    refine (hs.comp_hasDerivAt (0 : ℝ) hπc).deriv.trans ?_
    rw [h0, map_zero]
  -- a coordinate on the tangent line
  have hT : Module.finrank ℝ T = 1 := hS.finrank_span_tangentConeAt hp
  choose φ hφ using (finrank_eq_one_iff_of_nonzero' _ hu).1 hT
  let ψ : T →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    { toFun := φ
      map_add' := fun x y ↦ smul_left_injective ℝ hu <| by simp [add_smul, hφ]
      map_smul' := fun a x ↦ smul_left_injective ℝ hu <| by simp [mul_smul, hφ] }
  have hψ : ∀ x : T, ψ x • π (deriv c 0) = x := hφ
  have hψu : ψ (π (deriv c 0)) = 1 := smul_left_injective ℝ hu (by simp [hψ])
  let g : ℝ → ℝ := fun t ↦ ψ (π (c t)) - ψ (π p.1)
  let g' : ℝ → ℝ := fun t ↦ ψ (π (c' t)) - ψ (π p.1)
  have hg : ContDiffAt ℝ ∞ g 0 :=
    ((ψ.comp π).contDiff.contDiffAt.comp (0 : ℝ) hc).sub contDiffAt_const
  have hg' : ContDiffAt ℝ ∞ g' 0 :=
    ((ψ.comp π).contDiff.contDiffAt.comp (0 : ℝ) hc').sub contDiffAt_const
  have hd : HasFDerivAt g ((ContinuousLinearEquiv.refl ℝ ℝ : ℝ ≃L[ℝ] ℝ) : ℝ →L[ℝ] ℝ) 0 := by
    have h := ((ψ.comp π).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      (hc.differentiableAt (by simp)).hasDerivAt).sub_const (ψ (π p.1))
    rw [show (ψ.comp π) (deriv c 0) = 1 from hψu] at h
    exact h.hasFDerivAt.congr_fderiv (ContinuousLinearMap.ext fun x ↦ by simp)
  have hg0 : g 0 = 0 := by simp [g, hc0]
  have hg'0 : g' 0 = 0 := by simp [g', hc'0]
  have hstrict := hg.hasStrictFDerivAt' hd (by simp)
  let α : ℝ → ℝ := fun t ↦ hstrict.localInverse g _ 0 (g' t)
  have hgg' : g' 0 = g 0 := hg'0.trans hg0.symm
  have hα0 : α 0 = 0 :=
    (congrArg (hstrict.localInverse g _ 0) hgg').trans hstrict.localInverse_apply_image
  have hα : ContDiffAt ℝ ∞ α 0 := by
    refine ContDiffAt.comp (0 : ℝ) ?_ hg'
    rw [hgg']
    exact hg.to_localInverse hd (by simp)
  have hinv : ∀ᶠ t in 𝓝 0, g (α t) = g' t := by
    refine (hg'.continuousAt.tendsto.mono_right ?_).eventually hstrict.eventually_right_inverse
    rw [hgg']
  have he : c' =ᶠ[𝓝 0] c ∘ α := by
    have hαt : Tendsto α (𝓝 0) (𝓝 0) := by
      simpa [hα0] using hα.continuousAt.tendsto
    filter_upwards [hinv, hc'S, hnhds hc' hc'0, hαt.eventually hcS,
      hαt.eventually (hnhds hc hc0)] with t ht htS htW hαS hαW
    have hπ : π (c (α t)) = π (c' t) := by
      rw [← hψ (π (c (α t))), sub_left_injective ht, hψ]
    change c' t = c (α t)
    refine ((huniq _ htW htS).2.symm.trans ?_).trans (huniq _ hαW hαS).2
    simp only [hπ]
  refine ⟨α, hα, hα0, fun h1 ↦ hc'd ?_, he⟩
  rw [he.deriv_eq, ((hc.differentiableAt (by simp)).hasDerivAt.scomp_of_eq (0 : ℝ)
    (hα.differentiableAt (by simp)).hasDerivAt hα0.symm).deriv, h1, zero_smul]

/-- **One parameter decides.** The height at a point of a family of curves is framed as soon as
the data of one parameter through it are. -/
theorem isFramedAt_of_parameter (hS : IsFibrewiseSubmanifold 1 S) (hp : p ∈ S)
    (hc : ContDiffAt ℝ ∞ c 0) (hc0 : c 0 = p.1) (hcd : deriv c 0 ≠ 0)
    (hcS : ∀ᶠ t in 𝓝 0, (c t, p.2) ∈ S) {w : Fin (k + 1) → ℝ}
    (h : heightData c w ∈ framedHeightData) : IsFramedAt {y | (y, p.2) ∈ S} p.1 w := by
  intro c' hc' hc'0 hc'd hc'S
  obtain ⟨α, hα, hα0, hαd, he⟩ :=
    exists_eventuallyEq_comp hS hp hc hc0 hcd hcS hc' hc'0 hc'd hc'S
  exact heightData_mem_of_comp hc hα hα0 hαd he h

end TangleGeneral.Generation
