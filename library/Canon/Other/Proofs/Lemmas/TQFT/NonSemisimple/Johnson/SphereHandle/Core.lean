import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Johnson.SphereHandle.Function
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Johnson.SphereHandle.Outward
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Johnson.SphereHandle.Profiles
import Mathlib.Analysis.Calculus.LineDeriv.Basic

/-!
# The level near the core of a meridian disc

The new solid torus read with the angle first is a chart of space in which the two meridian discs
of the level are slices and the function increases with the first coordinate, so whether the level
is outward there is whether this chart is positive.

## Main results

* `Canon.SphereHandle.coreMap_chart`
* `Canon.SphereHandle.isOutward_core_iff`
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff

namespace Canon.SphereHandle

private abbrev E2 := EuclideanSpace ℝ (Fin 2)
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The coordinates of the new solid torus about the disc of angle `t₀`, the angle run with the
sign `ε`. -/
def coreCoord (t₀ ε : ℝ) (y : E3) : ℝ × ℂ := (t₀ + ε * y 0, ⟨y 1, ε * y 2⟩)

lemma contDiff_coreCoord (t₀ ε : ℝ) : ContDiff ℝ ∞ (coreCoord t₀ ε) := by
  have : coreCoord t₀ ε = fun y : E3 ↦
      (t₀ + ε * y 0, (y 1 : ℂ) + ((ε * y 2 : ℝ) : ℂ) * Complex.I) :=
    funext fun y ↦ Prod.ext rfl (Complex.ext (by simp [coreCoord]) (by simp [coreCoord]))
  rw [this]
  exact (by fun_prop : ContDiff ℝ ∞ fun y : E3 ↦ t₀ + ε * y 0).prodMk
    (((Complex.ofRealCLM.contDiff.comp (by fun_prop : ContDiff ℝ ∞ fun y : E3 ↦ y 1))).add
      ((Complex.ofRealCLM.contDiff.comp (by fun_prop : ContDiff ℝ ∞ fun y : E3 ↦ ε * y 2)).mul
        contDiff_const))

lemma isLocalDiffeomorph_coreCoord (t₀ : ℝ) {ε : ℝ} (hε : ε * ε = 1) :
    IsLocalDiffeomorph (𝓡 3) 𝓘(ℝ, ℝ × ℂ) ∞ (coreCoord t₀ ε) := fun y ↦ by
  refine isLocalDiffeomorphAt_of_leftInverse SliceBox.finrank_prod_complex.symm
    (.of_forall fun z ↦ (contDiff_coreCoord t₀ ε).contDiffAt)
    (g := fun q : ℝ × ℂ ↦ !₂[ε * (q.1 - t₀), q.2.re, ε * q.2.im])
    (.of_forall fun q ↦ ?_) (.of_forall fun z ↦ ?_)
  · refine (contDiff_euclidean.2 fun i ↦ ?_).contDiffAt
    have hre : ContDiff ℝ ∞ fun p : ℝ × ℂ => p.2.re := Complex.reCLM.contDiff.comp contDiff_snd
    have him : ContDiff ℝ ∞ fun p : ℝ × ℂ => p.2.im := Complex.imCLM.contDiff.comp contDiff_snd
    fin_cases i <;> simp <;> fun_prop
  · ext i
    fin_cases i <;> simp [coreCoord, ← mul_assoc, hε]

variable {N : Type*} [TopologicalSpace N] [ChartedSpace E3 N] [IsManifold (𝓡 3) ∞ N]
  {oN : ManifoldOrientation (𝓡 3) N} {M : Type*} [TopologicalSpace M] [ChartedSpace E3 M]
  [IsManifold (𝓡 3) ∞ M] {oM : ManifoldOrientation (𝓡 3) M}
  {τ : Fin 1 → ℝ × ℂ → M} {σ : Fin 1 → ℝ × ℂ → N} {ψ : M → N}

/-- The new solid torus in these coordinates. -/
def coreMap (σ : Fin 1 → ℝ × ℂ → N) (t₀ ε : ℝ) (y : E3) : N := σ 0 (coreCoord t₀ ε y)

omit [IsManifold (𝓡 3) ∞ N] in
lemma coreMap_slice (t₀ ε : ℝ) (x : E2) :
    coreMap σ t₀ ε (slice x) = σ 0 (t₀, ⟨x 0, ε * x 1⟩) := by
  simp [coreMap, coreCoord, slice_apply]

/-- These coordinates are charts, and all are positive if one is. -/
theorem coreMap_chart (h : IsSurgeryExchange oM oN τ σ ψ) (t₀ : ℝ) {ε : ℝ} (hε : ε * ε = 1) :
    IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (coreMap σ t₀ ε) ∧
      ∀ p q, PreservesOrientationAt (standardOrientation 3) oN (coreMap σ t₀ ε) p →
        PreservesOrientationAt (standardOrientation 3) oN (coreMap σ t₀ ε) q := by
  have hl : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (coreMap σ t₀ ε) := fun y ↦
    (isLocalDiffeomorph_coreCoord t₀ hε y).comp (g := σ 0)
      (hg := h.target_tubes.isLocalDiffeomorph 0 _)
  exact ⟨hl, fun p q hp ↦ PreservesOrientationAt.of_isPreconnected isPreconnected_univ
    (fun z _ ↦ (hl z).contMDiffAt.of_le (by simp))
    (fun z _ ↦ bijective_differential (hl z) (by simp)) (mem_univ p) hp (mem_univ q)⟩

lemma differential_coreMap_pos (h : IsSurgeryExchange oM oN τ σ ψ) {g : N → ℝ}
    (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g) (hgσ : ∀ p, g (σ 0 p) = handleValue p) {t₀ ε : ℝ}
    (hε : ε * ε = 1) (hcos : ε * Real.cos (2 * Real.pi * t₀) = 1) (x : E2) :
    0 < differential (𝓡 3) 𝓘(ℝ, ℝ) g (coreMap σ t₀ ε (slice x))
      (differential (𝓡 3) (𝓡 3) (coreMap σ t₀ ε) (slice x) (planeHeight (0, 1))) := by
  rw [← ContinuousLinearMap.comp_apply, ← differential_comp (hg.mdifferentiableAt (by simp))
    (((coreMap_chart h t₀ hε).1 _).mdifferentiableAt (by simp))]
  have he : g ∘ coreMap σ t₀ ε = handleValue ∘ coreCoord t₀ ε := funext fun y ↦ hgσ _
  rw [he, differential, mfderiv_eq_fderiv]
  set z : ℂ := ⟨x 0, ε * x 1⟩
  set G := smoothRoot (‖z‖ ^ 2 / (4 * (1 + ‖z‖ ^ 2)))
  have hline : ∀ s : ℝ, (handleValue ∘ coreCoord t₀ ε) (slice x + s • planeHeight (0, 1)) =
      Real.sin (2 * Real.pi * (t₀ + ε * s)) * G := fun s ↦ by
    simp [handleValue, coreCoord, slice_apply, planeHeight_apply, z, G]
  have hd : DifferentiableAt ℝ (handleValue ∘ coreCoord t₀ ε) (slice x) :=
    ((contDiff_handleValue.comp (contDiff_coreCoord t₀ ε)).differentiable (by simp)) _
  have h1 : HasDerivAt (fun s : ℝ ↦ Real.sin (2 * Real.pi * (t₀ + ε * s)) * G)
      (Real.cos (2 * Real.pi * (t₀ + ε * 0)) * (2 * Real.pi * ε) * G) 0 := by
    refine (HasDerivAt.sin ?_).mul_const G
    simpa using (((hasDerivAt_id (0 : ℝ)).const_mul ε).const_add t₀).const_mul (2 * Real.pi)
  have hu : fderiv ℝ (handleValue ∘ coreCoord t₀ ε) (slice x) (planeHeight (0, 1)) =
      Real.cos (2 * Real.pi * (t₀ + ε * 0)) * (2 * Real.pi * ε) * G :=
    HasDerivAt.unique (hd.hasFDerivAt.hasLineDerivAt (planeHeight (0, 1)))
      (h1.congr_of_eventuallyEq (.of_forall hline))
  refine lt_of_lt_of_eq ?_ hu.symm
  rw [mul_zero, add_zero, show Real.cos (2 * Real.pi * t₀) * (2 * Real.pi * ε) =
    2 * Real.pi * (ε * Real.cos (2 * Real.pi * t₀)) by ring, hcos, mul_one]
  exact mul_pos Real.two_pi_pos (smoothRoot_pos _)

/-- A level which near a point is a meridian disc in these coordinates is immersed and regular
there, and is outward just when the coordinates are positive. -/
theorem isOutward_core_iff (h : IsSurgeryExchange oM oN τ σ ψ) {g : N → ℝ}
    (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g) (hgσ : ∀ p, g (σ 0 p) = handleValue p) {t₀ ε : ℝ}
    (hε : ε * ε = 1) (hcos : ε * Real.cos (2 * Real.pi * t₀) = 1)
    (hsin : Real.sin (2 * Real.pi * t₀) = 0) {T : Type*} [TopologicalSpace T] [ChartedSpace E2 T]
    [IsManifold (𝓡 2) ∞ T] {oT : ManifoldOrientation (𝓡 2) T} {e' : T → N} {χ : T → E2} {y : T}
    (hχ : IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ χ y)
    (hχo : PreservesOrientationAt oT (standardOrientation 2) χ y)
    (he : e' =ᶠ[𝓝 y] fun z ↦ coreMap σ t₀ ε (slice (χ z))) :
    ContMDiffAt (𝓡 2) (𝓡 3) ∞ e' y ∧ Injective (differential (𝓡 2) (𝓡 3) e' y) ∧
      differential (𝓡 3) 𝓘(ℝ, ℝ) g (e' y) ≠ 0 ∧
      (IsOutward oT oN g e' y ↔
        PreservesOrientationAt (standardOrientation 3) oN (coreMap σ t₀ ε) (slice (χ y))) := by
  have hF := (coreMap_chart h t₀ hε).1 (slice (χ y))
  have hpos := differential_coreMap_pos h hg hgσ hε hcos (χ y)
  rw [← show e' y = coreMap σ t₀ ε (slice (χ y)) from he.self_of_nhds] at hpos
  have hzero : g ∘ e' =ᶠ[𝓝 y] fun _ ↦ 0 := he.mono fun z hz ↦ by
    simp only [comp_apply, hz, coreMap_slice, hgσ, handleValue, hsin, zero_mul]
  obtain ⟨hi, hiff⟩ := isOutward_chart_iff hF hχ hχo he (hg.mdifferentiableAt (by simp)) hzero hpos
  have hsm : ContMDiffAt (𝓡 2) (𝓡 3) ∞ (coreMap σ t₀ ε ∘ slice ∘ χ) y :=
    hF.contMDiffAt.comp y (slice.contDiff.contMDiff.contMDiffAt.comp y hχ.contMDiffAt)
  refine ⟨hsm.congr_of_eventuallyEq he, hi, fun h0 ↦ ?_, hiff⟩
  rw [h0] at hpos
  exact lt_irrefl (0 : ℝ) hpos

end Canon.SphereHandle

end
