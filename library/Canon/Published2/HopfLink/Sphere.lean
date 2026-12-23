/-
The Hopf link of the 3-sphere as the pair of the two coordinate circles.
-/
import Canon.Knot.Basic
import Canon.Lemmas.Manifold.SphereCurve
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# The Hopf link of the 3-sphere

The 3-sphere is the unit sphere of `ℂ² = ℝ⁴`.  The Hopf link consists of its two coordinate circles:
the circle `z₂ = 0` and the circle `z₁ = 0`, which are fibres of the Hopf fibration.

## Main definition

* `Published2.HopfLink.sphereLink`: the Hopf link in the 3-sphere.
-/

open Metric
open scoped Manifold ContDiff

noncomputable section

namespace Published2.HopfLink

/-- A point of `ℝ⁴` lies in the unit sphere if the squares of its coordinates have the sum `1`. -/
private theorem mem_sphere {x : EuclideanSpace ℝ (Fin 4)}
    (h : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 = 1) : x ∈ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := by
  rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one,
    EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four, h, one_pow]

/-- A curve in the unit sphere is smooth if its coordinates are smooth. -/
private theorem contMDiff {γ : ℝ → EuclideanSpace ℝ (Fin 4)} (h : ∀ t, γ t ∈ sphere 0 1)
    (hγ : ∀ i, ContDiff ℝ ∞ fun t => γ t i) :
    ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ fun t => (⟨γ t, h t⟩ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  exact Manifold.contMDiff_sphere_of_contDiff (contDiff_euclidean.2 hγ) h

/-- A smooth curve in the unit sphere has a non-zero velocity if the derivatives of its coordinates
do not all vanish. -/
private theorem mfderiv_ne_zero {γ : ℝ → EuclideanSpace ℝ (Fin 4)} (h : ∀ t, γ t ∈ sphere 0 1)
    (hγ : ∀ i, ContDiff ℝ ∞ fun t => γ t i) (t : ℝ) (hd : ¬ ∀ i, deriv (fun s => γ s i) t = 0) :
    mfderiv 𝓘(ℝ, ℝ) (𝓡 3)
      (fun s => (⟨γ s, h s⟩ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) t ≠ 0 := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  refine Manifold.mfderiv_sphere_ne_zero_of_deriv_ne_zero
    ((contMDiff h hγ).mdifferentiableAt (by simp)) fun h0 => hd fun i => ?_
  have h1 : HasDerivAt γ 0 t := by
    rw [← h0]
    exact ((contDiff_euclidean.2 hγ).differentiable (by simp) t).hasDerivAt
  exact (((EuclideanSpace.proj i).hasFDerivAt.comp_hasDerivAt t h1).deriv).trans (map_zero _)

/-- Two real numbers with the same cosine and sine differ by a multiple of `2π`. -/
private theorem exists_int {s t : ℝ} (hc : Real.cos s = Real.cos t) (hs : Real.sin s = Real.sin t) :
    ∃ k : ℤ, s - t = k * (2 * Real.pi) := by
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 (Real.Angle.cos_sin_inj hc hs)
  exact ⟨k, hk.trans (mul_comm _ _)⟩

/-- The Hopf link in the 3-sphere, the unit sphere of `ℂ² = ℝ⁴`: its first component is the circle
`z₂ = 0`, run as `t ↦ (e^{it}, 0)`, and its second component is the circle `z₁ = 0`, run as
`t ↦ (0, e^{it})`.

See more: standard textbooks
Convention: the orientations are those of the fibres of the Hopf fibration, so that the linking number is `1`. -/
def sphereLink : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2 where
  toFun := ![fun t => ⟨!₂[Real.cos t, Real.sin t, 0, 0], mem_sphere (by simp)⟩,
    fun t => ⟨!₂[0, 0, Real.cos t, Real.sin t], mem_sphere (by simp)⟩]
  contMDiff' := Fin.forall_fin_two.2
    ⟨contMDiff _ fun i => by fin_cases i <;> simp <;> fun_prop,
      contMDiff _ fun i => by fin_cases i <;> simp <;> fun_prop⟩
  periodic' := Fin.forall_fin_two.2 ⟨fun t => by simp, fun t => by simp⟩
  mfderiv_ne_zero' := Fin.forall_fin_two.2
    ⟨fun t => mfderiv_ne_zero _ (fun i => by fin_cases i <;> simp <;> fun_prop) t fun h => by
        have h0 := h 0
        have h1 := h 1
        simp at h0 h1
        nlinarith [Real.sin_sq_add_cos_sq t],
      fun t => mfderiv_ne_zero _ (fun i => by fin_cases i <;> simp <;> fun_prop) t fun h => by
        have h2 := h 2
        have h3 := h 3
        simp at h2 h3
        nlinarith [Real.sin_sq_add_cos_sq t]⟩
  injective' := Fin.forall_fin_two.2
    ⟨Fin.forall_fin_two.2
      ⟨fun s t h => ⟨rfl, by simp at h; exact exists_int h.1 h.2⟩,
        fun s t h => by simp at h; nlinarith [Real.sin_sq_add_cos_sq s]⟩,
      Fin.forall_fin_two.2
      ⟨fun s t h => by simp at h; nlinarith [Real.sin_sq_add_cos_sq s],
        fun s t h => ⟨rfl, by simp at h; exact exists_int h.1 h.2⟩⟩⟩

end Published2.HopfLink
