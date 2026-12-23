import Canon.Other.Proofs.Lemmas.Manifold.SmoothDisc.Curves
import Canon.Other.Proofs.Lemmas.Skein.MarkedDiagram
import Canon.Other.Proofs.Lemmas.Manifold.Marked.Disc
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Curve diagrams on the marked disc from plane curves

A family of smooth plane curves inside the unit disc gives a curve diagram on a marked disc, when
it satisfies the conditions of a transverse multicurve in plane coordinates.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter

namespace Canon

open SmoothDisc MarkedSurface

namespace discSurface

variable {P : Finset SmoothDisc} {n : ℕ}

/-- The conditions of a transverse multicurve on the marked disc for plane curves. -/
structure IsPlaneMulticurve (P : Finset SmoothDisc) (isArc : Fin n → Bool)
    (γ : Fin n → ℝ → EuclideanSpace ℝ (Fin 2)) : Prop where
  smooth : ∀ i, ContDiff ℝ ∞ (γ i)
  periodic : ∀ i, isArc i = false → Function.Periodic (γ i) 1
  deriv_ne : ∀ i, ∀ t ∈ paramDomain (isArc i), deriv (γ i) t ≠ 0
  end_norm : ∀ i, isArc i = true → ∀ b, ‖γ i (endParam b)‖ = 1
  end_mem : ∀ i, isArc i = true → ∀ b, clamp (γ i (endParam b)) ∈ P
  end_radial : ∀ i, isArc i = true → ∀ b, γ i (endParam b) 0 * deriv (γ i) (endParam b) 0 +
    γ i (endParam b) 1 * deriv (γ i) (endParam b) 1 ≠ 0
  inner_norm : ∀ i, ∀ t ∈ innerDomain (isArc i), ‖γ i t‖ < 1
  inner_notMem : ∀ i, ∀ t ∈ innerDomain (isArc i), clamp (γ i t) ∉ P
  crossing : ∀ i j, ∀ s ∈ innerDomain (isArc i), ∀ t ∈ innerDomain (isArc j), γ i s = γ j t →
    ¬(i = j ∧ ∃ k : ℤ, t = s + k) → cross (deriv (γ i) s) (deriv (γ j) t) ≠ 0
  double : ∀ i j k, ∀ r ∈ innerDomain (isArc i), ∀ s ∈ innerDomain (isArc j),
    ∀ t ∈ innerDomain (isArc k), γ i r = γ j s → γ j s = γ k t →
    (i = j ∧ ∃ m : ℤ, s = r + m) ∨ (j = k ∧ ∃ m : ℤ, t = s + m) ∨ (i = k ∧ ∃ m : ℤ, t = r + m)
  rays : ∀ i j, isArc i = true → isArc j = true → ∀ a b,
    γ i (endParam a) = γ j (endParam b) → ¬(i = j ∧ a = b) → ∀ r : ℝ, 0 < r →
    (bif a then (-1 : ℝ) else 1) • deriv (γ i) (endParam a) ≠
      r • (bif b then (-1 : ℝ) else 1) • deriv (γ j) (endParam b)

namespace IsPlaneMulticurve

variable {isArc : Fin n → Bool} {γ : Fin n → ℝ → EuclideanSpace ℝ (Fin 2)}

lemma norm_le (h : IsPlaneMulticurve P isArc γ) (i : Fin n) {t : ℝ}
    (ht : t ∈ paramDomain (isArc i)) : ‖γ i t‖ ≤ 1 := by
  rcases mem_innerDomain_or_eq_endParam ht with hi | ⟨hi, b, rfl⟩
  · exact (h.inner_norm i t hi).le
  · exact (h.end_norm i hi b).le

lemma velocity (h : IsPlaneMulticurve P isArc γ) (i : Fin n) {t : ℝ}
    (ht : t ∈ paramDomain (isArc i)) :
    curveVelocityWithin (discSurface P) (isArc i) (clamp ∘ γ i) t =
      chartJac (clamp (γ i t)) (deriv (γ i) t) := by
  refine mfderivWithin_clamp (h.smooth i) (fun u hu => h.norm_le i hu) ht ?_
  revert ht
  cases isArc i <;> intro ht
  · exact uniqueDiffWithinAt_univ
  · exact uniqueDiffOn_Icc one_pos t ht

lemma endVelocity_eq (h : IsPlaneMulticurve P isArc γ) {i : Fin n} (hi : isArc i = true)
    (b : Bool) : endVelocity (discSurface P) (clamp ∘ γ i) b =
      chartJac (clamp (γ i (endParam b)))
        ((bif b then (-1 : ℝ) else 1) • deriv (γ i) (endParam b)) := by
  have := h.velocity i (t := endParam b) (hi ▸ endParam_mem_paramDomain b)
  rw [hi] at this
  rw [endVelocity, this, map_smul]

lemma eq_of_clamp_eq (h : IsPlaneMulticurve P isArc γ) {i j : Fin n} {s t : ℝ}
    (hs : s ∈ paramDomain (isArc i)) (ht : t ∈ paramDomain (isArc j))
    (he : clamp (γ i s) = clamp (γ j t)) : γ i s = γ j t := by
  simpa [val_clamp (h.norm_le i hs), val_clamp (h.norm_le j ht)] using
    congrArg SmoothDisc.val he

lemma isTransverse (h : IsPlaneMulticurve P isArc γ) :
    IsTransverseMulticurve (discSurface P) isArc fun i => clamp ∘ γ i := by
  refine ⟨fun i hi t => congrArg clamp (h.periodic i hi t),
    fun i => contMDiffOn_clamp (h.smooth i) fun u hu => h.norm_le i hu, fun i t ht h0 => ?_,
    fun i hi b => ⟨h.end_mem i hi b, fun _ => ?_⟩, fun i t ht => ⟨?_, h.inner_notMem i t ht⟩,
    fun i j s hs t ht he hne => ?_, fun i j k r hr s hs t ht he he' => ?_,
    fun i j hi hj a b he hne r hr heq => ?_⟩
  · rw [h.velocity i ht] at h0
    exact h.deriv_ne i t ht (SmoothDisc.chartJac_injective _ (h0.trans (map_zero _).symm))
  · rw [h.endVelocity_eq hi b]
    refine chartJac_zero_ne (by rw [val_clamp (h.end_norm i hi b).le, h.end_norm i hi b]) ?_
    rw [val_clamp (h.end_norm i hi b).le]
    cases b
    · simpa using h.end_radial i hi false
    · simpa using fun e => h.end_radial i hi true (by linear_combination -e)
  · exact mem_interior_iff.2 (by
      show ‖(clamp (γ i t)).val‖ < 1
      rw [val_clamp (h.inner_norm i t ht).le]; exact h.inner_norm i t ht)
  · have he' := h.eq_of_clamp_eq (innerDomain_subset _ hs) (innerDomain_subset _ ht) he
    rw [h.velocity i (innerDomain_subset _ hs), h.velocity j (innerDomain_subset _ ht), ← he']
    refine linearIndependent_of_cross ?_
    rw [cross_chartJac]
    exact h.crossing i j s hs t ht he' hne
  · exact h.double i j k r hr s hs t ht
      (h.eq_of_clamp_eq (innerDomain_subset _ hr) (innerDomain_subset _ hs) he)
      (h.eq_of_clamp_eq (innerDomain_subset _ hs) (innerDomain_subset _ ht) he')
  · have he' := h.eq_of_clamp_eq (hi ▸ endParam_mem_paramDomain a)
      (hj ▸ endParam_mem_paramDomain b) he
    rw [h.endVelocity_eq hi a, h.endVelocity_eq hj b, ← he', ← map_smul] at heq
    exact h.rays i j hi hj a b he' hne r hr (SmoothDisc.chartJac_injective _ heq)

end IsPlaneMulticurve

/-- The curve diagram on the marked disc of a family of plane curves. -/
def diagram (P : Finset SmoothDisc) (isArc : Fin n → Bool)
    (γ : Fin n → ℝ → EuclideanSpace ℝ (Fin 2)) (h : IsPlaneMulticurve P isArc γ) :
    CurveDiagram (discSurface P) where
  numCurves := n
  isArc := isArc
  curve i := clamp ∘ γ i
  isTransverse := h.isTransverse

end discSurface

end Canon
