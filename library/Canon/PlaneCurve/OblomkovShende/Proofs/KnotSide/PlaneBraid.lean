/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.PlaneCurve.OblomkovShende.Proofs.KnotSide.PlaneLoop
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Recognising the braid of a loop of points

Loops of configurations of the half-plane and loops of points of the plane are the same through
`(r, z) ↦ z + i log r`.  So the braid of a loop of points may be read on any homotopic loop of
configurations, after any relabelling of the points.

## Main results

* `SkeinStructure.PlaneCurve.planeHomotopic_of_confHomotopic`.
* `SkeinStructure.PlaneCurve.HasPlaneBraid.of_relabel`: the labels do not matter.
* `SkeinStructure.PlaneCurve.HasPlaneBraid.of_holonomy`: the braid from a holonomy.
-/

open scoped ContDiff

noncomputable section

namespace SkeinStructure.PlaneCurve

open Braid

variable {A : Type*} {π : Equiv.Perm A} {Y Y' : A → ℝ → ℂ}

/-- Two loops of points drawn as homotopic loops of configurations are homotopic. -/
theorem planeHomotopic_of_confHomotopic
    (h : ConfHomotopic π (pageRadius Y) (pageHeight Y) (pageRadius Y') (pageHeight Y')) :
    PlaneHomotopic π Y Y' := by
  obtain ⟨R, T, hR, hT, hl, hR0, hT0, hR1, hT1⟩ := h
  let ρ : ℝ → ℝ := fun u => Real.smoothTransition u
  have hρ : ∀ u, ρ u ∈ Set.Icc (0 : ℝ) 1 := fun u =>
    ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
  refine ⟨fun u a θ => (T (ρ u) a θ : ℂ) + Real.log (R (ρ u) a θ) * Complex.I, fun a => ?_,
    fun u _ => ⟨fun a => ?_, fun θ a b hab => ?_, fun a θ => ?_⟩, ?_, ?_⟩
  · have hc : ContDiff ℝ ∞ fun p : ℝ × ℝ => (ρ p.1, p.2) :=
      (Real.smoothTransition.contDiff.comp contDiff_fst).prodMk contDiff_snd
    exact (Complex.ofRealCLM.contDiff.comp ((hT a).comp hc)).add
      ((Complex.ofRealCLM.contDiff.comp
        (((hR a).comp hc).log fun p => ((hl _ (hρ p.1)).pos a p.2).ne')).mul contDiff_const)
  · exact (Complex.ofRealCLM.contDiff.comp ((hl _ (hρ u)).contDiff_z a)).add
      ((Complex.ofRealCLM.contDiff.comp (((hl _ (hρ u)).contDiff_r a).log
        fun θ => ((hl _ (hρ u)).pos a θ).ne')).mul contDiff_const)
  · simp only [Complex.ext_iff, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im] at hab
    obtain ⟨hz, hr⟩ := hab
    exact (hl _ (hρ u)).inj θ a b
      (Real.log_injOn_pos ((hl _ (hρ u)).pos a θ) ((hl _ (hρ u)).pos b θ) (by linarith))
      (by linarith)
  · simp only [(hl _ (hρ u)).shift_r, (hl _ (hρ u)).shift_z]
  · funext a θ
    simp [ρ, hR0, hT0, pageRadius, pageHeight, Complex.re_add_im]
  · funext a θ
    simp [ρ, hR1, hT1, pageRadius, pageHeight, Complex.re_add_im,
      Real.smoothTransition.one_of_one_le le_rfl]

variable {n : ℕ} {ρ : Equiv.Perm (Fin n)} {Z : Fin n → ℝ → ℂ} {β : BraidGroup n}

/-- The braid does not depend on the labels of the points. -/
theorem HasPlaneBraid.of_relabel (e : Fin n ≃ Fin n) {σ : Equiv.Perm (Fin n)}
    (hσ : (e.symm.trans ρ).trans e = σ)
    (h : HasPlaneBraid σ (fun a => Z (e.symm a)) β) : HasPlaneBraid ρ Z β := by
  obtain ⟨e', w, r, z, hh, hr, hw⟩ := h
  have hh' := hh.relabel e.symm
  have hr' := hr.relabel e.symm
  have hπ : (e.symm.symm.trans σ).trans e.symm = ρ := by
    subst hσ
    ext a : 1
    simp
  rw [hπ] at hh'
  refine ⟨_, w, _, _, ?_, hr', hw⟩
  unfold pageRadius pageHeight at hh' ⊢
  simpa using hh'

/-- A loop of configurations homotopic to the loop of points gives the braid by its holonomy. -/
theorem HasPlaneBraid.of_holonomy {m : ℕ} {ρ : Equiv.Perm (Fin (m + 1))}
    {Z : Fin (m + 1) → ℝ → ℂ} {r z : Fin (m + 1) → ℝ → ℝ}
    (h : ConfHomotopic ρ (pageRadius Z) (pageHeight Z) r z) {g β : BraidGroup (m + 1)}
    (hg : Holonomy r z 0 (2 * Real.pi) g) (hc : IsConj g β) : HasPlaneBraid ρ Z β := by
  obtain ⟨e, w, r', z', hh, hread⟩ :=
    h.isConfLoop_right.exists_confHomotopic_readsOn (Equiv.refl (Fin (m + 1)))
  refine ⟨e, w, r', z', h.trans hh, hread, IsConj.trans ?_ hc⟩
  obtain ⟨R, T, hR, hT, hRT, rfl, rfl, rfl, rfl⟩ := hh
  refine (Holonomy.isConj_of_family (R := R) (Z := T) (π := ρ) (fun a => (hR a).continuous)
    (fun a => (hT a).continuous) (fun u hu θ _ a b hab => (hRT u hu).ne_or_ne θ hab)
    (fun u hu a => ?_) (fun u hu a => ?_) hg hread.holonomy).symm
  · simpa using (hRT u hu).shift_r a 0
  · simpa using (hRT u hu).shift_z a 0

end SkeinStructure.PlaneCurve
