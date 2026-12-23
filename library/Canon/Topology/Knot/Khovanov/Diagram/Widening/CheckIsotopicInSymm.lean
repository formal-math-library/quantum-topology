import Canon.Topology.Knot.Khovanov.Diagram

namespace Khovanov.PlaneDiagram

/-- Isotopy in `K` is symmetric. If `D'` is `D` moved by an isotopy `h` of `ℝ³` fixed off the
cylinder over `int K`, then `D` is `D'` moved by the isotopy `t ↦ h (1 - t) ∘ (h 1)⁻¹`: it starts
at the identity, is fixed off the same cylinder, and ends at `(h 1)⁻¹`; the components go back by
the inverse bijection and the parameters by the inverse reparametrisations.
Catalogue: qt-def-reidemeister-moves. -/
theorem IsotopicIn.symm {D D' : PlaneDiagram} {K : Set (ℝ × ℝ)} (h : D.IsotopicIn K D') :
    D'.IsotopicIn K D := by
  obtain ⟨h, hc, h0, hfix, σ, hσ⟩ := h
  refine ⟨fun t => (h 1).symm.trans (h (unitInterval.symm t)), ?_, ?_, ?_, σ.symm, fun i => ?_⟩
  · have hcont : Continuous
        (fun p : unitInterval × ((ℝ × ℝ) × ℝ) => h (unitInterval.symm p.1) ((h 1).symm p.2)) :=
      hc.comp ((unitInterval.continuous_symm.comp continuous_fst).prodMk
        ((h 1).symm.continuous.comp continuous_snd))
    exact hcont
  · refine Homeomorph.ext fun y => ?_
    show h (unitInterval.symm 0) ((h 1).symm y) = y
    rw [unitInterval.symm_zero, Homeomorph.apply_symm_apply]
  · intro t y hy
    have h1 : (h 1).symm y = y := (h 1).symm_apply_eq.2 (hfix 1 y hy).symm
    simp only [Homeomorph.trans_apply, h1]
    exact hfix _ y hy
  · obtain ⟨φ, hmono, hper, heq⟩ := hσ (σ.symm i)
    refine ⟨φ.symm, fun a b hab => ?_, fun s => ?_, fun s => ?_⟩
    · by_contra hle
      have e := hmono.monotone (not_lt.1 hle)
      rw [φ.apply_symm_apply, φ.apply_symm_apply] at e
      exact absurd hab (not_lt.2 e)
    · apply φ.injective
      rw [φ.apply_symm_apply, hper, φ.apply_symm_apply]
    · have e := heq (φ.symm s)
      rw [φ.apply_symm_apply, Equiv.apply_symm_apply] at e
      simp only [Homeomorph.trans_apply, unitInterval.symm_one, h0, Homeomorph.refl_apply]
      exact (h 1).symm_apply_eq.2 e.symm

end Khovanov.PlaneDiagram
