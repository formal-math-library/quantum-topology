/-
The conjugate of a Riemann surface, and the homeomorphisms that reverse the complex structure.
-/
import Canon.Geometry.Manifold.RiemannSurface
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Geometry.Manifold.MFDeriv.Defs

/-!
# The conjugate of a Riemann surface

The conjugate of a Riemann surface is the same surface with the opposite complex structure: its
charts are those of the surface followed by complex conjugation.  A map into a Riemann surface is
antiholomorphic when it is holomorphic as a map into the conjugate of this surface.

## Main definitions

* `Published3.ConjugateSurface S`: the conjugate of the Riemann surface `S`.
* `Published3.IsAntiBiholomorphic h`: the homeomorphism `h` and its inverse are antiholomorphic.
-/

open scoped Manifold ContDiff

namespace Published3

/-- The **conjugate** of the Riemann surface `S`: the surface `S` with the opposite complex
structure, in which multiplication by `i` is what multiplication by `-i` was.  Its charts are the
charts of `S` followed by complex conjugation.

Original citation: Huybrechts, Complex Geometry.
See more: standard notion (Kharlamov and Kulikov, Deformation inequivalent complex conjugated complex
structures and applications, arXiv:math/0111126, §1) -/
def ConjugateSurface (S : Type*) : Type _ :=
  S

namespace ConjugateSurface

variable {S : Type*} [TopologicalSpace S]

instance : TopologicalSpace (ConjugateSurface S) :=
  ‹TopologicalSpace S›

variable (S) in
/-- The identity map from a surface to its conjugate. -/
def of : S ≃ₜ ConjugateSurface S :=
  Homeomorph.refl S

/-- The chart `e` of the surface `S` followed by complex conjugation, a chart of the conjugate. -/
noncomputable def chart (e : OpenPartialHomeomorph S ℂ) :
    OpenPartialHomeomorph (ConjugateSurface S) ℂ :=
  (of S).symm.transOpenPartialHomeomorph (e.transHomeomorph Complex.conjCLE.toHomeomorph)

variable [ChartedSpace ℂ S]

noncomputable instance : ChartedSpace ℂ (ConjugateSurface S) where
  atlas := chart '' atlas ℂ S
  chartAt p := chart (chartAt ℂ ((of S).symm p))
  mem_chart_source p := mem_chart_source ℂ ((of S).symm p)
  chart_mem_atlas _ := Set.mem_image_of_mem _ (chart_mem_atlas ℂ _)

/-- The changes of charts of a Riemann surface are holomorphic. -/
theorem differentiableOn_changeOfCharts [IsManifold 𝓘(ℂ) ω S] {e e' : OpenPartialHomeomorph S ℂ}
    (he : e ∈ atlas ℂ S) (he' : e' ∈ atlas ℂ S) :
    DifferentiableOn ℂ (e' ∘ e.symm) (e.symm.trans e').source := by
  have h := (mem_groupoid_of_pregroupoid.1
    (HasGroupoid.compatible (G := contDiffGroupoid ω 𝓘(ℂ)) he he')).1
  simp only [contDiffPregroupoid, mfld_simps] at h
  exact h.differentiableOn (by simp)

instance [RiemannSurface S] : RiemannSurface (ConjugateSurface S) where
  toT2Space := inferInstanceAs (T2Space S)
  toIsManifold := by
    refine isManifold_of_contDiffOn 𝓘(ℂ) ω _ ?_
    rintro _ _ ⟨e, he, rfl⟩ ⟨e', he', rfl⟩
    have hs : 𝓘(ℂ).symm ⁻¹' ((chart e).symm.trans (chart e')).source ∩ Set.range 𝓘(ℂ) =
        starRingEnd ℂ ⁻¹' (e.symm.trans e').source := by
      rw [modelWithCornersSelf_coe, Set.range_id, Set.inter_univ]
      rfl
    rw [hs]
    refine DifferentiableOn.contDiffOn (fun z hz => ?_)
      ((e.symm.trans e').open_source.preimage Complex.continuous_conj)
    have h := ((differentiableOn_changeOfCharts he he').differentiableAt
      ((e.symm.trans e').open_source.mem_nhds hz)).conj_conj
    rw [Complex.conj_conj] at h
    exact h.differentiableWithinAt

end ConjugateSurface

/-- The homeomorphism `h` from the Riemann surface `S` to the Riemann surface `S'` is
**anti-biholomorphic**: `h` and its inverse are antiholomorphic, that is, they are holomorphic as
maps into the conjugates of `S'` and of `S`.

Original citation: Alling, Greenleaf, Foundations of the theory of Klein surfaces.
See more: standard notion (Kharlamov and Kulikov, Deformation inequivalent complex conjugated complex
structures and applications, arXiv:math/0111126, §1) -/
def IsAntiBiholomorphic {S S' : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
    [TopologicalSpace S'] [ChartedSpace ℂ S'] [RiemannSurface S'] (h : S ≃ₜ S') : Prop :=
  MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (ConjugateSurface.of S' ∘ h) ∧
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (ConjugateSurface.of S ∘ h.symm)

end Published3
