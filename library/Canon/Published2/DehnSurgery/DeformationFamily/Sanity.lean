/-
Tests of the families of deformations of a complete hyperbolic structure.
-/
import Canon.Hyperbolic.DeformationSpace.Sanity
import Canon.Hyperbolic.GeneralizedDehnSurgery.Sanity
import Canon.Lemmas.Links2.DehnSurgery.SquareCusp
import Canon.Published2.DehnSurgery.DeformationFamily
import Canon.Published2.HyperbolicDeformation.Deformation
import Mathlib.Analysis.LocallyConvex.BalancedCoreHull

/-!
# Families of deformations parametrised by the lengths of the meridians: tests

* The deformations of the square cusp are a family of this kind (`isDeformationFamily_deformation`).
  A constant family is not (`not_isDeformationFamily_const`), nor is a family with the right complex
  lengths that is not continuous (`not_isDeformationFamily_ite`).
* The structures of a family are joined to the complete structure by deformations
  (`eventually_isDeformation`).
* An end that is a cusp has the parameter zero (`eventually_eq_zero_of_isCuspEnd`).
-/

namespace Published2.DehnSurgery.DeformationFamilyTests

open Hyperbolic Topology Filter

/-- The deformations of the square cusp are parametrised by the complex length of the meridian. -/
theorem isDeformationFamily_deformation :
    IsDeformationFamily (fun _ : Unit => meridian) (fun _ => longitude)
      fun u => deformation (u ()) :=
  ⟨congrArg _ deformation_zero, Set.univ, univ_mem,
    (continuous_deformation.comp (continuous_apply ())).continuousOn, fun u _ _ =>
      ⟨_, _, isComplexLength_deformation (u ()), by simp [length_apply]⟩⟩

/-- The constant family is not parametrised by the complex length of the meridian. -/
theorem not_isDeformationFamily_const :
    ¬ IsDeformationFamily (fun _ : Unit => meridian) (fun _ => longitude)
      fun _ => squareCusp.developingPair := by
  rintro ⟨-, U, hU, -, h⟩
  have h1 : ∀ᶠ w : ℂ in 𝓝 0, (fun _ => w) ∈ U :=
    (continuous_pi fun _ => continuous_id).tendsto' 0 0 rfl hU
  obtain ⟨w, hw, hw0⟩ := ((h1.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin : {0}ᶜ ∈ 𝓝[≠] (0 : ℂ))).exists
  obtain ⟨g, L, hL, h2⟩ := h _ hw ()
  rw [((DevelopingPair.isComplexLength_developingPair_iff (translation_apply 1)
    (translation_apply Complex.I)).1 hL).2] at h2
  exact hw0 h2.symm

/-- The family that jumps from the parameter `u` to the parameter `-u` has the right complex
lengths, since the axis has no preferred direction, but it is not continuous. -/
theorem not_isDeformationFamily_ite :
    ¬ IsDeformationFamily (fun _ : Unit => meridian) (fun _ => longitude)
      fun u => if 0 ≤ (u ()).re then deformation (u ()) else deformation (-u ()) := by
  rintro ⟨-, U, hU, hc, -⟩
  have h1 : ∀ᶠ s : ℝ in 𝓝 0, U ∈ 𝓝 fun _ : Unit => (s : ℂ) * Complex.I :=
    (continuous_pi fun _ => Complex.continuous_ofReal.mul_const Complex.I).tendsto' 0 0
      (by ext; simp) (eventually_mem_nhds_iff.2 hU)
  obtain ⟨s, hs, hs0⟩ := ((h1.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin : {0}ᶜ ∈ 𝓝[≠] (0 : ℝ))).exists
  let p : Hyperbolic.UpperHalfSpace := Hyperbolic.UpperHalfSpace.mk 0 1 one_pos
  have h2 := (DevelopingPair.continuous_dev_apply p).continuousAt.comp (hc.continuousAt hs)
  have h3 : Tendsto (fun (r : ℝ) (_ : Unit) => (s : ℂ) * Complex.I - r) (𝓝[>] 0)
      (𝓝 fun _ => (s : ℂ) * Complex.I) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds ?_
    exact (continuous_pi fun _ => continuous_const.sub Complex.continuous_ofReal).tendsto' _ _
      (by ext; simp)
  have h4 := h2.tendsto.comp h3
  have h5 : Tendsto (fun r : ℝ => (deformation (-(s * Complex.I - r))).dev p) (𝓝[>] 0)
      (𝓝 ((deformation (-(s * Complex.I))).dev p)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds ?_
    exact ((DevelopingPair.continuous_dev_apply p).comp (continuous_deformation.comp
      (by fun_prop : Continuous fun r : ℝ => -(s * Complex.I - r)))).tendsto' _ _ (by simp)
  have h6 := tendsto_nhds_unique (h4.congr' ?_) h5
  · have h7 : (deformation (s * Complex.I)).dev p = (deformation (-(s * Complex.I))).dev p := by
      simpa using h6
    have h8 : s * Complex.I * (cuspDev (s * Complex.I) p).z + 1 =
        ((√(1 + s ^ 2) : ℝ) : ℂ)⁻¹ := by
      rw [mul_cuspDev_z_add_one]
      simp [p]
    have h9 : -(s * Complex.I) * (cuspDev (s * Complex.I) p).z + 1 =
        ((√(1 + s ^ 2) : ℝ) : ℂ)⁻¹ := by
      rw [show cuspDev (s * Complex.I) p = cuspDev (-(s * Complex.I)) p from h7,
        mul_cuspDev_z_add_one]
      simp [p]
    have h10 : ((√(1 + s ^ 2) : ℝ) : ℂ)⁻¹ = 1 := by linear_combination -(h8 + h9) / 2
    have h11 : √(1 + s ^ 2) = 1 := by exact_mod_cast inv_eq_one.1 h10
    exact hs0 (pow_eq_zero_iff two_ne_zero |>.1 (by linarith [Real.sqrt_eq_one.1 h11]))
  · filter_upwards [self_mem_nhdsWithin] with r hr
    have h7 : ¬ 0 ≤ (s * Complex.I - r).re := by simpa using hr
    exact congrArg (fun P : DevelopingPair squareCusp.homeomorph => P.dev p) (if_neg h7)

variable {X : Type*} [TopologicalSpace X] {S : CompleteStructure X} {ι : Type*} {m l : ι → S.Γ}
  {F : (ι → ℂ) → DevelopingPair S.homeomorph}

/-- The structures with small parameters are joined to the complete structure by deformations. -/
theorem eventually_isDeformation (hF : IsDeformationFamily m l F) :
    ∀ᶠ u : ι → ℂ in 𝓝 0, HyperbolicDeformation.IsDeformation S.developingPair
      fun s => F ((s : ℝ) • u) := by
  obtain ⟨h0, U, hU, hc, -⟩ := hF
  obtain ⟨V, ⟨hV, hb⟩, hVU⟩ := (nhds_basis_balanced ℝ (ι → ℂ)).mem_iff.1 hU
  filter_upwards [hV] with u hu
  refine ⟨hc.comp_continuous (by fun_prop) fun s => hVU (hb.smul_mem ?_ hu), ?_⟩
  · rw [Real.norm_of_nonneg s.2.1]
    exact s.2.2
  · simpa using h0

/-- An end that is a cusp has the parameter zero. -/
theorem eventually_eq_zero_of_isCuspEnd (hF : IsDeformationFamily m l F) :
    ∀ᶠ u : ι → ℂ in 𝓝 0, ∀ i, (F u).IsCuspEnd (m i) (l i) → u i = 0 := by
  obtain ⟨-, U, hU, -, h⟩ := hF
  filter_upwards [hU] with u hu i hi
  obtain ⟨g, L, ⟨hg, ⟨rfl, -⟩ | ⟨-, hL⟩⟩, h1⟩ := h u hu i
  · exact h1.symm
  · exact absurd hL (hi.not_isAxialEndAlong hg)

end Published2.DehnSurgery.DeformationFamilyTests
