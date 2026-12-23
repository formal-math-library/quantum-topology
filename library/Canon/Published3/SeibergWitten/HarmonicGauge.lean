/-
Harmonic gauge transformations of a three-manifold.
-/
import Canon.Lemmas.Manifold.FrameHodge.Harmonic
import Mathlib.Geometry.Manifold.Algebra.SmoothFunctions
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Harmonic gauge transformations

A gauge transformation of Seiberg-Witten theory is a map `γ` from the three-manifold to the unit
circle.  It changes the connections by the imaginary one-form `2 γ⁻¹ dγ`.  The transformations for
which this form is harmonic are the ones that are left after the Coulomb gauge is fixed.

## Main definitions

* `Published3.SeibergWitten.gaugeForm e γ`: the real one-form `-i γ⁻¹ dγ`.
* `Published3.SeibergWitten.harmonicGauge he`: the group of harmonic gauge transformations.
-/

open scoped Manifold ContDiff
open Set Manifold

noncomputable section

namespace Published3.SeibergWitten

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The real one-form `-i γ⁻¹ dγ` of a map `γ` from the manifold to the unit circle, the pull-back
of the angular form of the circle, by its components `Im (γ⁻¹ (e i γ))` in the frame `e`.

See more: bohn-intro-sw-3-manifolds p.17
Convention: the source's one-form `γ⁻¹ dγ` is imaginary and is divided by `i`; `γ` is a complex function, meant to be differentiable of modulus one. -/
def gaugeForm {ι : Type*} (e : ι → (x : M) → TangentSpace I x) (γ : M → ℂ) (x : M) (i : ι) : ℝ :=
  ((γ x)⁻¹ * frameDeriv e i γ x).im

variable [IsManifold I ∞ M] {e : Fin 3 → (x : M) → TangentSpace I x}

omit [IsManifold I ∞ M] in
/-- A smooth map to the unit circle is smooth as a complex function. -/
theorem contMDiff_coe_circle (γ : C^∞⟮I, M; 𝓡 1, Circle⟯) :
    ContMDiff I 𝓘(ℝ, ℂ) ∞ fun x => (γ x : ℂ) := by
  have := finrank_real_complex_fact'
  have hc : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (fun z : Circle => (z : ℂ)) := contMDiff_coe_sphere
  exact hc.comp γ.contMDiff

omit [IsManifold I ∞ M] in
/-- The one-form of a product of gauge transformations is the sum of their one-forms. -/
theorem gaugeForm_mul (γ δ : C^∞⟮I, M; 𝓡 1, Circle⟯) :
    gaugeForm e (fun x => ((γ * δ) x : ℂ)) =
      gaugeForm e (fun x => (γ x : ℂ)) + gaugeForm e fun x => (δ x : ℂ) := by
  funext x i
  have h := frameDeriv_fun_mul e i ((contMDiff_coe_circle γ).mdifferentiableAt (x := x) (by simp))
    ((contMDiff_coe_circle δ).mdifferentiableAt (by simp))
  simp only [gaugeForm, ContMDiffMap.coe_mul, Pi.mul_apply, Circle.coe_mul, h, Pi.add_apply,
    ← Complex.add_im]
  congr 1
  field_simp [Circle.coe_ne_zero]
  ring

/-- The group of **harmonic gauge transformations** of a three-manifold: the smooth maps `γ` to the
unit circle for which the one-form `γ⁻¹ dγ` is harmonic, that is, closed and co-closed for the
metric that makes the frame `e` orthonormal. It is the preimage of the space of harmonic one-forms
under the homomorphism `γ ↦ -i γ⁻¹ dγ`.

Original citation: Kronheimer, Mrowka, Monopoles and Three-Manifolds.
See more: standard notion (Khandhawit, Lin and Sasahira, Unfolded Seiberg-Witten Floer spectra, I: Definition
and invariance, arXiv:1604.08240, §2) -/
def harmonicGauge (he : IsLocalFrameOn I E ∞ e univ) : Subgroup C^∞⟮I, M; 𝓡 1, Circle⟯ :=
  (AddSubgroup.toSubgroup (FrameHodge.harmonicForms he).toAddSubgroup).comap
    (MonoidHom.mk' (fun γ => .ofAdd (gaugeForm e fun x => (γ x : ℂ))) gaugeForm_mul)

end Published3.SeibergWitten
