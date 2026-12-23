/-
The Chern–Simons invariant under diffeomorphisms.
-/
import Canon.Hyperbolic.ChernSimons
import Canon.Lemmas.Hyperbolic.StructureTransport
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.Virtual.SurfaceMap
import Mathlib.Geometry.Manifold.Diffeomorph

/-!
# The Chern–Simons invariant under diffeomorphisms

A complete hyperbolic structure is carried along a diffeomorphism with the same group, gauges and
fundamental domains.  So the Chern–Simons invariant is kept by diffeomorphisms that preserve
orientation.

## Main results

* `VolumeConjecture.Expansion.isChernSimonsInvariant_of_preserves`
-/

noncomputable section

open scoped Manifold ContDiff
open Hyperbolic Manifold

namespace VolumeConjecture.Expansion

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {M' : Type*} [TopologicalSpace M'] [ChartedSpace H M'] [IsManifold I 1 M']
  {o : Manifold.Orientation I M} {o' : Manifold.Orientation I M'}

/-- The inverse of a diffeomorphism that preserves orientation preserves it. -/
theorem preserves_symm (φ : M ≃ₘ^∞⟮I, I⟯ M') (hφ : o.Preserves o' φ) :
    o'.Preserves o φ.symm := fun y => by
  have hd : ∀ z, MDifferentiableAt I I φ.symm z := φ.symm.contMDiff.mdifferentiable (by simp)
  have hid : o.PreservesAt o (φ.symm ∘ φ) (φ.symm y) := by
    rw [show (φ.symm ∘ φ : M → M) = id from funext φ.symm_apply_apply]
    exact Manifold.Orientation.preservesAt_id o _
  have h := (hφ (φ.symm y)).of_comp_right hid (hd _)
    (φ.contMDiff.mdifferentiable (by simp) _)
  rwa [φ.apply_symm_apply] at h

/-- A structure carried along a diffeomorphism that preserves orientation stays positive. -/
theorem isPositive_transport (φ : M ≃ₘ^∞⟮I, I⟯ M') (hφ : o.Preserves o' φ)
    {S : CompleteStructure M} (hS : S.IsPositive o) :
    (S.transport φ.symm.toHomeomorph).IsPositive o' := fun x =>
  (hφ _).comp (hS x) (φ.contMDiff.mdifferentiable (by simp) _)
    (Virtual.mdifferentiableAt_of_preservesAt (hS x))

/-- **A diffeomorphism that preserves orientation keeps the Chern–Simons invariant.** -/
theorem isChernSimonsInvariant_of_preserves (φ : M ≃ₘ^∞⟮I, I⟯ M') (hφ : o.Preserves o' φ) {c : ℝ}
    (h : IsChernSimonsInvariant o c) : IsChernSimonsInvariant o' c := by
  obtain ⟨⟨S, g, F, h1, h2, h3, h4⟩, hall⟩ := h
  exact ⟨⟨S.transport φ.symm.toHomeomorph, g, F, isPositive_transport φ hφ h1, h2, h3, h4⟩,
    fun S' g' F' h1' h2' h3' h4' => hall (S'.transport φ.symm.symm.toHomeomorph) g' F'
      (isPositive_transport φ.symm (preserves_symm φ hφ) h1') h2' h3' h4'⟩

end VolumeConjecture.Expansion

end
