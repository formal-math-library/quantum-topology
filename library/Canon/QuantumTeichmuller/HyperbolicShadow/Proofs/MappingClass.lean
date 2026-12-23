/-
The clause of the intertwiner invariant on the action of diffeomorphisms.
-/
import Canon.Lemmas.FareySet.SymmetryLifts
import Canon.Lemmas.QuantumTeichmuller.MappingClassAction
import Canon.QuantumTeichmuller.MappingClassAction
import Mathlib.Geometry.Manifold.Diffeomorph

/-!
# Lifts of diffeomorphisms and their action

Every orientation-preserving diffeomorphism lifts to symmetries of the Farey set, and each of
these has exactly one action on the quantum Teichmüller space.

## Main results

* `FareySet.IdealTriangulation.existsUnique_isMappingClassAction`: one action for each symmetry.
* `QuantumTeichmuller.punctured_mappingClassAction`: the clause.
-/

open scoped Manifold ContDiff
open FareySet FareySet.IdealTriangulation

namespace FareySet

variable {S : Type*} [TopologicalSpace S] {G : Type*} {C : Type*} [Group G] [CircularOrder C]
  [MulAction G C] {E : Type*} [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → S} {cusp : C → Filter E} {ι : Type*} [Fintype ι] [DecidableEq ι] {R : Type*}
  [CommRing R] [IsDomain R]

/-- A symmetry of the Farey set has exactly one action on the quantum Teichmüller space. -/
theorem IdealTriangulation.existsUnique_isMappingClassAction (κ : Rˣ) (φ : orderNormalizer G C) :
    ∃! Ψ : quantumTeichmullerSpace G p cusp ι κ ≃ₐ[R] quantumTeichmullerSpace G p cusp ι κ,
      IsMappingClassAction κ φ Ψ := by
  refine ⟨symmAction κ φ, ⟨fun T => innerFractionSymmEquiv κ φ T,
    fun T i hi hi' => innerFractionSymmEquiv_innerFractionGen φ T i hi hi',
    fun x T => symmAction_apply_smul φ x T⟩, ?_⟩
  rintro Ψ ⟨A, hA, hΨ⟩
  refine eq_symmAction φ fun x T => ?_
  exact (hΨ x T).trans (DFunLike.congr_fun (eq_innerFractionSymmEquiv φ T (hA T)) _)

end FareySet

namespace QuantumTeichmuller

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
  [IsManifold 𝓘(ℝ, ℂ) ∞ S] {G C E : Type} [Group G] [CircularOrder C] [MulAction G C]
  [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E] {π : E → S} {cusp : C → Filter E}

/-- **The lifts of diffeomorphisms and their actions.** -/
theorem punctured_mappingClassAction {n : ℕ} (o : Manifold.Orientation 𝓘(ℝ, ℂ) S)
    (T₀ : FareySet.IdealTriangulation G π cusp (Fin n)) (ho : InducesOrientation o π cusp)
    (q : ℂˣ) (ψ : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S) (hψ : o.Preserves o ψ) :
    (∃ Φ : orderNormalizer G C, IsSymmetryOver π cusp ψ.toHomeomorph Φ) ∧
      ∀ Φ : orderNormalizer G C, IsSymmetryOver π cusp ψ.toHomeomorph Φ →
        ∃! Ψ : quantumTeichmullerSpace G π cusp (Fin n) q ≃ₐ[ℂ]
          quantumTeichmullerSpace G π cusp (Fin n) q, IsMappingClassAction q Φ Ψ :=
  ⟨T₀.exists_isSymmetryOver ho hψ, fun Φ _ => existsUnique_isMappingClassAction q Φ⟩

end QuantumTeichmuller
