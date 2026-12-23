/-
Markings that fit the orientation, and the mapping classes in them.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Marking.MappingClass
import Canon.QuantumRep.SUn.MappingClassRep

/-!
# Oriented markings of a punctured surface

A closed oriented surface of positive genus has markings of its extended fundamental group that
preserve the orientation, and in each of them every mapping class fixing the puncture induces an
automorphism that fixes the central generator.

## Main results

* `QuantumRep.SUn.exists_markingPreservesOrientation`: oriented markings exist.
* `QuantumRep.SUn.exists_inducesExtensionAut`: in any oriented marking every class acts.
-/

noncomputable section

open FurtherTheory.Faithful FlatConnection Topology Surface.PunctureMarking
open scoped Manifold ContDiff MatrixGroups

namespace QuantumRep.SUn

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] {g : ℕ} (Sg : Surface.ClosedOriented S g)

/-- A closed oriented surface of positive genus has, at every puncture and base point, a marking
that preserves the orientation. -/
theorem exists_markingPreservesOrientation (hg : 0 < g) (p : S) (q : ({p}ᶜ : Set S)) :
    ∃ μ : Surface.PuncturedExtension p q ≃* SurfaceGroupExtension g,
      MarkingPreservesOrientation Sg.orientation μ :=
  Marking.exists_marking_disc Sg hg p q

/-- In a marking that preserves the orientation every mapping class fixing the puncture induces an
automorphism of the extension that fixes the central generator: the orientation-preserving disc
about the puncture pins the central generator down to the one of a marking lying over a marking
of the closed surface, up to a sign that commutes with the automorphisms. -/
theorem exists_inducesExtensionAut (hg : 0 < g) {p : S} {q : ({p}ᶜ : Set S)}
    {μ : Surface.PuncturedExtension p q ≃* SurfaceGroupExtension g}
    (hμ : MarkingPreservesOrientation Sg.orientation μ)
    (φ : Surface.Mod Sg.orientation ({p} : Set S)) :
    ∃ α, Surface.Mod.InducesExtensionAut Sg μ φ α := by
  have : T2Space S := Sg.isOfType.isTopologicalManifold.t2Space
  have : PathConnectedSpace ({p}ᶜ : Set S) :=
    (Sg.isOfType.compl_of_closed (Set.finite_singleton p)).pathConnectedSpace
  obtain ⟨μ₀, m, hl⟩ := exists_liesOver hg Sg.isOfType p q
  obtain ⟨α, hα⟩ := Marking.exists_inducesExtensionAut (Sg := Sg) hl φ
  obtain ⟨D, c, δ, hD, h0, -, hc, e⟩ := hμ
  have hz : loopClass c δ ∈ Surface.punctureKernel p q :=
    punctureKernel_eq_normalClosure hD h0 c hc δ ▸ Subgroup.subset_normalClosure rfl
  obtain ⟨j, hj⟩ : ∃ j : ℤ, SurfaceGroupExtension.centre g ^ j =
      μ₀ (QuotientGroup.mk (loopClass c δ)) := by
    rw [← Subgroup.mem_zpowers_iff, ← Marking.ker_toSurfaceGroup, MonoidHom.mem_ker]
    refine (hl _).trans ?_
    rw [mem_punctureKernel.1 hz]
    exact map_one m
  let τ : MulAut (SurfaceGroupExtension g) := μ₀.symm.trans μ
  have hτ : τ (SurfaceGroupExtension.centre g ^ j) = SurfaceGroupExtension.centre g := by
    rw [hj]
    simpa [τ] using e
  have hfix : (α : MulAut (SurfaceGroupExtension g)) (SurfaceGroupExtension.centre g) =
      SurfaceGroupExtension.centre g := α.2
  have hβ : τ * (α : MulAut (SurfaceGroupExtension g)) * τ⁻¹ ∈
      SurfaceGroupExtension.centreAut g := by
    show τ ((α : MulAut (SurfaceGroupExtension g)) (τ⁻¹ (SurfaceGroupExtension.centre g))) = _
    conv_lhs => rw [← hτ]
    rw [MulAut.inv_apply, MulEquiv.symm_apply_apply, map_zpow, hfix, hτ]
  refine ⟨⟨_, hβ⟩, ?_⟩
  have h := Marking.inducesExtensionAut_trans (Sg := Sg) τ (β := ⟨_, hβ⟩) rfl hα
  rwa [show μ₀.trans τ = μ from MulEquiv.ext fun x => by simp [τ]] at h

end QuantumRep.SUn
