/-
Tests for the linear map which gives every basic diagram its blackboard framing.
-/
import Canon.Manifold.IBundle.Sanity
import Canon.Manifold.Orientation.Interval
import Canon.Manifold.Orientation.Prod
import Canon.Manifold.Orientation.Sanity
import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.Skein.Diagram.RealizationMap
import Canon.Skein.Diagram.SkeinSpace.Sanity
import Canon.Skein.DiagramSkein.Witnesses.PuncturedPlane
import Canon.Skein.DiagramSkeinSpace.Sanity
import Canon.Skein.HalfFramed.Sanity

/-!
# Tests for the blackboard-framing realization

* Every basic diagram goes to its blackboard-framed links, and no other linear map does this.
* The empty diagram goes to the empty link, and a trivial loop to `-(A² + A⁻²)` times it.
* When `Ā⁸ = -1`, the empty link and a non-empty link have different classes, so a non-empty
  basic diagram does not go to the empty link.
* The punctured half-plane times the interval is an example with a non-empty basic diagram, the
  circle about the puncture.
-/

namespace Kauffman.RealizationMapSanity

open scoped Manifold ContDiff Topology

open Skein Skein.HalfSkeinModule

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {F : Type*} [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F]
  {p : M → F} {s : F → M}
  (hE : Module.finrank ℝ E = 3) (hps : Manifold.IsIBundleWithZeroSection I (𝓡∂ 2) p s)
  (o : Manifold.Orientation I M) {R : Type*} [CommRing R] (Ab : Rˣ)

/-- Every basic diagram goes to each of its blackboard-framed links. -/
theorem diagramRealization_mk {γ : SurfaceDiagram (∅ : Set F)} (hγ : γ ∈ basicDiagrams F)
    {L : HalfSkeinModule.Link I M} (hL : IsBlackboardLink o p γ L) :
    diagramRealization hE hps o R Ab (diagramSkeinSpace.mk R (crossingUnit Ab) γ) =
      HalfSkeinModule.mk o R Ab L :=
  (existsUnique_isDiagramRealization hE hps o R Ab).choose_spec.1 γ hγ L hL

/-- A linear map with this property on the basic diagrams is the realization. -/
theorem eq_diagramRealization
    {g : diagramSkeinSpace R (crossingUnit Ab) F →ₗ[R] HalfSkeinModule o R Ab}
    (hg : IsDiagramRealization o p R Ab g) :
    g = diagramRealization hE hps o R Ab :=
  (existsUnique_isDiagramRealization hE hps o R Ab).unique hg fun _ hγ _ hL =>
    diagramRealization_mk hE hps o Ab hγ hL

/-- The map satisfies the condition `Kauffman.IsDiagramRealization`, which therefore has exactly
one solution for each oriented `I`-bundle. -/
theorem isDiagramRealization_diagramRealization :
    IsDiagramRealization o p R Ab (diagramRealization hE hps o R Ab) := fun _ hγ _ hL =>
  diagramRealization_mk hE hps o Ab hγ hL

/-- The empty diagram goes to the empty link. -/
theorem diagramRealization_empty (D : SurfaceDiagram (∅ : Set F)) (hD : D.carrier = ∅) :
    diagramRealization hE hps o R Ab (diagramSkeinSpace.mk R (crossingUnit Ab) D) =
      HalfSkeinModule.mk o R Ab (∅ : HalfSkeinModule.Link I M) :=
  diagramRealization_mk hE hps o Ab (SurfaceDiagram.isMulticurve_of_carrier_eq_empty hD)
    (SkeinSpaceSanity.isBlackboardLink_empty hps D hD)

/-- A trivial loop goes to `-(A² + A⁻²)` times the empty link, where `A = -Ā²`. -/
theorem diagramRealization_of_isLoopRemoval {D D' : SurfaceDiagram (∅ : Set F)}
    (h : D.IsLoopRemoval D') (hD' : D'.carrier = ∅) :
    diagramRealization hE hps o R Ab (diagramSkeinSpace.mk R (crossingUnit Ab) D) =
      (-((Ab : R) ^ 4 + ((Ab⁻¹ : Rˣ) : R) ^ 4)) •
        HalfSkeinModule.mk o R Ab (∅ : HalfSkeinModule.Link I M) := by
  rw [DiagramSkeinSpaceSanity.mk_eq_of_isLoopRemoval R (crossingUnit Ab) h, map_smul,
    diagramRealization_empty hE hps o Ab D' hD']
  congr 1
  simp only [crossingUnit, inv_neg, mul_inv_rev, Units.val_neg, Units.val_mul]
  ring

/-- When `Ā⁸ = -1`, a non-empty basic diagram does not go to the class of the empty link. -/
theorem diagramRealization_ne_empty [Nontrivial R] (h8 : (Ab : R) ^ 8 = -1)
    {γ : SurfaceDiagram (∅ : Set F)} (hγ : γ ∈ basicDiagrams F) (hne : γ.carrier.Nonempty) :
    diagramRealization hE hps o R Ab (diagramSkeinSpace.mk R (crossingUnit Ab) γ) ≠
      HalfSkeinModule.mk o R Ab (∅ : HalfSkeinModule.Link I M) := by
  obtain ⟨L, hL⟩ := exists_isBlackboardLink (o := o) hE hps (D := γ) hγ.1
  obtain ⟨ε, h1, h0⟩ := Skein.HalfSkeinModule.exists_linearMap_empty o R Ab h8
  intro h
  have hLne : (L : Set M).Nonempty :=
    Set.Nonempty.of_image (hne.mono (SkeinSpaceSanity.carrier_subset_image hL))
  rw [diagramRealization_mk hE hps o Ab hγ hL] at h
  exact zero_ne_one ((h0 L hLne).symm.trans ((congrArg ε h).trans h1))

end General

section Example

open SurfaceDiagram

/-- **Example.**  The punctured half-plane times the interval is an oriented three-manifold and an
`I`-bundle, and there the realization separates the circle about the puncture from the empty
diagram. -/
theorem exists_nonempty_example :
    ∃ (o : Manifold.Orientation ((𝓡∂ 2).prod (𝓡∂ 1))
        (PuncturedPlane.surface × unitInterval))
      (hE : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) = 3)
      (Ab : (ZMod 17)ˣ), (Ab : ZMod 17) ^ 8 = -1 ∧
      diagramRealization hE
          (Manifold.isIBundleWithZeroSection_prod (𝓡∂ 2) PuncturedPlane.surface)
          o (ZMod 17) Ab (diagramSkeinSpace.mk (ZMod 17) (crossingUnit Ab) PuncturedPlane.core) ≠
        HalfSkeinModule.mk o (ZMod 17) Ab
          (∅ : HalfSkeinModule.Link ((𝓡∂ 2).prod (𝓡∂ 1))
            (PuncturedPlane.surface × unitInterval)) := by
  have : Fact (Nat.Prime 17) := ⟨by norm_num⟩
  obtain ⟨oF⟩ := Manifold.isOrientable_euclideanHalfSpace 2
  refine ⟨(oF.restrictOpens PuncturedPlane.surface).prod (Manifold.Orientation.icc 0 1), by simp,
    ⟨3, 6, rfl, rfl⟩, rfl, ?_⟩
  refine diagramRealization_ne_empty _ _ _ _ rfl
    PuncturedPlane.isMulticurve_core ?_
  rw [PuncturedPlane.core_carrier]
  exact ⟨_, (PuncturedPlane.range_loop ▸ Set.mem_range_self (1 : Circle))⟩

end Example

end Kauffman.RealizationMapSanity
