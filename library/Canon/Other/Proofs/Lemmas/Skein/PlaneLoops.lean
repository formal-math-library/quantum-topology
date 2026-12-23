import Canon.Other.Proofs.Lemmas.Topology.Plane.JordanSchoenflies
import Canon.Other.Proofs.Skein.Stated.Simple
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Loops of diagrams on a surface homeomorphic to the plane

By the Jordan–Schoenflies theorem every loop of a diagram without double points that runs in
an embedded plane is trivial, so a simple diagram on a surface homeomorphic to the plane has no
loops.
-/

noncomputable section

open Set Metric
open scoped Manifold ContDiff

namespace Canon.Skein.Tangle

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F]

/-- A loop without double points that runs in an embedded plane is trivial. -/
lemma isTrivialLoop_of_isEmbedding {f : ℂ → F} (hf : Topology.IsEmbedding f) {T : Tangle F}
    (hT : T.IsEmbeddedDiagram) (i : Fin T.numLoops) (hi : ∀ t, (T.loop i t).proj.1 ∈ range f) :
    T.IsTrivialLoop i := by
  set h := hf.toHomeomorph.symm
  set c : ℝ → ℂ := fun t => h ⟨(T.loop i t).proj.1, hi t⟩ with hc
  have hper : Function.Periodic c 1 := fun t => by
    simp only [hc, T.isTangleBand.loops.periodic i t]
  have hcont : Continuous c := h.continuous.comp (Continuous.subtype_mk (continuous_fst.comp
    ((FiberBundle.continuous_proj (EuclideanSpace ℝ (Fin 2) × ℝ)
      (TangentSpace thickeningModel (M := F × ℝ))).comp
        (T.isTangleBand.loops.smooth i).continuous)) hi)
  set e := (AddCircle.homeomorphCircle one_ne_zero : AddCircle (1 : ℝ) ≃ₜ Circle)
  set γ : Circle → ℂ := fun z => hper.lift (e.symm z) with hγ
  have hγc : Continuous γ :=
    (continuous_coinduced_dom.2 (by exact hcont)).comp e.symm.continuous
  have hlift : Function.Injective hper.lift := fun x y => by
    induction x using QuotientAddGroup.induction_on with
    | H s =>
      induction y using QuotientAddGroup.induction_on with
      | H t =>
        intro hst
        rw [hper.lift_coe, hper.lift_coe] at hst
        obtain ⟨-, k, rfl⟩ := hT.2.2.1 i i s t (congrArg Subtype.val (h.injective hst))
        exact QuotientAddGroup.eq_iff_sub_mem.2 ⟨-k, by simp⟩
  have hγi : Function.Injective γ := hlift.comp e.symm.injective
  have hrange : range γ = range c := by
    refine subset_antisymm ?_ ?_
    · rintro _ ⟨z, rfl⟩
      show hper.lift (e.symm z) ∈ range c
      induction e.symm z using QuotientAddGroup.induction_on with
      | H s => exact ⟨s, (hper.lift_coe s).symm⟩
    · rintro _ ⟨t, rfl⟩
      exact ⟨e t, by simp [hγ]⟩
  obtain ⟨G, hGc, hGi, hGS, -⟩ := exists_jordan_disc hγc hγi
  have : CompactSpace (closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  refine ⟨fun p => f (G p), hf.comp
    (hGc.domRestrict.isClosedEmbedding hGi.injective).isEmbedding, ?_⟩
  have e' : (fun p : closedBall (0 : ℂ) 1 => G p) '' {z | ‖(z : ℂ)‖ = 1} = G '' sphere 0 1 := by
    ext w
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨p, mem_sphere_zero_iff_norm.2 hp, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨⟨z, sphere_subset_closedBall hz⟩, mem_sphere_zero_iff_norm.1 hz, rfl⟩
  rw [show (fun p : closedBall (0 : ℂ) 1 => f (G p)) =
      f ∘ fun p : closedBall (0 : ℂ) 1 => G p from rfl,
    image_comp, e', hGS, hrange, ← range_comp]
  exact congrArg range (funext fun t => congrArg Subtype.val
    (hf.toHomeomorph.apply_symm_apply ⟨_, hi t⟩))

/-- On a surface homeomorphic to the plane every loop without double points is trivial. -/
lemma isTrivialLoop_of_homeomorph (h : F ≃ₜ ℂ) {T : Tangle F} (hT : T.IsEmbeddedDiagram)
    (i : Fin T.numLoops) : T.IsTrivialLoop i :=
  isTrivialLoop_of_isEmbedding h.symm.isEmbedding hT i fun _ => ⟨_, h.symm_apply_apply _⟩

/-- A simple diagram on a surface homeomorphic to the plane has no loops. -/
lemma numLoops_eq_zero_of_homeomorph (h : F ≃ₜ ℂ) {T : Tangle F} (hT : T.IsSimple) :
    T.numLoops = 0 :=
  Nat.eq_zero_of_not_pos fun hl => hT.2.1 ⟨0, hl⟩ (isTrivialLoop_of_homeomorph h hT.1 _)

end Canon.Skein.Tangle

end
