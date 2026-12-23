/-
Tests for the action of the first cohomology group on spin structures.
-/
import Canon.Lemmas.Links2.SpinStructure.PuncturedPlane
import Canon.Manifold.SpinStructure.Sanity
import Canon.Published2.SpinStructure.CohomologyAction

/-!
# Tests for the action of the first cohomology group on spin structures

* the value of the changed spin structure on a loop of frames;
* the action is free and transitive, and changing twice by one class gives the spin structure back;
* it is `Manifold.SpinStructureB.twist`;
* a vector space has one spin structure, which no class changes; the two spin structures of the
  circle are exchanged by the class that is not trivial; a class of the punctured plane changes
  every spin structure.
-/

namespace Published2.SpinStructure.CohomologyActionSanity

open scoped Manifold
open Manifold Module Published2.OrientedFrames

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] [ConnectedSpace M]
  {o : Manifold.Orientation I M} {p₀ : OrientedFrameBundle o}

/-- Value. A class `α` changes the value of a spin structure on a closed curve `γ` of frames by the
value of `α` on the closed curve of the base points. -/
theorem smul_apply_loop (α : FundamentalGroup M (projection o p₀) →* ℤˣ) (σ : SpinStructureB o p₀)
    {γ : C(Circle, OrientedFrameBundle o)} {g : FundamentalGroup (OrientedFrameBundle o) p₀}
    {k : FundamentalGroup M (projection o p₀)} (hg : FundamentalGroup.RepresentsLoop g γ)
    (hk : FundamentalGroup.RepresentsLoop k ((projection o).comp γ)) :
    letI := cohomologyAction o p₀
    (α • σ).1 g = σ.1 g * α k :=
  congrArg (σ.1 g * ·) (FundamentalGroup.RepresentsLoop.map_eq α (hg.map (projection o)) hk)

/-- Property. The action is free and transitive: exactly one class carries a given spin structure to
another one. -/
theorem existsUnique_smul_eq (σ τ : SpinStructureB o p₀) :
    letI := cohomologyAction o p₀
    ∃! α : FundamentalGroup M (projection o p₀) →* ℤˣ, α • σ = τ :=
  SpinStructureB.existsUnique_twist σ τ

/-- Property. Changing a spin structure twice by the same class gives it back. -/
theorem smul_smul_self (α : FundamentalGroup M (projection o p₀) →* ℤˣ) (σ : SpinStructureB o p₀) :
    letI := cohomologyAction o p₀
    α • α • σ = σ :=
  SpinStructureB.twist_twist α σ

/-- Link. The action is the one of `Manifold.SpinStructureB.twist`. -/
theorem smul_eq_twist (α : FundamentalGroup M (projection o p₀) →* ℤˣ) (σ : SpinStructureB o p₀) :
    letI := cohomologyAction o p₀
    α • σ = σ.twist α :=
  rfl

end General

/-- Example. No class changes the spin structure of a vector space. -/
theorem smul_vectorSpace {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {w : _root_.Orientation ℝ V (Fin (finrank ℝ V))}
    {q : OrientedFrameBundle (Manifold.Orientation.ofModel 𝓘(ℝ, V) w)}
    (α : FundamentalGroup V (projection _ q) →* ℤˣ)
    (σ : SpinStructureB (Manifold.Orientation.ofModel 𝓘(ℝ, V) w) q) :
    letI := cohomologyAction (Manifold.Orientation.ofModel 𝓘(ℝ, V) w) q
    α • σ = σ :=
  (existsUnique_vectorSpace q).unique trivial trivial

section Circle

attribute [local instance] connectedSpace_sphere

/-- Example. On the circle a class that is not trivial exchanges the two spin structures. -/
theorem smul_circle {p₀ : OrientedFrameBundle (sphereOrientation 1)}
    {α : FundamentalGroup (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
      (projection (sphereOrientation 1) p₀) →* ℤˣ} (hα : α ≠ 1)
    {σ τ : SpinStructureB (sphereOrientation 1) p₀} (h : σ ≠ τ) :
    letI := cohomologyAction (sphereOrientation 1) p₀
    α • σ = τ := by
  let := cohomologyAction (sphereOrientation 1) p₀
  have h1 : α • σ ≠ σ := fun h1 =>
    hα ((existsUnique_smul_eq σ σ).unique h1 (one_smul _ σ))
  exact ((Nat.card_eq_two_iff' σ).1 (SpinStructureB.natCard_circle p₀)).unique h1 h.symm

end Circle

/-- Non-example. On the punctured plane the action is not trivial. -/
theorem exists_smul_ne {w : _root_.Orientation ℝ ℂ (Fin (finrank ℝ ℂ))}
    {p₀ : OrientedFrameBundle (ManifoldOrientation.restrict
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ) w) puncturedPlane)} (σ : SpinStructureB _ p₀) :
    letI := cohomologyAction _ p₀
    ∃ α : FundamentalGroup puncturedPlane (projection _ p₀) →* ℤˣ, α • σ ≠ σ := by
  obtain ⟨τ, hτ⟩ := exists_ne_puncturedPlane σ
  obtain ⟨α, rfl⟩ := SpinStructureB.exists_twist_eq σ τ
  exact ⟨α, hτ⟩

end Published2.SpinStructure.CohomologyActionSanity
