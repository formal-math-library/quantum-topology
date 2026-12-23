import Canon.Other.Proofs.Lemmas.Manifold.InvarianceOfDomain
import Canon.Other.Proofs.Lemmas.Manifold.Recharting
import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Embedded discs in marked surfaces

The open part of an embedded closed disc in a marked surface is open and consists of interior
points, and the edge consists of limit points of it at which the closed disc is no neighbourhood.
-/

noncomputable section

open Set Metric Filter Function Topology
open scoped Manifold ContDiff ComplexConjugate

namespace Canon.MarkedSurface

variable {S : MarkedSurface}

/-- A marked surface is a topological manifold with boundary. -/
lemma isTopologicalManifold : IsTopologicalManifoldWithBoundary 2 S.carrier :=
  have : SecondCountableTopology (EuclideanHalfSpace 2) :=
    inferInstanceAs (SecondCountableTopology {x : EuclideanSpace ℝ (Fin 2) // 0 ≤ x 0})
  have : SecondCountableTopology S.carrier :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 2) S.carrier
  isTopologicalManifoldWithBoundary_of_chartedSpace

/-- An injective continuous image of an open set of the plane is open and consists of interior
points. -/
lemma isOpen_image_of_injOn {k : ℂ → S.carrier} {W : Set ℂ} (hW : IsOpen W)
    (hk : ContinuousOn k W) (hinj : InjOn k W) :
    IsOpen (k '' W) ∧ k '' W ⊆ {x | (𝓡∂ 2).IsInteriorPoint x} := by
  set e := Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv.toHomeomorph
  obtain ⟨h₁, h₂⟩ := isOpen_image_and_subset_manifoldInterior (isTopologicalManifold (S := S))
    (hW.preimage e.symm.continuous) (hk.comp e.symm.continuous.continuousOn fun _ => id)
    (hinj.comp e.symm.injective.injOn fun _ => id)
  rw [Set.image_comp, image_preimage_eq _ e.symm.surjective] at h₁ h₂
  exact ⟨h₁, fun x hx => isInteriorPoint_of_mem_manifoldInterior (h₂ hx)⟩

variable {f : closedBall (0 : ℂ) 1 → S.carrier}

/-- The image of an open subset of the open disc under an embedded disc. -/
lemma isOpen_image_disc (hf : IsEmbedding f) {W : Set ℂ} (hW : IsOpen W) (hW₁ : W ⊆ ball 0 1) :
    IsOpen (f '' (Subtype.val ⁻¹' W)) ∧
      f '' (Subtype.val ⁻¹' W) ⊆ {x | (𝓡∂ 2).IsInteriorPoint x} := by
  classical
  let k : ℂ → S.carrier := fun z =>
    if h : z ∈ closedBall (0 : ℂ) 1 then f ⟨z, h⟩ else f ⟨0, mem_closedBall_self zero_le_one⟩
  have hWc : W ⊆ closedBall 0 1 := hW₁.trans ball_subset_closedBall
  have hk : ContinuousOn k W := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (hf.continuous.comp (continuous_inclusion hWc)).congr fun z =>
      (dif_pos (c := (z : ℂ) ∈ closedBall (0 : ℂ) 1) (t := fun h => f ⟨z, h⟩)
        (e := fun _ => f ⟨0, mem_closedBall_self zero_le_one⟩) (hWc z.2)).symm
  have hinj : InjOn k W := fun a ha b hb h => by
    simp only [k, dif_pos (hWc ha), dif_pos (hWc hb)] at h
    exact congrArg Subtype.val (hf.injective h)
  have he : k '' W = f '' (Subtype.val ⁻¹' W) := by
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨⟨z, hWc hz⟩, hz, (dif_pos (hWc hz) : k z = _).symm⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨z, hz, dif_pos z.2⟩
  exact he ▸ isOpen_image_of_injOn hW hk hinj

lemma setOf_norm_lt_eq : {z : closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ < 1} =
    Subtype.val ⁻¹' ball (0 : ℂ) 1 := by
  ext z; simp

/-- The open disc of an embedded closed disc is open. -/
lemma isOpen_openDisc (hf : IsEmbedding f) :
    IsOpen (f '' {z | ‖(z : ℂ)‖ < 1}) :=
  setOf_norm_lt_eq ▸ (isOpen_image_disc hf isOpen_ball subset_rfl).1

/-- The open disc of an embedded closed disc consists of interior points. -/
lemma openDisc_subset_interior (hf : IsEmbedding f) :
    f '' {z | ‖(z : ℂ)‖ < 1} ⊆ {x | (𝓡∂ 2).IsInteriorPoint x} :=
  setOf_norm_lt_eq ▸ (isOpen_image_disc hf isOpen_ball subset_rfl).2

/-- The closed disc is its open part and its edge. -/
lemma range_disc_eq : range f = f '' {z | ‖(z : ℂ)‖ < 1} ∪ f '' {z | ‖(z : ℂ)‖ = 1} := by
  rw [← image_union, ← image_univ]
  congr 1
  refine (eq_univ_of_forall fun z => ?_).symm
  exact (mem_closedBall_zero_iff.1 z.2).lt_or_eq

lemma disjoint_openDisc_edge (hf : IsEmbedding f) :
    Disjoint (f '' {z | ‖(z : ℂ)‖ < 1}) (f '' {z | ‖(z : ℂ)‖ = 1}) :=
  disjoint_image_of_injective hf.injective
    (Set.disjoint_left.2 fun _ h h' => (ne_of_lt h) h')

/-- The edge lies in the closure of the open disc. -/
lemma edge_subset_closure (hf : IsEmbedding f) :
    f '' {z | ‖(z : ℂ)‖ = 1} ⊆ closure (f '' {z | ‖(z : ℂ)‖ < 1}) := by
  rintro _ ⟨z, -, rfl⟩
  refine image_closure_subset_closure_image hf.continuous ⟨z, ?_, rfl⟩
  rw [setOf_norm_lt_eq, closure_subtype, Subtype.image_preimage_coe,
    inter_eq_right.2 ball_subset_closedBall, closure_ball _ one_ne_zero]
  exact z.2

/-- An interior point of the surface on the edge of an embedded disc is no interior point of the
closed disc. -/
lemma range_notMem_nhds (hf : IsEmbedding f) {z : closedBall (0 : ℂ) 1} (hz : ‖(z : ℂ)‖ = 1)
    (hx : (𝓡∂ 2).IsInteriorPoint (f z)) : range f ∉ 𝓝 (f z) := by
  intro hn
  set g := extChartAt (𝓡∂ 2) (f z)
  set L := Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv.symm
  let inv : S.carrier → closedBall (0 : ℂ) 1 := fun x =>
    haveI := Classical.propDecidable (x ∈ range f)
    if h : x ∈ range f then h.choose else z
  have hinv : ∀ x ∈ range f, f (inv x) = x := fun x h => by
    simp only [inv, dif_pos h]; exact h.choose_spec
  have hcont : ContinuousOn inv (range f) := by
    rw [hf.isInducing.continuousOn_iff]
    exact continuousOn_id.congr hinv
  have ht : g.target ∩ g.symm ⁻¹' range f ∈ 𝓝 (g (f z)) := by
    refine inter_mem (mem_interior_iff_mem_nhds.1
      ((𝓡∂ 2).isInteriorPoint_iff.1 hx)) ?_
    refine (continuousAt_extChartAt_symm (f z)).preimage_mem_nhds ?_
    rwa [extChartAt_to_inv]
  obtain ⟨O, hOsub, hO, hzO⟩ := _root_.mem_nhds_iff.1 ht
  let k : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun v =>
    L.symm (inv (g.symm v) : ℂ)
  have hk : ContinuousOn k O := L.symm.continuous.comp_continuousOn
    (continuous_subtype_val.comp_continuousOn (hcont.comp
      ((continuousOn_extChartAt_symm (f z)).mono fun v hv => (hOsub hv).1)
      fun v hv => (hOsub hv).2))
  have hki : InjOn k O := fun a ha b hb h => by
    have h' := congrArg f (Subtype.ext (L.symm.injective h))
    rw [hinv _ (hOsub ha).2, hinv _ (hOsub hb).2] at h'
    exact g.symm.injOn (hOsub ha).1 (hOsub hb).1 h'
  have hopen := isOpen_image_of_continuousOn_injOn hO hk hki
  have hsub : L '' (k '' O) ⊆ closedBall (0 : ℂ) 1 := by
    rintro _ ⟨_, ⟨v, -, rfl⟩, rfl⟩
    simp only [k, L.apply_symm_apply]
    exact (inv (g.symm v)).2
  have hmem : (z : ℂ) ∈ L '' (k '' O) := by
    refine ⟨_, ⟨_, hzO, rfl⟩, ?_⟩
    simp only [k, L.apply_symm_apply]
    rw [hf.injective ((hinv _ (hOsub hzO).2).trans (extChartAt_to_inv (f z)))]
  have := interior_maximal hsub (L.toHomeomorph.isOpenMap _ hopen) hmem
  rw [interior_closedBall _ one_ne_zero, mem_ball_zero_iff, hz] at this
  exact lt_irrefl _ this

end Canon.MarkedSurface

end
