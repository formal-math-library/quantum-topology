/-
The pieces of a diagram of a manifold form a trisection.
-/
import Canon.Lemmas.HandleCalculus.Trisection.OfDiagram
import Canon.Trisection.Proofs.Move.RayFace

/-!
# The trisection of a diagram

The faces of a manifold of a diagram are smoothly embedded handlebodies and the pieces are a
trisection.

## Main results

* `HandleCalculus.IsDiagramTube.exists_smooth_face`: the faces are smooth handlebodies.
* `HandleCalculus.IsDiagramTube.isTrisection`: the pieces form a trisection.
-/

open Set Filter Metric Topology Function
open scoped Manifold ContDiff Real

noncomputable section

namespace HandleCalculus

variable {T : Trisection.Diagram} {X : Manifold.OrientedManifold.{0} (𝓡 4)}
  {Φ : T.surface.carrier × EuclideanSpace ℝ (Fin 2) → X.carrier} {piece : Fin 3 → Set X.carrier}

private theorem fin_three_cases (c d : Fin 3) : d = c ∨ d = c + 1 ∨ d = c + 2 := by
  revert c d
  decide

/-- **A face of a diagram is a smoothly embedded handlebody bounded by the surface.** -/
theorem IsDiagramTube.exists_smooth_face (h : IsDiagramTube T X Φ piece) (c : Fin 3) :
    ∃ (g : EuclideanSpace ℝ (Fin 3) → X.carrier) (U : Set (EuclideanSpace ℝ (Fin 3))),
      IsOpen U ∧ Manifold3.smoothHandlebody T.genus ⊆ U ∧ ContMDiffOn (𝓡 3) (𝓡 4) ∞ g U ∧
      (∀ x ∈ Manifold3.smoothHandlebody T.genus, Injective (mfderiv (𝓡 3) (𝓡 4) g x)) ∧
      InjOn g (Manifold3.smoothHandlebody T.genus) ∧
      g '' Manifold3.smoothHandlebody T.genus = piece (c + 2) ∩ piece c ∧
      g '' frontier (Manifold3.smoothHandlebody T.genus) = ⋂ c', piece c' := by
  obtain ⟨χ, A, J, θ, hJ⟩ := h.exists_rayFace c
  obtain ⟨f₀, hf₀, hf₀i, hf₀A⟩ := hJ.isSmoothHandlebody
  have hAU : A ⊆ interior A ∪ range χ := fun y hy => by
    by_cases hi : y ∈ interior A
    · exact Or.inl hi
    · obtain ⟨x, hx⟩ := hJ.frontier_eq.subset ⟨subset_closure hy, hi⟩
      exact Or.inr ⟨_, hx⟩
  have hcenter : ∀ x, J (χ (x, 0)) = Φ (x, 0) := fun x => by
    rw [hJ.apply_surface]
    simp [shrink]
  -- transport to the model handlebody
  set S := Manifold3.smoothHandlebody T.genus
  set R : Set (EuclideanSpace ℝ (Fin 3)) := {v | IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ f₀ v}
  have hR : IsOpen R := isOpen_iff_mem_nhds.2 fun v ⟨Ψ, hΨ, he⟩ =>
    Filter.mem_of_superset (Ψ.open_source.mem_nhds hΨ) fun a ha => ⟨Ψ, ha, he⟩
  have hR' : ∀ v ∈ R, ContMDiffAt (𝓡 3) (𝓡 3) ∞ f₀ v := fun v hv => hv.contMDiffAt
  have hmemA : ∀ v ∈ S, f₀ v ∈ A := fun v hv => hf₀A ▸ mem_image_of_mem f₀ hv
  refine ⟨J ∘ f₀, R ∩ f₀ ⁻¹' (interior A ∪ range χ),
    (ContinuousOn.isOpen_inter_preimage (fun v hv => (hR' v hv).continuousAt.continuousWithinAt)
      hR (isOpen_interior.union hJ.isOpenEmbedding.isOpen_range)),
    fun v hv => ⟨hf₀ ⟨v, hv⟩, hAU (hmemA v hv)⟩,
    fun v hv => ((hJ.contMDiffAt _ hv.2).comp v (hR' v hv.1)).contMDiffWithinAt, fun v hv => ?_,
    fun v hv w hw e' => hf₀i hv hw (hJ.injOn (hmemA v hv) (hmemA w hw) e'), ?_, ?_⟩
  · have hl : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ f₀ v := hf₀ ⟨v, hv⟩
    rw [mfderiv_comp v ((hJ.contMDiffAt _ (hAU (hmemA v hv))).mdifferentiableAt (by simp))
      (hl.mdifferentiableAt (by simp))]
    exact (hJ.injective_mfderiv _ (hAU (hmemA v hv))).comp
      (hl.mfderivToContinuousLinearEquiv (by simp)).injective
  · rw [image_comp, hf₀A, hJ.image_eq]
  · rw [image_comp, Manifold3.frontier_smoothHandlebody,
      ← Manifold3.IsSmoothHandlebody.frontier_eq hf₀ hf₀i, hf₀A, hJ.frontier_eq, ← range_comp]
    ext y
    rw [mem_iInter]
    constructor
    · rintro ⟨x, rfl⟩ d
      rw [comp_apply, hcenter]
      have := (h.inter_cyclic_eq c).ge ⟨(x, 0), ⟨mem_univ _, rfl⟩, rfl⟩
      rcases fin_three_cases c d with rfl | rfl | rfl
      exacts [this.1, this.2.2, this.2.1]
    · intro hy
      obtain ⟨⟨x, w⟩, ⟨-, rfl : w = 0⟩, hx⟩ :=
        (h.inter_cyclic_eq c).subset ⟨hy _, hy _, hy _⟩
      exact ⟨x, by rw [comp_apply, hcenter, hx]⟩

/-- **The pieces of a diagram form a trisection** with its genus and parameters. -/
theorem IsDiagramTube.isTrisection (h : IsDiagramTube T X Φ piece) :
    IsTrisection T.genus T.k piece := by
  have hi : ⋂ c, piece c = Φ '' (univ ×ˢ {0}) := by
    rw [← h.inter_eq]
    ext x
    simp [Fin.forall_fin_succ, and_assoc]
  have htube : IsSectorTube piece Φ :=
    ⟨h.isOpenEmbedding, h.isLocalDiffeomorph, h.preimage_eq, hi⟩
  refine ⟨h.iUnion_eq, fun c => ?_, h.exists_smooth_face⟩
  obtain ⟨f, e, hd⟩ := h.exists_pieceData c
  refine ⟨f, hd.continuousOn, hd.injOn, hd.image_eq,
    fun ⟨q, hq, hqS⟩ => hd.isLocalDiffeomorphOn ⟨q, hq, fun ⟨⟨x, w⟩, ⟨_, hw⟩, hxe⟩ => hqS ?_⟩,
    fun q hq hqS => ?_⟩
  · rw [mem_singleton_iff] at hw
    subst hw
    rw [mem_preimage, ← hxe, hd.apply_axis, hi]
    exact ⟨(x, 0), ⟨mem_univ _, rfl⟩, rfl⟩
  · rw [hi] at hqS
    obtain ⟨⟨x, w⟩, ⟨-, hw⟩, hxq⟩ := hqS
    rw [mem_singleton_iff] at hw
    subst hw
    have : q = e (x, 0) := hd.injOn hq (hd.mem_iff x 0 (by simp [Trisection.halfDisc])).1
      (hxq.symm.trans (hd.apply_axis x).symm)
    subst this
    exact htube.exists_corner_chart hd.isLocalDiffeomorphOn_chart hd.mem_iff hd.apply_polar x

end HandleCalculus

end
