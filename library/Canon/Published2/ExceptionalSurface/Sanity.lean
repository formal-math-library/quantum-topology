import Canon.Published2.ExceptionalSurface
import Canon.Lemmas.Surface.Marked.Annulus
import Canon.Lemmas.Surface.Marked.Closed
import Canon.Lemmas.Surface.Marked.Square
import Canon.Topology.Surface.MarkedSurface.Bordered

/-!
# Tests for surfaces without an ideal triangulation

A sphere is exceptional exactly when at most two points are marked, and a disc (a square here)
exactly when at most two points are marked and all lie on the boundary. So the digon is exceptional,
but not the triangle or the monogon with a puncture. An annulus never is. A disjoint union has an
exceptional component exactly when one of the two surfaces has one. The bordered surfaces of Fomin,
Shapiro and Thurston are not exceptional.
-/

namespace Published2.ExceptionalSurfaceTests

open ExceptionalSurface MarkedModel Set Metric
open scoped Manifold

noncomputable section

section General

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {𝓜 : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]

/-- On a connected surface there is only one component to look at. -/
theorem hasExceptionalComponent_iff [ConnectedSpace S] (M : Finset S) :
    HasExceptionalComponent 𝓜 M ↔ M.card ≤ 2 ∧
      (Nonempty (S ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∨
        Nonempty (S ≃ₜ closedBall (0 : ℂ) 1) ∧ (M : Set S) ⊆ 𝓜.boundary S) := by
  have h (x : S) : connectedComponent x = univ := PreconnectedSpace.connectedComponent_eq_univ x
  have e : (univ : Set S) ≃ₜ S := Homeomorph.Set.univ S
  have he (Y : Type) [TopologicalSpace Y] (x : S) :
      Nonempty (connectedComponent x ≃ₜ Y) ↔ Nonempty (S ≃ₜ Y) := by
    rw [h]
    exact ⟨fun ⟨f⟩ => ⟨e.symm.trans f⟩, fun ⟨f⟩ => ⟨e.trans f⟩⟩
  simp only [HasExceptionalComponent, he]
  simp only [h, inter_univ, ncard_coe_finset, exists_const]

/-- A bordered surface with marked points, in the sense of Fomin, Shapiro and Thurston, is not
exceptional. -/
theorem not_hasExceptionalComponent_of_isBordered [Fact (Module.finrank ℝ E = 2)]
    [IsManifold 𝓜 1 S] [T2Space S] [CompactSpace S] [ConnectedSpace S]
    {o : Manifold.Orientation 𝓜 S} {M : Finset S} (h : MarkedSurface.IsBordered o M) :
    ¬ HasExceptionalComponent 𝓜 M := by
  rw [hasExceptionalComponent_iff]
  have h0 := h.nonempty.card_pos
  rintro ⟨hM, hs | ⟨hd, hb⟩⟩
  · have := h.card_notMem_of_sphere hs
    simp only [mem_insert_iff, mem_singleton_iff, not_or] at this
    omega
  · have h1 := h.one_lt_ncard_of_monogon hd
    have h2 := h.ncard_ne_zero_of_digon hd
    rw [ncard_inter_boundary_of_subset_boundary 𝓜 hb,
      ncard_inter_interior_of_subset_boundary 𝓜 hb] at h1 h2
    omega

end General

/-! ### Spheres, discs and annuli -/

/-- A sphere with marked points is exceptional exactly when there are at most two. -/
theorem hasExceptionalComponent_sphere_iff
    (M : Finset (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) :
    HasExceptionalComponent (𝓡 2) M ↔ M.card ≤ 2 := by
  have : ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    Subtype.connectedSpace (isConnected_sphere (by rw [← Module.finrank_eq_rank]; simp) 0 zero_le_one)
  rw [hasExceptionalComponent_iff]
  exact and_iff_left (Or.inl ⟨Homeomorph.refl _⟩)

/-- A disc with marked points is exceptional exactly when there are at most two, all on the
boundary. -/
theorem hasExceptionalComponent_square_iff (M : Finset (Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1)) :
    HasExceptionalComponent ((𝓡∂ 1).prod (𝓡∂ 1)) M ↔ M.card ≤ 2 ∧
      ∀ p ∈ M, ((p.1 : ℝ) = 0 ∨ (p.1 : ℝ) = 1) ∨ ((p.2 : ℝ) = 0 ∨ (p.2 : ℝ) = 1) := by
  rw [hasExceptionalComponent_iff, or_iff_right not_nonempty_sq_homeomorph_sphere,
    and_iff_right nonempty_sq_homeomorph_closedBall]
  exact and_congr_right fun _ => forall₂_congr fun p _ => mem_boundary_sq

/-- The digon is exceptional. -/
theorem hasExceptionalComponent_digon :
    HasExceptionalComponent ((𝓡∂ 1).prod (𝓡∂ 1))
      ({(0, 0), (1, 1)} : Finset (Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1)) :=
  (hasExceptionalComponent_square_iff _).2 ⟨Finset.card_le_two, by simp⟩

/-- The triangle is not exceptional. -/
theorem not_hasExceptionalComponent_triangle :
    ¬ HasExceptionalComponent ((𝓡∂ 1).prod (𝓡∂ 1))
      ({(0, 0), (1, 0), (1, 1)} : Finset (Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1)) := by
  rw [hasExceptionalComponent_square_iff, card_three_corners]
  omega

/-- A monogon with a puncture is not exceptional: it is a triangle folded onto itself. -/
theorem not_hasExceptionalComponent_puncturedMonogon :
    ¬ HasExceptionalComponent ((𝓡∂ 1).prod (𝓡∂ 1))
      ({(0, 0), (⟨1 / 2, by norm_num⟩, ⟨1 / 2, by norm_num⟩)} :
        Finset (Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1)) := by
  rw [hasExceptionalComponent_square_iff]
  rintro ⟨-, h⟩
  have := h (⟨1 / 2, by norm_num⟩, ⟨1 / 2, by norm_num⟩) (by simp)
  norm_num at this

/-- An annulus is not exceptional. -/
theorem not_hasExceptionalComponent_annulus (M : Finset (Circle × Icc (0 : ℝ) 1)) :
    ¬ HasExceptionalComponent ((𝓡 1).prod (𝓡∂ 1)) M := by
  rw [hasExceptionalComponent_iff]
  rintro ⟨-, h | h⟩
  exacts [not_nonempty_ann_homeomorph_sphere h, not_nonempty_ann_homeomorph_closedBall h.1]

/-! ### Disjoint unions -/

section Sum

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {𝓜 : ModelWithCorners ℝ E H} {S S' : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [TopologicalSpace S'] [ChartedSpace H S']

/-- The component of a point in the first part of a disjoint union. -/
theorem connectedComponent_inl (x : S) :
    connectedComponent (Sum.inl x : S ⊕ S') = Sum.inl '' connectedComponent x := by
  refine Subset.antisymm ?_
    ((isPreconnected_connectedComponent.image _ continuous_inl.continuousOn).subset_connectedComponent
      ⟨x, mem_connectedComponent, rfl⟩)
  have h : connectedComponent (Sum.inl x : S ⊕ S') ⊆ range Sum.inl :=
    isPreconnected_connectedComponent.subset_isClopen isClopen_range_inl
      ⟨_, mem_connectedComponent, x, rfl⟩
  rw [← image_preimage_eq_of_subset h]
  exact image_mono ((isPreconnected_connectedComponent.preimage_of_isOpenMap Sum.inl_injective
    isOpenMap_inl h).subset_connectedComponent mem_connectedComponent)

/-- The component of a point in the second part of a disjoint union. -/
theorem connectedComponent_inr (x : S') :
    connectedComponent (Sum.inr x : S ⊕ S') = Sum.inr '' connectedComponent x := by
  refine Subset.antisymm ?_
    ((isPreconnected_connectedComponent.image _ continuous_inr.continuousOn).subset_connectedComponent
      ⟨x, mem_connectedComponent, rfl⟩)
  have h : connectedComponent (Sum.inr x : S ⊕ S') ⊆ range Sum.inr :=
    isPreconnected_connectedComponent.subset_isClopen isClopen_range_inr
      ⟨_, mem_connectedComponent, x, rfl⟩
  rw [← image_preimage_eq_of_subset h]
  exact image_mono ((isPreconnected_connectedComponent.preimage_of_isOpenMap Sum.inr_injective
    isOpenMap_inr h).subset_connectedComponent mem_connectedComponent)

/-- A disjoint union has an exceptional component exactly when one of its parts has one. -/
theorem hasExceptionalComponent_disjSum (M : Finset S) (N : Finset S') :
    HasExceptionalComponent 𝓜 (M.disjSum N) ↔
      HasExceptionalComponent 𝓜 M ∨ HasExceptionalComponent 𝓜 N := by
  have hl (x : S) : (M.disjSum N : Set (S ⊕ S')) ∩ connectedComponent (Sum.inl x) =
      Sum.inl '' ((M : Set S) ∩ connectedComponent x) := by
    rw [connectedComponent_inl, image_inter Sum.inl_injective]
    ext y
    constructor
    · rintro ⟨hy, z, hz, rfl⟩
      exact ⟨⟨z, by simpa using hy, rfl⟩, z, hz, rfl⟩
    · rintro ⟨⟨z, hz, rfl⟩, hy⟩
      exact ⟨by simpa using hz, hy⟩
  have hr (x : S') : (M.disjSum N : Set (S ⊕ S')) ∩ connectedComponent (Sum.inr x) =
      Sum.inr '' ((N : Set S') ∩ connectedComponent x) := by
    rw [connectedComponent_inr, image_inter Sum.inr_injective]
    ext y
    constructor
    · rintro ⟨hy, z, hz, rfl⟩
      exact ⟨⟨z, by simpa using hy, rfl⟩, z, hz, rfl⟩
    · rintro ⟨⟨z, hz, rfl⟩, hy⟩
      exact ⟨by simpa using hz, hy⟩
  have hel (Y : Type) [TopologicalSpace Y] (x : S) :
      Nonempty (connectedComponent (Sum.inl x : S ⊕ S') ≃ₜ Y) ↔
        Nonempty (connectedComponent x ≃ₜ Y) := by
    rw [connectedComponent_inl]
    have e := Topology.IsEmbedding.inl (X := S) (Y := S').homeomorphImage (connectedComponent x)
    exact ⟨fun ⟨f⟩ => ⟨e.trans f⟩, fun ⟨f⟩ => ⟨e.symm.trans f⟩⟩
  have her (Y : Type) [TopologicalSpace Y] (x : S') :
      Nonempty (connectedComponent (Sum.inr x : S ⊕ S') ≃ₜ Y) ↔
        Nonempty (connectedComponent x ≃ₜ Y) := by
    rw [connectedComponent_inr]
    have e := Topology.IsEmbedding.inr (X := S) (Y := S').homeomorphImage (connectedComponent x)
    exact ⟨fun ⟨f⟩ => ⟨e.trans f⟩, fun ⟨f⟩ => ⟨e.symm.trans f⟩⟩
  have hbl (A : Set S) : Sum.inl '' A ⊆ 𝓜.boundary (S ⊕ S') ↔ A ⊆ 𝓜.boundary S := by
    rw [ModelWithCorners.boundary_disjointUnion]
    simp [subset_def]
  have hbr (A : Set S') : Sum.inr '' A ⊆ 𝓜.boundary (S ⊕ S') ↔ A ⊆ 𝓜.boundary S' := by
    rw [ModelWithCorners.boundary_disjointUnion]
    simp [subset_def]
  simp only [HasExceptionalComponent, Sum.exists, hl, hr, hel, her, hbl, hbr,
    ncard_image_of_injective _ Sum.inl_injective, ncard_image_of_injective _ Sum.inr_injective]

end Sum

end

end Published2.ExceptionalSurfaceTests
