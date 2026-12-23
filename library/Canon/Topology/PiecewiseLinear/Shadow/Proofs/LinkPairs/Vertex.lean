/-
Local pairs at the points of a flat simple polyhedron.
-/
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.LinkPairs.LinkPairs
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.LinkPairs.Extension
import Canon.Topology.PiecewiseLinear.Shadow.Embedding
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Cells.DualCells
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Trees.Models

/-!
# Local pairs of a flat simple polyhedron

At a point of a flat simple polyhedron the pair of links is the boundary of the cube of `ℝ⁴` with a
circle, a suspension of three points or the edges of a tetrahedron in its equator.  So every
bijection of the links in two such polyhedra extends to the links around them, and the link around
has a reflection fixed on the link in the polyhedron.  The complexes may be derived subdivisions,
the links then being the upper links.

## Main results

* `HandleCalculus.exists_linkPair_flat`: the local pairs.
* `HandleCalculus.exists_linkPair_extension`: extensions.
* `HandleCalculus.exists_linkPair_reflection`: the reflection.
* `HandleCalculus.link_derived_singleton`: links in derived subdivisions.
-/

noncomputable section

open Set Filter Topology Geometry Geometry.SimplicialComplex Canon Canon.Ends

namespace HandleCalculus

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [DecidableEq F]

/-- In a derived subdivision the link of a vertex is its upper link. -/
theorem link_derived_singleton {T : SimplicialComplex ℝ E} {c : Finset E → E}
    (hc : IsCentreMap T c) {v : E} (hv : {v} ∈ T.faces) :
    ((derived T c hc).link {v}).faces = (upperLink T c hc {v}).faces := by
  ext x
  refine ⟨fun ⟨hx, hd, hu⟩ ↦ ?_, fun hx ↦ ?_⟩
  · obtain ⟨C, hC, hne, hCx⟩ := mem_derived.1 hu
    refine ⟨hx, fun z hz ↦ ?_⟩
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.1 (hCx.symm ▸ Finset.mem_union_right {v} hz)
    obtain ⟨q, hq, hqv⟩ := Finset.mem_image.1
      (hCx.symm ▸ Finset.mem_union_left x (Finset.mem_singleton_self v))
    obtain rfl : q = {v} := hc.injOn (hC.1 q hq) hv (hqv.trans (hc.apply_singleton hv).symm)
    refine ⟨r, hC.1 r hr, ?_, rfl⟩
    have hne' : ({v} : Finset E) ≠ r := fun h ↦ Finset.disjoint_singleton_left.1 hd
      (by rw [← h, hc.apply_singleton hv] at hz; exact hz)
    rcases hC.2 _ hq r hr with h | h
    · exact h.ssubset_of_ne hne'
    · rcases Finset.subset_singleton_iff.1 h with rfl | rfl
      · exact absurd (hC.1 _ hr) fun h0 ↦ (T.nonempty_of_mem_faces h0).ne_empty rfl
      · exact absurd rfl hne'
  · obtain ⟨C, hC, hne, hall, rfl⟩ := mem_upperLink.1 hx
    refine ⟨hx.1, Finset.disjoint_singleton_left.2 fun h ↦ ?_,
      mem_derived.2 ⟨insert {v} C, ⟨?_, ?_⟩, Finset.insert_nonempty _ _, ?_⟩⟩
    · obtain ⟨r, hr, hre⟩ := Finset.mem_image.1 h
      exact (hall r hr).ne (hc.injOn hv (hC.1 r hr) ((hc.apply_singleton hv).trans hre.symm))
    · simp only [Finset.mem_insert, forall_eq_or_imp]
      exact ⟨hv, hC.1⟩
    · simp only [Finset.mem_insert, forall_eq_or_imp]
      exact ⟨⟨.inl le_rfl, fun r hr ↦ .inl (hall r hr).subset⟩,
        fun r hr ↦ ⟨.inr (hall r hr).subset, hC.2 r hr⟩⟩
    · rw [Finset.image_insert, hc.apply_singleton hv, Finset.insert_eq]

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
  {W X : Set E} {W' X' : Set F} {x : E} {x' : F} {M K : SimplicialComplex ℝ E}
  {M' K' : SimplicialComplex ℝ F}

/-- **Local pairs.**  Near a point of a flat simple polyhedron, in any complex with the space of the
manifold there and any subcomplex with the space of the polyhedron, the pair of links is the
boundary of the cube with one of the three graphs. -/
theorem exists_linkPair_flat (hX : IsFlatSimpleSubpolyhedron X W) (hx : x ∈ X)
    (hK : K.faces.Finite) (hM : M.faces ⊆ K.faces) (hxM : {x} ∈ M.faces)
    (hKW : ∀ᶠ y in 𝓝 x, y ∈ K.space ↔ y ∈ W) (hMX : ∀ᶠ y in 𝓝 x, y ∈ M.space ↔ y ∈ X) :
    ∃ C ∈ closedCones, ∃ q : E → Fin 4 → ℝ,
      IsPiecewiseAffineBijOn q (K.link {x}).space (Metric.sphere 0 1) ∧
        q '' (M.link {x}).space = Shadow.flat C ∩ Metric.sphere 0 1 := by
  have hXW : X ⊆ W := fun y hy ↦ by
    obtain ⟨g, -, -, -, hg0, hgW, -, -⟩ := hX.2 y hy
    exact hg0 ▸ hgW (mem_image_of_mem g (by simp))
  obtain ⟨g, m, hm, hg, hg0, hgW, hgn, hgX⟩ := hX.2 x hx
  have hloc : Shadow.IsLocalModel X W m x := ⟨g, hg, hg0, hgW, hgn, fun p hp ↦ by
    rw [hgX p hp, Shadow.init_eq, and_comm]⟩
  have h0 : (0 : Fin 3 → ℝ) ∈ m := by
    have h := ((hgX 0 (by simp)).1 (hg0.symm ▸ hx)).1
    rwa [show (![(0 : Fin 4 → ℝ) 0, (0 : Fin 4 → ℝ) 1, (0 : Fin 4 → ℝ) 2] : Fin 3 → ℝ) = 0 by
      ext i; fin_cases i <;> rfl] at h
  have hmp : IsCompactPolyhedron m := by
    refine (Shadow.isCompactPolyhedron_models ?_).1
    rcases hm with rfl | rfl | rfl <;> simp [Shadow.shadowModels]
  obtain ⟨C, hC, hmC⟩ : ∃ C ∈ closedCones, Shadow.ModelCone C m := by
    rcases hm with rfl | rfl | rfl
    exacts [⟨_, .inl rfl, Shadow.modelCone_disc⟩, ⟨_, .inr (.inl rfl), Shadow.modelCone_tripleLine⟩,
      ⟨_, .inr (.inr rfl), Shadow.modelCone_vertexCone⟩]
  exact ⟨C, hC, exists_linkPair_model hloc hXW hmC h0 hmp hK hM hxM hKW hMX⟩

/-- **Extension at a point.**  A piecewise-affine bijection of the links of two points in flat
simple polyhedra extends to their links in the manifolds. -/
theorem exists_linkPair_extension (hX : IsFlatSimpleSubpolyhedron X W) (hx : x ∈ X)
    (hX' : IsFlatSimpleSubpolyhedron X' W') (hx' : x' ∈ X')
    (hK : K.faces.Finite) (hM : M.faces ⊆ K.faces) (hxM : {x} ∈ M.faces)
    (hKW : ∀ᶠ y in 𝓝 x, y ∈ K.space ↔ y ∈ W) (hMX : ∀ᶠ y in 𝓝 x, y ∈ M.space ↔ y ∈ X)
    (hK' : K'.faces.Finite) (hM' : M'.faces ⊆ K'.faces) (hxM' : {x'} ∈ M'.faces)
    (hKW' : ∀ᶠ y in 𝓝 x', y ∈ K'.space ↔ y ∈ W') (hMX' : ∀ᶠ y in 𝓝 x', y ∈ M'.space ↔ y ∈ X')
    {φ : E → F} (hφ : IsPiecewiseAffineBijOn φ (M.link {x}).space (M'.link {x'}).space) :
    ∃ Φ : E → F, IsPiecewiseAffineBijOn Φ (K.link {x}).space (K'.link {x'}).space ∧
      EqOn Φ φ (M.link {x}).space := by
  obtain ⟨C, hC, q, hq, hqM⟩ := exists_linkPair_flat hX hx hK hM hxM hKW hMX
  obtain ⟨C', hC', q', hq', hqM'⟩ := exists_linkPair_flat hX' hx' hK' hM' hxM' hKW' hMX'
  obtain ⟨k, hk, hik⟩ := exists_symm_space (finite_link hK {x}) hq
  obtain ⟨k', hk', hik'⟩ := exists_symm_space (finite_link hK' {x'}) hq'
  have hsub : (M.link {x}).space ⊆ (K.link {x}).space :=
    space_mono (faces_link_subset hM {x})
  have hsub' : (M'.link {x'}).space ⊆ (K'.link {x'}).space :=
    space_mono (faces_link_subset hM' {x'})
  have hkM : IsPiecewiseAffineBijOn k (Shadow.flat C ∩ Metric.sphere 0 1) (M.link {x}).space := by
    refine ⟨hk.isPiecewiseAffineOn.mono inter_subset_right, ?_⟩
    rw [← hqM]
    exact ((hq.bijOn.injOn.mono hsub).bijOn_image).symm
      ⟨fun y hy ↦ hik.2 (hqM.subset hy).2, fun y hy ↦ hik.1 (hsub hy)⟩
  have hqM₁ : IsPiecewiseAffineBijOn q' (M'.link {x'}).space
      (Shadow.flat C' ∩ Metric.sphere 0 1) :=
    ⟨hq'.isPiecewiseAffineOn.mono hsub', hqM' ▸ (hq'.bijOn.injOn.mono hsub').bijOn_image⟩
  obtain ⟨Φ, hΦ, hΦe⟩ := exists_extension_sphere_three hC hC' ((hqM₁.comp hφ).comp hkM)
  refine ⟨k' ∘ Φ ∘ q, hk'.comp (hΦ.comp hq), fun y hy ↦ ?_⟩
  simp only [Function.comp, hΦe (hqM.subset (mem_image_of_mem q hy)), hik.1 (hsub hy)]
  exact hik'.1 (hsub' (hφ.bijOn.mapsTo hy))

/-- **Reflection at a point.**  The link in the manifold has a self-bijection, in suitable
coordinates the reflection of the cube in its equator, fixed on the link in the polyhedron. -/
theorem exists_linkPair_reflection (hX : IsFlatSimpleSubpolyhedron X W) (hx : x ∈ X)
    (hK : K.faces.Finite) (hM : M.faces ⊆ K.faces) (hxM : {x} ∈ M.faces)
    (hKW : ∀ᶠ y in 𝓝 x, y ∈ K.space ↔ y ∈ W) (hMX : ∀ᶠ y in 𝓝 x, y ∈ M.space ↔ y ∈ X) :
    ∃ (q : E → Fin 4 → ℝ) (ρ : E → E),
      IsPiecewiseAffineBijOn q (K.link {x}).space (Metric.sphere 0 1) ∧
        IsPiecewiseAffineBijOn ρ (K.link {x}).space (K.link {x}).space ∧
        EqOn ρ id (M.link {x}).space ∧
        ∀ y ∈ (K.link {x}).space, q (ρ y) = Function.update (q y) 3 (-(q y 3)) := by
  obtain ⟨C, -, q, hq, hqM⟩ := exists_linkPair_flat hX hx hK hM hxM hKW hMX
  obtain ⟨k, hk, hik⟩ := exists_symm_space (finite_link hK {x}) hq
  let r : (Fin 4 → ℝ) →ᴬ[ℝ] (Fin 4 → ℝ) := (ContinuousLinearMap.pi fun j : Fin 4 ↦
    if j = 3 then -ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) j
    else ContinuousLinearMap.proj j).toContinuousAffineMap
  have hr : ∀ p, r p = Function.update p 3 (-(p 3)) := fun p ↦ by
    ext j
    rcases eq_or_ne j 3 with rfl | h <;> simp [r, *]
  have hnorm : ∀ p, ‖r p‖ = ‖p‖ := fun p ↦ by
    refine le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg p)).2 fun j ↦ ?_)
      ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j ↦ ?_)
    · rcases eq_or_ne j 3 with rfl | h <;>
        simpa [hr, *] using norm_le_pi_norm p _
    · refine le_trans (le_of_eq ?_) (norm_le_pi_norm (r p) j)
      rcases eq_or_ne j 3 with rfl | h <;> simp [hr, *]
  have hrr : ∀ p, r (r p) = p := fun p ↦ by simp [hr]
  have hrb : BijOn r (Metric.sphere 0 1) (Metric.sphere 0 1) := by
    refine ⟨fun p hp ↦ ?_, fun p _ p' _ h ↦ by rw [← hrr p, h, hrr], fun p hp ↦
      ⟨r p, ?_, hrr p⟩⟩ <;> simpa [hnorm] using hp
  refine ⟨q, k ∘ r ∘ q, hq, hk.comp ((IsPiecewiseAffineBijOn.of_affine r hrb).comp hq),
    fun y hy ↦ ?_, fun y hy ↦ ?_⟩
  · have h := hqM.subset (mem_image_of_mem q hy)
    simp only [Function.comp, hr, id_eq, h.1.1, neg_zero]
    rw [Function.update_eq_self_iff.2 h.1.1.symm]
    exact hik.1 (space_mono (faces_link_subset hM {x}) hy)
  · exact (hik.2 (hrb.mapsTo (hq.bijOn.mapsTo hy))).trans (hr (q y))

end HandleCalculus
