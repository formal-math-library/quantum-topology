import Canon.Other.Proofs.Lemmas.Manifold.Collar
import Canon.Other.Proofs.Lemmas.Manifold.DenseInterior
import Canon.Other.Proofs.Lemmas.Manifold.Interior.Connected
import Canon.Other.Proofs.Lemmas.Manifold.Open.CollarExtension
import Canon.Other.Proofs.Lemmas.Manifold.Surface.DiscCut
import Canon.Other.Proofs.Lemmas.Manifold.Surface.DiscSuperset
import Canon.Other.Proofs.Lemmas.Manifold.Surface.OpenPlane
import Canon.Other.Proofs.Lemmas.Manifold.Surface.BoundaryCircle
import Canon.Other.Proofs.Lemmas.Manifold.SurfaceComplexity.Basic
import Canon.Other.Proofs.Lemmas.Topology.BallExhaustion.Basic
import Canon.Other.Proofs.Lemmas.Topology.CoveringLocallyCompact
import Canon.Other.Proofs.Lemmas.Topology.CoveringSecondCountable
import Canon.Other.Proofs.Lemmas.Topology.OneManifoldArcs
import Canon.Other.Proofs.Lemmas.Topology.UniversalCover
import Canon.Other.Proofs.Manifold.Aspherical

/-!
# Simply connected surfaces with boundary are exhausted by discs

Each compact set of a simply connected surface with non-empty boundary lies in an embedded closed
disc, so this holds for the universal covers of surfaces with boundary. With an open
collar attached the surface is an open simply connected surface, in which the compact set lies in
a disc. A boundary circle bounds a disc there, which is the whole surface; otherwise the boundary
crosses the disc in finitely many disjoint arcs, and straightening the crosscuts leaves a convex
piece inside the surface.

## Main results

* `Canon.IsTopologicalManifoldWithBoundary.isBallExhausted_of_simplyConnected`
* `Canon.IsUniversalCover.isBallExhausted_surface`
* `Canon.IsTopologicalManifoldWithBoundary.exists_isUniversalCover_isBallExhausted`
* `Canon.IsUniversalCover.isBallExhausted_surface_of_infinite`: the same for a surface without
  boundary whose fundamental group is infinite, as its universal cover is a plane.
-/

noncomputable section

open Set Metric Function Topology
open scoped unitInterval

namespace Canon

namespace OpenCollarExtension

variable {n : ℕ} {M : Type*} [TopologicalSpace M]

/-- The manifold is homotopy equivalent to its extension. -/
def homotopyEquiv (n : ℕ) (M : Type*) [TopologicalSpace M] :
    ContinuousMap.HomotopyEquiv (OpenCollarExtension n M) M where
  toFun := ⟨fun p ↦ p.1.1, by fun_prop⟩
  invFun := incl n M
  left_inv := ⟨{
    toFun := fun q ↦ ⟨(q.2.1.1, (q.1 : ℝ) * q.2.1.2), q.2.2.imp (fun h ↦ by simp [h])
      fun h ↦ ⟨h.1, mul_nonneg q.1.2.1 h.2⟩⟩
    continuous_toFun := by fun_prop
    map_zero_left := fun p ↦ Subtype.ext (Prod.ext rfl (by simp [incl]))
    map_one_left := fun p ↦ Subtype.ext (Prod.ext rfl (by simp)) }⟩
  right_inv := ⟨ContinuousMap.Homotopy.refl _⟩

/-- The extension of a simply connected manifold is simply connected. -/
theorem simplyConnectedSpace [SimplyConnectedSpace M] :
    SimplyConnectedSpace (OpenCollarExtension n M) :=
  (homotopyEquiv n M).simplyConnectedSpace

/-- The manifold is closed in its extension. -/
theorem isClosedEmbedding_incl : IsClosedEmbedding (incl n M) := by
  have hr : range (incl n M) = {p : OpenCollarExtension n M | p.1.2 = 0} := Subset.antisymm
    (range_subset_iff.2 fun _ ↦ rfl) fun p hp ↦ ⟨p.1.1, Subtype.ext (Prod.ext rfl hp.symm)⟩
  refine ⟨.of_comp (incl n M).continuous (continuous_fst.comp continuous_subtype_val)
    IsEmbedding.id, ?_⟩
  rw [hr]
  exact isClosed_eq (continuous_snd.comp continuous_subtype_val) continuous_const

/-- The interior of the manifold in its extension is its interior. -/
theorem interior_range_incl :
    interior (range (incl n M)) = incl n M '' manifoldInterior n M := by
  refine Subset.antisymm (fun p hp ↦ ?_) (interior_maximal (image_subset_range _ _) ?_)
  · obtain ⟨x, rfl⟩ := interior_subset hp
    refine mem_image_of_mem _ (by_contra fun hx ↦ ?_)
    let γ : ℝ → OpenCollarExtension n M := fun s ↦ ⟨(x, max s 0), Or.inr ⟨hx, le_max_right _ _⟩⟩
    have hγ : Continuous γ := by fun_prop
    have h0 : γ ⁻¹' interior (range (incl n M)) ∈ 𝓝 (0 : ℝ) :=
      hγ.continuousAt.preimage_mem_nhds (isOpen_interior.mem_nhds (by
        simpa [γ, incl] using hp))
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 h0
    obtain ⟨y, hy⟩ := interior_subset (hball (show ε / 2 ∈ ball (0 : ℝ) ε by
      simp [abs_of_pos hε, hε]))
    have := congrArg (fun q : OpenCollarExtension n M ↦ q.1.2) hy
    simp [incl, γ, (half_pos hε).le] at this
    linarith
  · have : incl n M '' manifoldInterior n M =
        (fun p : OpenCollarExtension n M ↦ p.1.1) ⁻¹' manifoldInterior n M := Subset.antisymm
      (image_subset_iff.2 fun _ hx ↦ hx) fun p hp ↦ ⟨p.1.1, hp, Subtype.ext (Prod.ext rfl
        (p.2.resolve_right fun h ↦ h.1 hp).symm)⟩
    rw [this]
    exact isOpen_manifoldInterior.preimage (continuous_fst.comp continuous_subtype_val)

/-- The frontier of the manifold in its extension is its boundary. -/
theorem frontier_range_incl :
    frontier (range (incl n M)) = incl n M '' manifoldBoundary n M := by
  rw [isClosedEmbedding_incl.isClosed_range.frontier_eq, interior_range_incl, ← image_univ,
    ← image_sdiff isClosedEmbedding_incl.injective, ← compl_eq_univ_sdiff]
  rfl

end OpenCollarExtension

universe u

variable {V : Type*} [TopologicalSpace V]

open OpenCollarExtension

/-- A boundary circle of a simply connected surface bounds the whole surface. -/
theorem exists_isDiscMap_of_boundary_circle [SimplyConnectedSpace V]
    (h : IsTopologicalManifoldWithBoundary 2 V) {b : manifoldBoundary 2 V}
    (φ : connectedComponent b ≃ₜ Circle) :
    ∃ D : ℂ → OpenCollarExtension 2 V, IsDiscMap D ∧ D '' closedBall 0 1 = range (incl 2 V) := by
  classical
  have := h.t2Space
  let := OpenCollarExtension.chartedSpace h
  have hP : HasPlaneCharts (OpenCollarExtension 2 V) :=
    hasPlaneCharts_of_manifoldInterior_eq_univ manifoldInterior_eq_univ_of_chartedSpace
  have := hP.locallyPathConnectedSpace
  have := OpenCollarExtension.simplyConnectedSpace (n := 2) (M := V)
  let pt : Circle → OpenCollarExtension 2 V := fun u ↦ incl 2 V (φ.symm u).1.1
  have hpt : Continuous pt := (incl 2 V).continuous.comp
    (continuous_subtype_val.comp (continuous_subtype_val.comp φ.symm.continuous))
  have hpti : Injective pt := fun u v e ↦ φ.symm.injective (Subtype.ext (Subtype.ext
    (isClosedEmbedding_incl.injective e)))
  let γ : ℂ → OpenCollarExtension 2 V := fun z ↦
    if hz : z ∈ sphere (0 : ℂ) 1 then pt ⟨z, hz⟩ else pt 1
  have hγ : ∀ (z : ℂ) (hz : z ∈ sphere (0 : ℂ) 1), γ z = pt ⟨z, hz⟩ := fun z hz ↦ dif_pos hz
  have hγc : ContinuousOn γ (sphere 0 1) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact hpt.congr fun u ↦ (hγ u.1 u.2).symm
  obtain ⟨F, hF, hFγ⟩ := exists_continuousOn_closedBall_eqOn_sphere hγc
  obtain ⟨D, hD, hDs⟩ := exists_isDiscMap_of_liftableMaps hP .of_simplyConnected hF
    fun z hz w hw e ↦ by
      rw [hFγ hz, hFγ hw, hγ z hz, hγ w hw] at e
      exact congrArg Subtype.val (hpti e)
  have hsph : ∀ q ∈ D '' sphere 0 1, ∃ x ∈ manifoldBoundary 2 V, incl 2 V x = q := fun q hq ↦ by
    rw [hDs, hFγ.image_eq] at hq
    obtain ⟨z, hz, rfl⟩ := hq
    exact ⟨_, (φ.symm ⟨z, hz⟩).1.2, (hγ z hz).symm⟩
  have hsplit : ∀ q ∈ D '' closedBall 0 1, q ∈ D '' ball 0 1 ∨ q ∈ D '' sphere 0 1 :=
    fun q hq ↦ by rwa [← mem_union, ← image_union, ball_union_sphere]
  have hsub : D '' closedBall 0 1 ⊆ range (incl 2 V) := by
    intro q hq
    by_contra hqr
    have ht : q.1.2 ≠ 0 := fun e ↦ hqr ⟨q.1.1, Subtype.ext (Prod.ext rfl e.symm)⟩
    obtain ⟨hb, h0⟩ := q.2.resolve_left ht
    let Γ : Ioi (0 : ℝ) → OpenCollarExtension 2 V := fun s ↦
      ⟨(q.1.1, s), Or.inr ⟨hb, le_of_lt s.2⟩⟩
    have hΓ : Continuous Γ := by fun_prop
    have : PreconnectedSpace (Ioi (0 : ℝ)) :=
      isPreconnected_iff_preconnectedSpace.1 isPreconnected_Ioi
    have hmiss : ∀ s, Γ s ∉ D '' sphere 0 1 := fun s hs ↦ by
      obtain ⟨x, -, hx⟩ := hsph _ hs
      exact (ne_of_gt (mem_Ioi.1 s.2)) (congrArg (fun r : OpenCollarExtension 2 V ↦ r.1.2) hx).symm
    have hin : range Γ ⊆ D '' ball 0 1 := by
      refine (isPreconnected_range hΓ).subset_left_of_subset_union (hD.isOpen_image_ball hP)
        hD.isCompact_image.isClosed.isOpen_compl
        (disjoint_compl_right.mono_left (image_mono ball_subset_closedBall)) ?_
        ⟨q, ⟨⟨q.1.2, lt_of_le_of_ne h0 (Ne.symm ht)⟩, Subtype.ext rfl⟩, ?_⟩
      · rintro _ ⟨s, rfl⟩
        by_cases hs : Γ s ∈ D '' closedBall 0 1
        exacts [Or.inl ((hsplit _ hs).resolve_right (hmiss s)), Or.inr hs]
      · exact (hsplit q hq).resolve_right (hmiss ⟨q.1.2, lt_of_le_of_ne h0 (Ne.symm ht)⟩)
    obtain ⟨C, hC⟩ := (hD.isCompact_image.image
      (continuous_snd.comp continuous_subtype_val)).bddAbove
    have := hC ⟨_, image_mono ball_subset_closedBall (hin ⟨⟨max C 0 + 1, mem_Ioi.2 (by positivity)⟩,
      rfl⟩), rfl⟩
    linarith [le_max_left C 0, show max C 0 + 1 ≤ C from this]
  refine ⟨D, hD, hsub.antisymm ?_⟩
  have hball : D '' ball 0 1 ⊆ incl 2 V '' manifoldInterior 2 V := by
    rw [← interior_range_incl]
    exact interior_maximal ((image_mono ball_subset_closedBall).trans hsub)
      (hD.isOpen_image_ball hP)
  have hint : incl 2 V '' manifoldInterior 2 V ⊆ D '' ball 0 1 := by
    refine (h.isPreconnected_manifoldInterior.image _
      (incl 2 V).continuous.continuousOn).subset_left_of_subset_union (hD.isOpen_image_ball hP)
      hD.isCompact_image.isClosed.isOpen_compl
      (disjoint_compl_right.mono_left (image_mono ball_subset_closedBall)) ?_
      ⟨D 0, hball (mem_image_of_mem D (mem_ball_self one_pos)),
        mem_image_of_mem D (mem_ball_self one_pos)⟩
    rintro _ ⟨x, hx, rfl⟩
    by_cases hxD : incl 2 V x ∈ D '' closedBall 0 1
    · refine Or.inl ((hsplit _ hxD).resolve_right fun hs ↦ ?_)
      obtain ⟨y, hy, hyx⟩ := hsph _ hs
      exact (isClosedEmbedding_incl.injective hyx ▸ hy : x ∈ manifoldBoundary 2 V) hx
    · exact Or.inr hxD
  rw [← image_univ, ← h.dense_manifoldInterior.closure_eq]
  exact ((incl 2 V).continuous.continuousOn.image_closure).trans
    (closure_minimal (hint.trans (image_mono ball_subset_closedBall)) hD.isCompact_image.isClosed)

/-- Each compact set of a connected surface lies in the closure of a connected set with compact
closure in the interior. -/
theorem exists_isPreconnected_subset_interior [PreconnectedSpace V] [Nonempty V]
    (h : IsTopologicalManifoldWithBoundary 2 V) {C : Set V} (hC : IsCompact C) :
    ∃ O ⊆ manifoldInterior 2 V, IsPreconnected O ∧ O.Nonempty ∧ IsCompact (closure O) ∧
      C ⊆ closure O := by
  classical
  have := h.t2Space
  have := h.locallyPathConnectedSpace
  have key : ∀ x : V, ∃ N : Set V, IsOpen N ∧ x ∈ N ∧ IsCompact (closure N) ∧
      IsPreconnected (N ∩ manifoldInterior 2 V) := by
    intro x
    obtain ⟨e, hxe⟩ := h.exists_chart x
    obtain ⟨O, hO, hOe⟩ := isOpen_induced_iff.1 e.open_target
    obtain ⟨ε, hε, hball⟩ := nhds_basis_closedBall.mem_iff.1
      (hO.mem_nhds (hOe.symm.subset (e.map_source hxe)))
    let B : Set (EuclideanHalfSpace 2) := Subtype.val ⁻¹' closedBall (e x).val ε
    have hB : B ⊆ e.target := fun v hv ↦ hOe.subset (hball hv)
    have hBc : IsCompact B := by
      rw [IsEmbedding.subtypeVal.isCompact_iff, image_preimage_eq_inter_range]
      exact (isCompact_closedBall _ _).inter_right (by
        rw [Subtype.range_coe_subtype]
        exact isClosed_le continuous_const (PiLp.continuous_apply 2 _ 0))
    let T : Set (EuclideanHalfSpace 2) := Subtype.val ⁻¹' ball (e x).val ε
    have hT : T ⊆ e.target := (preimage_mono ball_subset_closedBall).trans hB
    refine ⟨e.symm '' T, e.isOpen_image_symm_of_subset_target
      (isOpen_ball.preimage continuous_subtype_val) hT, ⟨e x, mem_ball_self hε, e.left_inv hxe⟩,
      (hBc.image_of_continuousOn (e.continuousOn_symm.mono hB)).of_isClosed_subset isClosed_closure
        (closure_minimal (image_mono (preimage_mono ball_subset_closedBall))
          (hBc.image_of_continuousOn (e.continuousOn_symm.mono hB)).isClosed), ?_⟩
    -- the inside of the half ball is convex
    let T' : Set (EuclideanHalfSpace 2) :=
      Subtype.val ⁻¹' (ball (e x).val ε ∩ {v | 0 < v 0})
    have hT' : IsPreconnected T' := IsInducing.subtypeVal.isPreconnected_image.1 (by
      convert ((convex_ball (e x).val ε).inter (convex_halfSpace_gt
        (EuclideanSpace.proj (0 : Fin 2) : _ →L[ℝ] ℝ).toLinearMap.isLinear 0)).isPreconnected
        using 1
      ext v
      exact ⟨by rintro ⟨w, hw, rfl⟩; exact hw,
        fun hv ↦ ⟨⟨v, (le_of_lt hv.2 : (0 : ℝ) ≤ v 0)⟩, hv, rfl⟩⟩)
    have heq : e.symm '' T ∩ manifoldInterior 2 V = e.symm '' T' := by
      ext y
      constructor
      · rintro ⟨⟨v, hv, rfl⟩, hy⟩
        refine ⟨v, ⟨hv, lt_of_le_of_ne v.2 fun h0 ↦ ?_⟩, rfl⟩
        rw [OpenPartialHomeomorph.mem_manifoldInterior_iff e (e.map_target (hT hv)),
          e.right_inv (hT hv)] at hy
        exact mem_manifoldBoundary_halfSpace_iff.2 h0.symm hy
      · rintro ⟨v, hv, rfl⟩
        refine ⟨mem_image_of_mem _ hv.1, ?_⟩
        rw [OpenPartialHomeomorph.mem_manifoldInterior_iff e (e.map_target (hT hv.1)),
          e.right_inv (hT hv.1)]
        exact mem_manifoldInterior_of_pos hv.2
    rw [heq]
    exact hT'.image _ (e.continuousOn_symm.mono fun v hv ↦ hT hv.1)
  choose N hNo hxN hNc hNp using key
  obtain ⟨x₀, hx₀⟩ : (manifoldInterior 2 V).Nonempty := h.dense_manifoldInterior.nonempty
  have hpc : IsPathConnected (manifoldInterior 2 V) :=
    isOpen_manifoldInterior.isConnected_iff_isPathConnected.1
    ⟨⟨x₀, hx₀⟩, h.isPreconnected_manifoldInterior⟩
  have hy : ∀ x : V, ∃ y, y ∈ N x ∩ manifoldInterior 2 V := fun x ↦
    h.dense_manifoldInterior.inter_open_nonempty _ (hNo x) ⟨x, hxN x⟩
  choose y hy using hy
  have hjoin : ∀ x, JoinedIn (manifoldInterior 2 V) x₀ (y x) := fun x ↦
    hpc.joinedIn x₀ hx₀ (y x) (hy x).2
  obtain ⟨t, ht⟩ := hC.elim_finite_subcover N hNo fun x _ ↦ mem_iUnion.2 ⟨x, hxN x⟩
  let A : V → Set V := fun x ↦ range (hjoin x).somePath ∪ (N x ∩ manifoldInterior 2 V)
  refine ⟨{x₀} ∪ ⋃ x ∈ t, A x, union_subset (singleton_subset_iff.2 hx₀) (iUnion₂_subset fun x _ ↦
    union_subset (range_subset_iff.2 (hjoin x).somePath_mem) inter_subset_right), ?_,
    ⟨x₀, Or.inl rfl⟩, ?_, fun z hz ↦ ?_⟩
  · refine isPreconnected_of_forall x₀ fun z hz ↦ ?_
    rcases hz with hz | hz
    · exact ⟨{x₀}, subset_union_left, rfl, hz, isPreconnected_singleton⟩
    obtain ⟨x, hx, hzx⟩ := mem_iUnion₂.1 hz
    exact ⟨A x, (subset_biUnion_of_mem (u := A) hx).trans subset_union_right,
      Or.inl ⟨0, (hjoin x).somePath.source⟩, hzx,
      (isPreconnected_range (hjoin x).somePath.continuous).union (y x)
        ⟨1, (hjoin x).somePath.target⟩ (hy x) (hNp x)⟩
  · have hK : IsCompact ({x₀} ∪ ⋃ x ∈ t, (range (hjoin x).somePath ∪ closure (N x))) :=
      isCompact_singleton.union (t.finite_toSet.isCompact_biUnion fun x _ ↦
        (isCompact_range (hjoin x).somePath.continuous).union (hNc x))
    exact hK.of_isClosed_subset isClosed_closure (closure_minimal (union_subset_union_right _
      (iUnion₂_mono fun x _ ↦ union_subset_union_right _
        (inter_subset_left.trans subset_closure))) hK.isClosed)
  · obtain ⟨x, hx, hzx⟩ := mem_iUnion₂.1 (ht hz)
    exact closure_mono ((subset_union_right.trans (subset_biUnion_of_mem (u := A) hx)).trans
      subset_union_right) (h.dense_manifoldInterior.open_subset_closure_inter (hNo x) hzx)

/-- A disc in the extension lying in the surface is a disc in the surface. -/
theorem exists_ball_of_isDiscMap {q : ℂ → OpenCollarExtension 2 V} (hq : IsDiscMap q) [T2Space V]
    (hsub : q '' closedBall 0 1 ⊆ range (incl 2 V)) {C : Set V}
    (hC : incl 2 V '' C ⊆ q '' closedBall 0 1) :
    ∃ b : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 → V, IsEmbedding b ∧ C ⊆ range b := by
  let e := (Complex.orthonormalBasisOneI.repr : ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2))
  have he : ∀ v : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1, e.symm v ∈ closedBall (0 : ℂ) 1 :=
    fun v ↦ mem_closedBall_zero_iff.2
      ((e.symm.norm_map v).trans_le (mem_closedBall_zero_iff.1 v.2))
  let b : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 → V := fun v ↦ (q (e.symm v)).1.1
  have hbc : Continuous b := (continuous_fst.comp continuous_subtype_val).comp
    (hq.continuousOn.comp_continuous (e.symm.continuous.comp continuous_subtype_val) he)
  have hq' : ∀ v, incl 2 V (b v) = q (e.symm v) := fun v ↦ by
    obtain ⟨x, hx⟩ := hsub (mem_image_of_mem q (he v))
    show incl 2 V (q (e.symm v)).1.1 = _
    rw [← hx]
    rfl
  have : CompactSpace (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  refine ⟨b, (hbc.isClosedEmbedding fun u v huv ↦ Subtype.ext (e.symm.injective (hq.injOn (he u)
    (he v) (by rw [← hq', ← hq', huv])))).isEmbedding, fun x hx ↦ ?_⟩
  obtain ⟨z, hz, hzx⟩ := hC (mem_image_of_mem _ hx)
  refine ⟨⟨e z, mem_closedBall_zero_iff.2 ((e.norm_map z).trans_le (mem_closedBall_zero_iff.1 hz))⟩,
    (isClosedEmbedding_incl (n := 2) (M := V)).injective ?_⟩
  rw [hq', ← hzx]
  exact congrArg q (e.symm_apply_apply z)

/-- **Simply connected surfaces with boundary are exhausted by discs**. -/
theorem IsTopologicalManifoldWithBoundary.isBallExhausted_of_simplyConnected
    [SimplyConnectedSpace V] (h : IsTopologicalManifoldWithBoundary 2 V)
    (hb : (manifoldBoundary 2 V).Nonempty) : IsBallExhausted 2 (univ : Set V) := by
  intro C _ hC
  classical
  have := h.t2Space
  suffices hex : ∃ q : ℂ → OpenCollarExtension 2 V, IsDiscMap q ∧
      q '' closedBall 0 1 ⊆ range (incl 2 V) ∧ incl 2 V '' C ⊆ q '' closedBall 0 1 by
    obtain ⟨q, hq, hsub, hCq⟩ := hex
    obtain ⟨b, hb, hCb⟩ := exists_ball_of_isDiscMap hq hsub hCq
    exact ⟨b, hb, subset_univ _, hCb⟩
  let := OpenCollarExtension.chartedSpace h
  have hP : HasPlaneCharts (OpenCollarExtension 2 V) :=
    hasPlaneCharts_of_manifoldInterior_eq_univ manifoldInterior_eq_univ_of_chartedSpace
  have := OpenCollarExtension.simplyConnectedSpace (n := 2) (M := V)
  have hA := h.hasArcs_manifoldBoundary
  by_cases hcirc : ∃ b : manifoldBoundary 2 V, Nonempty (connectedComponent b ≃ₜ Circle)
  · obtain ⟨b, ⟨φ⟩⟩ := hcirc
    obtain ⟨D, hD, hDr⟩ := exists_isDiscMap_of_boundary_circle h φ
    exact ⟨D, hD, hDr.le, hDr ▸ image_subset_range _ _⟩
  have hno : ∀ b : manifoldBoundary 2 V, IsEmpty (connectedComponent b ≃ₜ Circle) := fun b ↦
    not_nonempty_iff.1 fun hb ↦ hcirc ⟨b, hb⟩
  obtain ⟨O, hOi, hOp, hOne, hOc, hCO⟩ := exists_isPreconnected_subset_interior h hC
  set O' := incl 2 V '' O
  have hcl : closure O' = incl 2 V '' closure O :=
    (isClosedEmbedding_incl.closure_image_eq O)
  obtain ⟨p, hp, hKp⟩ := hP.exists_isDiscMap_superset
    (not_compactSpace_iff.2 (OpenCollarExtension.noncompactSpace hb))
    (hOc.image (incl 2 V).continuous)
  let j : manifoldBoundary 2 V → OpenCollarExtension 2 V := fun x ↦ incl 2 V x
  have hj : IsClosedEmbedding j := isClosedEmbedding_incl.comp
    isClosed_manifoldBoundary.isClosedEmbedding_subtypeVal
  have hKb : IsCompact (j ⁻¹' (p '' closedBall 0 1)) := hj.isCompact_preimage hp.isCompact_image
  obtain ⟨n, G, hG, hGd, hGcov⟩ := hA.exists_disjoint_arcs hno hKb
  have hR : ∀ i, ∃ R : ℝ, 0 ≤ R ∧ ∀ t, j (G i t) ∈ p '' closedBall 0 1 → |t| ≤ R := fun i ↦ by
    have hK : IsCompact ((j ⁻¹' (p '' closedBall 0 1)) ∩ range (G i)) := by
      refine hKb.of_isClosed_subset ?_ inter_subset_left
      have : (j ⁻¹' (p '' closedBall 0 1)) ∩ range (G i) =
          (j ⁻¹' (p '' closedBall 0 1)) \ ⋃ k ∈ ({i}ᶜ : Set (Fin n)), range (G k) := by
        refine Subset.antisymm (fun x hx ↦ ⟨hx.1, ?_⟩) fun x hx ↦ ⟨hx.1, ?_⟩
        · simp only [mem_iUnion, not_exists]
          exact fun k hk hxk ↦ disjoint_left.1 (hGd hk) hxk hx.2
        · obtain ⟨k, hk⟩ := mem_iUnion.1 (hGcov hx.1)
          by_cases hki : k = i
          · exact hki ▸ hk
          · exact absurd (mem_iUnion₂.2 ⟨k, hki, hk⟩) hx.2
      rw [this]
      exact hKb.isClosed.sdiff (isOpen_biUnion fun k _ ↦ (hG k).isOpen_range)
    have := (hG i).isEmbedding.isInducing.isCompact_preimage' hK inter_subset_right
    obtain ⟨R, hR⟩ := this.isBounded.exists_norm_le
    exact ⟨max R 0, le_max_right _ _, fun t ht ↦
      (Real.norm_eq_abs t ▸ hR t ⟨ht, mem_range_self t⟩ : |t| ≤ R).trans (le_max_left _ _)⟩
  choose R hR0 hR using hR
  obtain ⟨q, hq, hqW, hOq⟩ := hp.exists_isDiscMap_subset hP
    (W := range (incl 2 V)) (O := O') isClosedEmbedding_incl.isClosed_range
    (hOp.image _ (incl 2 V).continuous.continuousOn) (hOne.image _)
    (by rw [interior_range_incl]; exact image_mono hOi) (by rwa [hcl]) (fun i t ↦ j (G i t))
    (fun i ↦ hj.continuous.comp (hG i).continuous) (fun i ↦ -(R i + 1)) (fun i ↦ R i + 1)
    (fun i hi ↦ by
      have := hR i _ hi
      rw [abs_neg, abs_of_nonneg (by linarith [hR0 i])] at this
      linarith)
    (fun i hi ↦ by
      have := hR i _ hi
      rw [abs_of_nonneg (by linarith [hR0 i])] at this
      linarith)
    (fun i k s _ t _ e ↦ by
      have e' := hj.injective e
      obtain rfl : i = k := by_contra fun hne ↦
        disjoint_left.1 (hGd hne) (mem_range_self s) (e' ▸ mem_range_self t)
      exact ⟨rfl, (hG i).injective e'⟩)
    (fun i t _ hi ↦ by
      rw [interior_range_incl, isClosedEmbedding_incl.injective.mem_set_image] at hi
      exact (G i t).2 hi)
    (by
      rintro _ ⟨hf, hx⟩
      rw [frontier_range_incl] at hf
      obtain ⟨x, hxb, rfl⟩ := hf
      have hxK : (⟨x, hxb⟩ : manifoldBoundary 2 V) ∈ j ⁻¹' (p '' closedBall 0 1) :=
        image_mono ball_subset_closedBall hx
      obtain ⟨i, t, hit⟩ := mem_iUnion.1 (hGcov hxK)
      refine mem_iUnion.2 ⟨i, t, ?_, congrArg j hit⟩
      have := hR i t (by rw [hit]; exact hxK)
      exact ⟨by linarith [neg_abs_le t], by linarith [le_abs_self t]⟩)
  exact ⟨q, hq, hqW, (image_mono hCO).trans (hcl ▸ hOq)⟩

/-- **A universal cover of a surface with boundary is exhausted by discs**. -/
theorem IsUniversalCover.isBallExhausted_surface {S : Type*} [TopologicalSpace S]
    (h : IsTopologicalManifoldWithBoundary 2 S) (hb : (manifoldBoundary 2 S).Nonempty) {q : V → S}
    (hq : IsUniversalCover q) : IsBallExhausted 2 (univ : Set V) := by
  have := h.t2Space
  have := h.secondCountable
  have := hq.simplyConnectedSpace
  have hloc := hq.isCoveringMap.isLocalHomeomorph
  have hV : IsTopologicalManifoldWithBoundary 2 V :=
    ⟨t2Space_of_isCoveringMap hq.isCoveringMap,
      secondCountableTopology_of_isCoveringMap hq.isCoveringMap, fun v ↦ by
        obtain ⟨φ, hv, hφ⟩ := hloc v
        obtain ⟨e, he⟩ := h.exists_chart (q v)
        refine ⟨φ.trans e, hv, ?_⟩
        show φ v ∈ e.source
        rwa [← hφ]⟩
  refine hV.isBallExhausted_of_simplyConnected ?_
  obtain ⟨s, hs⟩ := hb
  obtain ⟨v, rfl⟩ := hq.surjective s
  obtain ⟨φ, hv, hφ⟩ := hloc v
  refine ⟨v, (OpenPartialHomeomorph.mem_manifoldBoundary_iff φ hv).2 ?_⟩
  rwa [← hφ]

/-- A connected manifold with boundary has a universal cover. -/
theorem IsTopologicalManifoldWithBoundary.exists_isUniversalCover {n : ℕ} [NeZero n] {S : Type u}
    [TopologicalSpace S] [ConnectedSpace S] (h : IsTopologicalManifoldWithBoundary n S) :
    ∃ (W : Type u) (_ : TopologicalSpace W) (q : W → S), IsUniversalCover q := by
  have := h.locallyPathConnectedSpace
  have : PathConnectedSpace S := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  obtain ⟨W, _, q, hq, hqs, hW, -⟩ := exists_simplyConnected_covering (X := S) fun x ↦ by
    obtain ⟨N, -, hN, hxN, hs⟩ := h.exists_isSimplyConnected_nhds x univ Filter.univ_mem
    refine ⟨N, hN.mem_nhds hxN, fun a l hl ↦ ?_⟩
    have := hs.simplyConnectedSpace
    let l' : Path (⟨a, l.source ▸ hl (mem_range_self 0)⟩ : N)
        ⟨a, l.source ▸ hl (mem_range_self 0)⟩ :=
      { toFun := fun t ↦ ⟨l t, hl (mem_range_self t)⟩
        source' := Subtype.ext l.source
        target' := Subtype.ext l.target }
    exact (SimplyConnectedSpace.paths_homotopic l' (Path.refl _)).map
      ⟨Subtype.val, continuous_subtype_val⟩
  exact ⟨W, inferInstance, q, hq, hqs, hW⟩

/-- A connected surface with boundary has a universal cover exhausted by discs. -/
theorem IsTopologicalManifoldWithBoundary.exists_isUniversalCover_isBallExhausted {S : Type u}
    [TopologicalSpace S] [ConnectedSpace S] (h : IsTopologicalManifoldWithBoundary 2 S)
    (hb : (manifoldBoundary 2 S).Nonempty) :
    ∃ (W : Type u) (_ : TopologicalSpace W) (q : W → S),
      IsUniversalCover q ∧ IsBallExhausted 2 (univ : Set W) := by
  obtain ⟨W, _, q, hcov⟩ := h.exists_isUniversalCover
  exact ⟨W, inferInstance, q, hcov, hcov.isBallExhausted_surface h hb⟩

/-- A space homeomorphic to the plane is exhausted by discs. -/
theorem isBallExhausted_of_homeomorph_complex {X : Type*} [TopologicalSpace X] (e : ℂ ≃ₜ X) :
    IsBallExhausted 2 (univ : Set X) := fun C _ hC => by
  obtain ⟨r, hr⟩ := (hC.image e.symm.continuous).isBounded.exists_norm_le
  let R : ℝ := max r 1
  have hR : 0 < R := zero_lt_one.trans_le (le_max_right r 1)
  let f : EuclideanSpace ℝ (Fin 2) ≃ₜ X :=
    ((Complex.orthonormalBasisOneI.repr.symm.toHomeomorph).trans
      (Homeomorph.smulOfNeZero R hR.ne')).trans e
  refine ⟨fun v => f v.1, f.isEmbedding.comp IsEmbedding.subtypeVal, subset_univ _, fun x hx => ?_⟩
  refine ⟨⟨Complex.orthonormalBasisOneI.repr (R⁻¹ • e.symm x), ?_⟩, ?_⟩
  · rw [mem_closedBall_zero_iff, LinearIsometryEquiv.norm_map, norm_smul, norm_inv,
      Real.norm_of_nonneg hR.le, inv_mul_le_iff₀ hR, mul_one]
    exact (hr _ (mem_image_of_mem _ hx)).trans (le_max_left r 1)
  · simp [f, hR.ne']

/-- A universal cover of a surface without boundary with infinite fundamental group is exhausted
by discs: it is an open plane. -/
theorem IsUniversalCover.isBallExhausted_surface_of_infinite {S : Type*} [TopologicalSpace S]
    (h : IsTopologicalManifoldWithBoundary 2 S) (hb : manifoldBoundary 2 S = ∅) (s : S)
    [Infinite (FundamentalGroup S s)] {q : V → S} (hq : IsUniversalCover q) :
    IsBallExhausted 2 (univ : Set V) := by
  have := h.t2Space
  have := h.secondCountable
  have := hq.simplyConnectedSpace
  have hloc := hq.isCoveringMap.isLocalHomeomorph
  have : T2Space V := t2Space_of_isCoveringMap hq.isCoveringMap
  have : SecondCountableTopology V := secondCountableTopology_of_isCoveringMap hq.isCoveringMap
  have hplane : HasPlaneCharts V := fun v => by
    obtain ⟨φ, hv, -⟩ := hloc v
    obtain ⟨c, hc⟩ :=
      hasPlaneCharts_of_manifoldInterior_eq_univ (manifoldBoundary_eq_empty_iff.1 hb) (φ v)
    exact ⟨φ.trans c, hv, hc⟩
  have := h.locallyCompactSpace
  have : LocallyCompactSpace V := locallyCompactSpace_of_isCoveringMap hq.isCoveringMap
  suffices hnc : ¬ CompactSpace V by
    obtain ⟨e⟩ := hplane.nonempty_homeomorph_complex hnc
    exact isBallExhausted_of_homeomorph_complex e
  intro
  obtain ⟨v, rfl⟩ := hq.surjective s
  let lift : FundamentalGroup S (q v) → ↥(q ⁻¹' {q v}) := fun γ =>
    hq.isCoveringMap.monodromy γ.toPath ⟨v, rfl⟩
  have hinj : Injective lift := fun γ δ hγδ => by
    -- loops with one lifted endpoint lift to homotopic paths
    let x₀ : ↥(q ⁻¹' {q v}) := ⟨v, rfl⟩
    have hmap : ∀ (w w' : ↥(q ⁻¹' {q v})) (a : Path.Homotopic.Quotient x₀.1 w.1)
        (b : Path.Homotopic.Quotient x₀.1 w'.1), w = w' →
        a.map ⟨q, hq.isCoveringMap.continuous⟩ ≍ b.map ⟨q, hq.isCoveringMap.continuous⟩ := by
      rintro w _ a b rfl
      rw [Subsingleton.elim a b]
    have key := hmap _ _ (hq.isCoveringMap.liftPathQuotient γ.toPath x₀)
      (hq.isCoveringMap.liftPathQuotient δ.toPath x₀) hγδ
    rw [hq.isCoveringMap.map_liftPathQuotient, hq.isCoveringMap.map_liftPathQuotient] at key
    exact eq_of_heq (((Path.Homotopic.Quotient.cast_heq _ _).symm.trans key).trans
      (Path.Homotopic.Quotient.cast_heq _ _))
  have : DiscreteTopology ↥(q ⁻¹' {q v}) := (hq.isCoveringMap (q v)).1
  have : CompactSpace ↥(q ⁻¹' {q v}) :=
    isCompact_iff_compactSpace.1 (isClosed_singleton.preimage hq.isCoveringMap.continuous).isCompact
  exact (Infinite.of_injective lift hinj).not_finite finite_of_compact_of_discrete

end Canon

end
