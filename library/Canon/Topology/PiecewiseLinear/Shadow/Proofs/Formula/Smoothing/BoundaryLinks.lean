/-
The link of a boundary vertex of an oriented 4-manifold as an oriented sphere of triangles.
-/
import Canon.Bridge.Proofs.PiecewiseLinear.GluingSpines.ManifoldComplex
import Canon.Bridge.Proofs.SimplicialComplex.SphereFan.BoundaryOrientation
import Canon.Bridge.Proofs.SimplicialComplex.SphereFan.OrientedSphere
import Canon.Manifold3.TopologicalHaken.Proofs.BoundaryTest.EdgeExact
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Cells.LocalLinks
import Canon.Topology.PiecewiseLinear.CombinatorialManifold.Singular
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# The links of the vertices of an oriented boundary

At a vertex `v` of the boundary of a combinatorial 4-manifold the link is a ball, since a sphere
has no free triangle, and the tetrahedra of the boundary at `v` are the cones over the boundary
sphere of the ball.  That sphere is coherently oriented by the orientation, apex first.

## Main definitions

* `Geometry.SimplicialComplex.fanTriangles`: the triangles opposite `v` in the boundary.
* `Geometry.SimplicialComplex.Orientation.fanPos`: their positive listings.

## Main results

* `Geometry.SimplicialComplex.Orientation.isOrientedSphere_fanTriangles`.
-/

noncomputable section

open Set Metric Topology Canon Canon.TriangleSurface

namespace Geometry.SimplicialComplex

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]

omit [DecidableEq E] in
/-- The boundary has finitely many faces. -/
theorem finite_boundary {W : SimplicialComplex ℝ E} (hW : W.faces.Finite) (n : ℕ) :
    (W.boundary n).faces.Finite :=
  hW.subset fun _ h => h.1

omit [DecidableEq E] in
/-- A face of the boundary of largest dimension is free. -/
theorem mem_boundary_iff_free {W : SimplicialComplex ℝ E} {n : ℕ} {u : Finset E}
    (hu : u.card = n) : u ∈ (W.boundary n).faces ↔
      u ∈ W.faces ∧ ∃! w, w ∈ W.faces ∧ u ⊆ w ∧ w.card = n + 1 := by
  refine ⟨fun ⟨h, t, ht, hut, htc, hfree⟩ => ?_, fun h => ⟨h.1, u, h.1, subset_rfl, hu, h.2⟩⟩
  obtain rfl := Finset.eq_of_subset_of_card_le hut (by omega)
  exact ⟨h, hfree⟩

/-- The triangles opposite `v` in the tetrahedra of the boundary at `v`. -/
def fanTriangles {W : SimplicialComplex ℝ E} (hW : W.faces.Finite) (v : E) : Finset (Finset E) :=
  ((topFaces (finite_boundary hW 4) 3).filter (v ∈ ·)).image (·.erase v)

/-- The triangles opposite `v` are those that span a boundary tetrahedron with it. -/
theorem mem_fanTriangles {W : SimplicialComplex ℝ E} (hW : W.faces.Finite) {v : E}
    {u : Finset E} : u ∈ fanTriangles hW v ↔
      v ∉ u ∧ u.card = 3 ∧ insert v u ∈ (W.boundary 4).faces := by
  simp only [fanTriangles, Finset.mem_image, Finset.mem_filter, mem_topFaces]
  constructor
  · rintro ⟨t, ⟨⟨ht, hc⟩, hv⟩, rfl⟩
    exact ⟨Finset.notMem_erase v t, by rw [Finset.card_erase_of_mem hv, hc],
      by rwa [Finset.insert_erase hv]⟩
  · rintro ⟨hv, hc, hu⟩
    exact ⟨_, ⟨⟨hu, by rw [Finset.card_insert_of_notMem hv, hc]⟩, Finset.mem_insert_self v u⟩,
      Finset.erase_insert hv⟩

variable [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
/-- The boundary triangles of a finite complex are its free triangles. -/
theorem mem_boundaryTriangles_iff_free {B : SimplicialComplex ℝ E} (hB : B.faces.Finite)
    {u : Finset E} : u ∈ boundaryTriangles (topFaces hB 3) ↔
      u.card = 3 ∧ ∃! w, w ∈ B.faces ∧ u ⊆ w ∧ w.card = 3 + 1 := by
  simp only [mem_boundaryTriangles, degree, Finset.card_eq_one,
    Finset.eq_singleton_iff_unique_mem, Finset.mem_filter, mem_topFaces, ExistsUnique]
  refine and_congr_right fun _ => exists_congr fun w => ⟨fun h => ?_, fun h => ?_⟩
  · exact ⟨⟨h.1.1.1, h.1.2, h.1.1.2⟩, fun y hy => h.2 y ⟨⟨hy.1, hy.2.2⟩, hy.2.1⟩⟩
  · exact ⟨⟨⟨h.1.1, h.1.2.2⟩, h.1.2.1⟩, fun y hy => h.2 y ⟨hy.1.1, hy.2, hy.1.2⟩⟩

/-- A combinatorial 3-sphere has no free triangle. -/
theorem space_boundary_eq_empty_of_isCombinatorialSphere {B : SimplicialComplex ℝ E}
    (hB : B.faces.Finite) (h : B.IsCombinatorialSphere 3) : (B.boundary 3).space = ∅ := by
  classical
  have hT := GluingSpines.isTopologicalManifoldWithBoundary_of_links
    (HandleCalculus.isCombinatorialManifoldWithBoundary_sphere_or_ball hB (.inl h))
  obtain ⟨f, hf⟩ := (HandleCalculus.isCombinatorialSphere_iff hB).1 h
  obtain ⟨q, hq⟩ := HandleCalculus.exists_bijOn_sphereModel 3
  have hg := hq.comp hf
  set g := q ∘ f
  -- onto the round sphere
  let N : (Fin 4 → ℝ) → EuclideanSpace ℝ (Fin 4) :=
    fun x => ‖WithLp.toLp 2 x‖⁻¹ • WithLp.toLp 2 x
  have hne : ∀ y : B.space, WithLp.toLp 2 (g y) ≠ (0 : EuclideanSpace ℝ (Fin 4)) := fun y h0 => by
    have h1 := mem_sphere_zero_iff_norm.1 (hg.bijOn.mapsTo y.2)
    rw [(WithLp.toLp_eq_zero 2).1 h0, norm_zero] at h1
    exact zero_ne_one h1
  let G : B.space → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := fun y => ⟨N (g y), by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 (hne y))]⟩
  have hG : Continuous G := by
    refine Continuous.subtype_mk ?_ _
    have hc : Continuous fun y : B.space => WithLp.toLp 2 (g y) :=
      (PiLp.continuous_toLp 2 _).comp
        (hg.isPiecewiseAffineOn.1.comp_continuous continuous_subtype_val fun y => y.2)
    exact (hc.norm.inv₀ fun y => norm_ne_zero_iff.2 (hne y)).smul hc
  have hinj : Function.Injective G := fun a b hab => by
    have hab' : N (g a) = N (g b) := congrArg Subtype.val hab
    set c := ‖WithLp.toLp 2 (g a)‖ * ‖WithLp.toLp 2 (g b)‖⁻¹
    have hab'' : g a = c • g b := WithLp.toLp_injective 2 (by
      simp only [N] at hab'
      rw [WithLp.toLp_smul, mul_smul, ← hab', smul_smul,
        mul_inv_cancel₀ (norm_ne_zero_iff.2 (hne a)), one_smul])
    have hc : 0 ≤ c := by positivity
    have h1 := congrArg norm hab''
    rw [norm_smul, mem_sphere_zero_iff_norm.1 (hg.bijOn.mapsTo a.2),
      mem_sphere_zero_iff_norm.1 (hg.bijOn.mapsTo b.2), mul_one, Real.norm_of_nonneg hc] at h1
    rw [← h1, one_smul] at hab''
    exact Subtype.ext (hg.bijOn.injOn a.2 b.2 hab'')
  have hsurj : Function.Surjective G := fun z => by
    have hz : (z : EuclideanSpace ℝ (Fin 4)) ≠ 0 := ne_zero_of_mem_unit_sphere z
    have hx : WithLp.ofLp (z : EuclideanSpace ℝ (Fin 4)) ≠ 0 := fun h0 =>
      hz ((WithLp.ofLp_eq_zero 2).1 h0)
    obtain ⟨y, hy, he⟩ := hg.bijOn.surjOn
      (show ‖WithLp.ofLp z.1‖⁻¹ • WithLp.ofLp z.1 ∈ sphere (0 : Fin 4 → ℝ) 1 by
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
          inv_mul_cancel₀ (norm_ne_zero_iff.2 hx)])
    refine ⟨⟨y, hy⟩, Subtype.ext ?_⟩
    show N (g y) = z.1
    simp only [N, he, WithLp.toLp_smul, WithLp.toLp_ofLp, norm_smul, norm_inv, norm_norm,
      norm_eq_of_mem_sphere z, mul_one, inv_inv, smul_smul,
      mul_inv_cancel₀ (norm_ne_zero_iff.2 hx), one_smul]
  have : CompactSpace B.space := isCompact_iff_compactSpace.1
    (hB.isCompact_biUnion fun s _ => s.finite_toSet.isCompact_convexHull (𝕜 := ℝ))
  let e : B.space ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective G ⟨hinj, hsurj⟩) hG
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨by simp⟩
  have hempty : manifoldBoundary 3 B.space = ∅ := by
    rw [← Set.image_eq_empty (f := e), image_manifoldBoundary e, manifoldBoundary,
      manifoldInterior_eq_univ_of_chartedSpace, compl_univ]
  refine eq_empty_of_forall_notMem fun x hx => ?_
  obtain ⟨s, hs, hxs⟩ := mem_space_iff.1 hx
  have hmem := (GluingSpines.mem_manifoldBoundary_iff_mem_space_boundary hB hT
    ⟨x, B.convexHull_subset_space hs.1 hxs⟩).2 hx
  rw [hempty] at hmem
  exact hmem

/-- The free triangles of a combinatorial ball form a connected closed surface on which every
cycle bounds, with at most two tetrahedra at a triangle. -/
theorem boundaryTriangles_ball_spec {B : SimplicialComplex ℝ E} (hB : B.faces.Finite)
    (h : B.IsCombinatorialBall 3) :
    let S := boundaryTriangles (topFaces hB 3)
    IsSurface S ∧ TriangleSurface.IsConnected S ∧ TriangleSurface.boundary S = ∅ ∧
      IsAcyclic S ∧ ∀ u : Finset E, u.card = 3 → degree (topFaces hB 3) u ≤ 2 := by
  intro S
  obtain ⟨hT, φ, hφ⟩ := GluingSpines.exists_homeomorph_ball h
  have hX := isPLManifoldSet_of_isTopologicalManifoldWithBoundary hB hT
  have : LocallyPathConnectedSpace (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    (convex_closedBall 0 1).locallyPathConnectedSpace
  have : LocallyPathConnectedSpace B.space := φ.isOpenEmbedding.locallyPathConnectedSpace
  have : ContractibleSpace (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    (convex_closedBall 0 1).contractibleSpace ⟨0, by simp⟩
  have : ContractibleSpace B.space := φ.contractibleSpace
  have hsc : ∀ x : B.space, SimplyConnectedSpace (connectedComponent x) := fun x => by
    have : SimplyConnectedSpace B.space := SimplyConnectedSpace.ofContractible _
    rw [PreconnectedSpace.connectedComponent_eq_univ]
    exact (Homeomorph.Set.univ B.space).toHomotopyEquiv.simplyConnectedSpace_iff.2 this
  obtain ⟨hS, hS0, hac⟩ := boundaryTriangles_topFaces_spec hB hX
    (NormalSurfaces.Haken.hasExactCocycles_of_simplyConnected hB hsc)
  refine ⟨hS, ?_, hS0, hac, (isThreeManifoldComplex_topFaces hB hX).degree_le⟩
  -- the boundary is a sphere
  have hsub : (B.boundary 3).space ⊆ B.space := fun x hx => by
    obtain ⟨s, hs, hxs⟩ := mem_space_iff.1 hx
    exact B.convexHull_subset_space hs.1 hxs
  have hmem : ∀ u, u ∈ S ↔ u.card = 3 ∧ u ∈ (B.boundary 3).faces := fun u => by
    rw [mem_boundaryTriangles_iff_free hB]
    refine and_congr_right fun hu => ?_
    rw [mem_boundary_iff_free hu]
    exact ⟨fun h => ⟨B.down_closed h.choose_spec.1.1 h.choose_spec.1.2.1
      (Finset.card_pos.1 (by omega)), h⟩, And.right⟩
  have hcover : ∀ x ∈ (B.boundary 3).space, ∃ u ∈ S, x ∈ convexHull ℝ (u : Set E) := fun x hx => by
    obtain ⟨s, ⟨-, u, hu, hsu, hu3, hfree⟩, hxs⟩ := mem_space_iff.1 hx
    exact ⟨u, (mem_boundaryTriangles_iff_free hB).2 ⟨hu3, hfree⟩,
      convexHull_mono (Finset.coe_subset.2 hsu) hxs⟩
  have hconn : IsPreconnected (B.boundary 3).space := by
    have : PreconnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
      Subtype.preconnectedSpace (isPreconnected_sphere
        (Module.one_lt_rank_of_one_lt_finrank (by simp)) 0 1)
    let j : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → E :=
      fun z => (φ.symm ⟨z, sphere_subset_closedBall z.2⟩ : B.space)
    have hj : Continuous j :=
      continuous_subtype_val.comp (φ.symm.continuous.comp (continuous_subtype_val.subtype_mk _))
    convert isPreconnected_range hj
    ext x
    constructor
    · intro hx
      refine ⟨⟨(φ ⟨x, hsub hx⟩).1, mem_sphere_zero_iff_norm.2 ((hφ _).2 hx)⟩, ?_⟩
      simp [j]
    · rintro ⟨z, rfl⟩
      exact (hφ _).1 (by simp)
  obtain ⟨u₀, hu₀⟩ : S.Nonempty := by
    obtain ⟨x, hx⟩ : (B.boundary 3).space.Nonempty := by
      obtain ⟨z, hz⟩ := (NormedSpace.sphere_nonempty (x := (0 : EuclideanSpace ℝ (Fin 3)))
        (r := 1)).2 zero_le_one
      exact ⟨_, (hφ (φ.symm ⟨z, sphere_subset_closedBall hz⟩)).1
        (by simpa using mem_sphere_zero_iff_norm.1 hz)⟩
    obtain ⟨u, hu, -⟩ := hcover x hx
    exact ⟨u, hu⟩
  set D := component S u₀
  have hD := hS.isSaturated_component u₀
  suffices hall : ∀ t ∈ S, t ∈ D by
    have : D = S := Finset.Subset.antisymm hD.1 hall
    exact this ▸ isConnected_component hu₀
  by_contra! hcon
  obtain ⟨t, ht, htD⟩ := hcon
  let U : Finset (Finset E) → Set E := fun X => ⋃ s ∈ X, convexHull ℝ (s : Set E)
  have hU : ∀ X, IsClosed (U X) := fun X =>
    isClosed_biUnion_finset fun s _ => s.finite_toSet.isClosed_convexHull ℝ
  have hin : ∀ s ∈ S, ∃ x ∈ convexHull ℝ (s : Set E), x ∈ (B.boundary 3).space := fun s hs => by
    obtain ⟨h3, hsB⟩ := (hmem s).1 hs
    obtain ⟨a, ha⟩ := Finset.card_pos.1 (show 0 < s.card by omega)
    exact ⟨a, subset_convexHull ℝ _ ha,
      (B.boundary 3).convexHull_subset_space hsB (subset_convexHull ℝ _ ha)⟩
  obtain ⟨x₁, hx₁, hx₁'⟩ := hin u₀ hu₀
  obtain ⟨x₂, hx₂, hx₂'⟩ := hin t ht
  obtain ⟨x, -, hxA, hxC⟩ := isPreconnected_closed_iff.1 hconn (U D) (U (S \ D)) (hU _) (hU _)
    (fun x hx => by
      obtain ⟨s, hs, hxs⟩ := hcover x hx
      by_cases hsD : s ∈ D
      · exact .inl (mem_biUnion hsD hxs)
      · exact .inr (mem_biUnion (Finset.mem_sdiff.2 ⟨hs, hsD⟩) hxs))
    ⟨x₁, hx₁', mem_biUnion (mem_component.2 ⟨hu₀, .refl⟩) hx₁⟩
    ⟨x₂, hx₂', mem_biUnion (Finset.mem_sdiff.2 ⟨ht, htD⟩) hx₂⟩
  obtain ⟨s, hs, hxs⟩ := mem_iUnion₂.1 hxA
  obtain ⟨r, hr, hxr⟩ := mem_iUnion₂.1 hxC
  obtain ⟨hrS, hrD⟩ := Finset.mem_sdiff.1 hr
  have hsB := ((hmem s).1 (hD.1 hs)).2
  have hrB := ((hmem r).1 hrS).2
  obtain ⟨a, has, har⟩ := convexHull_nonempty_iff.1
    ⟨x, (B.boundary 3).inter_subset_convexHull hsB hrB ⟨hxs, hxr⟩⟩
  exact hrD (hD.2 r hrS a har (TriangleSurface.mem_vertices.2 ⟨s, hs, has⟩))

end Geometry.SimplicialComplex

namespace Geometry.SimplicialComplex.Orientation

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  {W : SimplicialComplex ℝ E} (oW : W.Orientation 4)

/-- The positive listings opposite `v`: those that some apex completes to a positive one. -/
def fanPos (v a b c : E) : Prop :=
  ∃ w, oW.toFun ![w, v, a, b, c] = 1

/-- A positive tuple lists a simplex. -/
theorem isOrderedFace_of_eq_one {f : Fin 5 → E} (h : oW.toFun f = 1) : W.IsOrderedFace f :=
  by_contra fun hn => by
    rw [oW.toFun_eq_zero f hn] at h
    exact zero_ne_one h

/-- Exchanging two entries changes the sign. -/
theorem toFun_comp_swap (f : Fin 5 → E) {i j : Fin 5} (hij : i ≠ j) :
    oW.toFun (f ∘ Equiv.swap i j) = -oW.toFun f := by
  rw [oW.toFun_comp_perm, Equiv.Perm.sign_swap hij]
  simp

variable {v : E}

/-- Tuples through `v` list simplices exactly when they span tetrahedra of the link. -/
theorem isOrderedFace_iff (hW : W.faces.Finite) {a b c d : E} :
    W.IsOrderedFace ![a, v, b, c, d] ↔
      ({a, b, c, d} : Finset E) ∈ topFaces (HandleCalculus.finite_link hW {v}) 3 := by
  have himg : Finset.univ.image ![a, v, b, c, d] = insert v {a, b, c, d} := by
    ext x
    simp [Fin.exists_fin_succ, eq_comm]
    tauto
  rw [mem_topFaces]
  constructor
  · rintro ⟨hinj, hf⟩
    have hc := Finset.card_image_of_injective Finset.univ hinj
    rw [himg, Finset.card_univ, Fintype.card_fin] at hc
    rw [himg] at hf
    have h4 : ({a, b, c, d} : Finset E).card ≤ 4 := Finset.card_le_four
    have hv : v ∉ ({a, b, c, d} : Finset E) := fun hv => by
      rw [Finset.insert_eq_of_mem hv] at hc
      omega
    rw [Finset.card_insert_of_notMem hv] at hc
    exact ⟨⟨W.down_closed hf (Finset.subset_insert _ _) (Finset.insert_nonempty _ _),
      Finset.disjoint_singleton_left.2 hv, by rwa [← Finset.insert_eq]⟩, by omega⟩
  · rintro ⟨⟨-, hv, hf⟩, hc⟩
    rw [← Finset.insert_eq, ← himg] at hf
    refine ⟨fun i j hij => Finset.injOn_of_card_image_eq ?_ (Finset.mem_coe.2 (Finset.mem_univ i))
      (Finset.mem_coe.2 (Finset.mem_univ j)) hij, hf⟩
    rw [himg, Finset.card_insert_of_notMem (Finset.disjoint_singleton_left.1 hv), hc,
      Finset.card_univ, Fintype.card_fin]

variable [FiniteDimensional ℝ E]

/-- The triangles opposite a vertex of the boundary form an oriented sphere. -/
theorem isOrientedSphere_fanTriangles (hW : W.IsCombinatorialManifoldWithBoundary 4)
    (hv : {v} ∈ (W.boundary 4).faces) :
    IsOrientedSphere (fanTriangles hW.1 v) (oW.fanPos v) := by
  classical
  set B := W.link {v}
  have hBf : B.faces.Finite := HandleCalculus.finite_link hW.1 {v}
  set Q := topFaces hBf 3
  have hQmem : ∀ q : Finset E, q ∈ Q ↔ v ∉ q ∧ insert v q ∈ W.faces ∧ q.card = 4 := fun q => by
    rw [mem_topFaces]
    refine ⟨fun ⟨⟨_, h1, h2⟩, hc⟩ => ⟨Finset.disjoint_singleton_left.1 h1,
      by rwa [Finset.insert_eq], hc⟩, fun ⟨h1, h2, hc⟩ => ⟨⟨W.down_closed h2
        (Finset.subset_insert _ _) (Finset.card_pos.1 (by omega)),
        Finset.disjoint_singleton_left.2 h1, by rwa [← Finset.insert_eq]⟩, hc⟩⟩
  have hS : boundaryTriangles Q = fanTriangles hW.1 v := by
    ext u
    rw [mem_boundaryTriangles_iff_free hBf, mem_fanTriangles]
    constructor
    · rintro ⟨hu, w, ⟨hw, huw, hwc⟩, huniq⟩
      obtain ⟨hvw, hwW, -⟩ := (hQmem w).1 ((mem_topFaces hBf).2 ⟨hw, hwc⟩)
      have hvu : v ∉ u := fun h => hvw (huw h)
      refine ⟨hvu, hu, ?_⟩
      rw [mem_boundary_iff_free (by rw [Finset.card_insert_of_notMem hvu, hu])]
      refine ⟨W.down_closed hwW (Finset.insert_subset_insert v huw) (Finset.insert_nonempty _ _),
        insert v w, ⟨hwW, Finset.insert_subset_insert v huw,
          by rw [Finset.card_insert_of_notMem hvw, hwc]⟩, ?_⟩
      rintro y ⟨hy, hsub, hyc⟩
      have hvy : v ∈ y := hsub (Finset.mem_insert_self v u)
      have hye : y.erase v ∈ Q := (hQmem _).2 ⟨Finset.notMem_erase v y,
        by rwa [Finset.insert_erase hvy], by rw [Finset.card_erase_of_mem hvy, hyc]⟩
      rw [mem_topFaces] at hye
      rw [← huniq (y.erase v) ⟨hye.1, Finset.subset_erase.2
        ⟨(Finset.subset_insert _ _).trans hsub, hvu⟩, hye.2⟩, Finset.insert_erase hvy]
    · rintro ⟨hvu, hu, hmem⟩
      rw [mem_boundary_iff_free (by rw [Finset.card_insert_of_notMem hvu, hu])] at hmem
      obtain ⟨-, w, ⟨hw, huw, hwc⟩, huniq⟩ := hmem
      have hvw : v ∈ w := huw (Finset.mem_insert_self v u)
      have hwe : w.erase v ∈ Q := (hQmem _).2 ⟨Finset.notMem_erase v w,
        by rwa [Finset.insert_erase hvw], by rw [Finset.card_erase_of_mem hvw, hwc]⟩
      rw [mem_topFaces] at hwe
      refine ⟨hu, w.erase v, ⟨hwe.1, Finset.subset_erase.2
        ⟨(Finset.subset_insert _ _).trans huw, hvu⟩, hwe.2⟩, ?_⟩
      rintro y ⟨hy, hsub, hyc⟩
      obtain ⟨hvy, hyW, -⟩ := (hQmem y).1 ((mem_topFaces hBf).2 ⟨hy, hyc⟩)
      rw [← huniq (insert v y) ⟨hyW, Finset.insert_subset_insert v hsub,
        by rw [Finset.card_insert_of_notMem hvy, hyc]⟩, Finset.erase_insert hvy]
  obtain ⟨u₀, hu₀⟩ : (fanTriangles hW.1 v).Nonempty := by
    obtain ⟨-, t, ht, hvt, htc, hfree⟩ := hv
    refine ⟨t.erase v, (mem_fanTriangles hW.1).2 ⟨Finset.notMem_erase v t, ?_, ?_⟩⟩
    · rw [Finset.card_erase_of_mem (Finset.singleton_subset_iff.1 hvt), htc]
    · rw [Finset.insert_erase (Finset.singleton_subset_iff.1 hvt), mem_boundary_iff_free htc]
      exact ⟨ht, hfree⟩
  have hvW : v ∈ W.vertices := hv.1
  have hball : B.IsCombinatorialBall 3 := by
    refine ((hW.2 v hvW : B.IsCombinatorialSphere 3 ∨ B.IsCombinatorialBall 3)).resolve_left
      fun hsph => ?_
    rw [← hS] at hu₀
    obtain ⟨h3, hfree⟩ := (mem_boundaryTriangles_iff_free hBf).1 hu₀
    obtain ⟨w, ⟨hw, huw, -⟩, -⟩ := id hfree
    have hu' : u₀ ∈ B.faces := B.down_closed hw huw (Finset.card_pos.1 (by omega))
    have hmem := (mem_boundary_iff_free h3).2 ⟨hu', hfree⟩
    obtain ⟨a, ha⟩ := Finset.card_pos.1 (show 0 < u₀.card by omega)
    exact notMem_empty a ((space_boundary_eq_empty_of_isCombinatorialSphere hBf hsph).subset
      ((B.boundary 3).convexHull_subset_space hmem (subset_convexHull ℝ _ ha)))
  obtain ⟨h1, h2, h3, h4, h5⟩ := boundaryTriangles_ball_spec hBf hball
  have hP : IsTetrahedralOrientation Q fun w a b c => oW.toFun ![w, v, a, b, c] = 1 := by
    have hor : ∀ {a b c d}, ({a, b, c, d} : Finset E) ∈ Q →
        oW.toFun ![a, v, b, c, d] = 1 ∨ oW.toFun ![a, v, b, c, d] = -1 :=
      fun h => oW.toFun_eq_one_or _ ((isOrderedFace_iff hW.1).2 h)
    have hflip : ∀ {a b c d} (g : Fin 5 → E) (i j : Fin 5), i ≠ j →
        ({a, b, c, d} : Finset E) ∈ Q → g = ![a, v, b, c, d] ∘ Equiv.swap i j →
        (oW.toFun g = 1 ↔ ¬ oW.toFun ![a, v, b, c, d] = 1) := by
      intro a b c d g i j hij h hg
      rw [hg, oW.toFun_comp_swap _ hij]
      rcases hor h with e | e <;> simp [e]
    refine ⟨fun a b c d h => hflip _ 0 2 (by decide) h ?_, fun a b c d h => hflip _ 2 3 (by decide)
      h ?_, fun a b c d h => hflip _ 3 4 (by decide) h ?_, fun a b c d d' h h' hne => ?_⟩
    iterate 3 funext i; fin_cases i <;> simp [Equiv.swap_apply_def]
    let π : Equiv.Perm (Fin 5) := finRotate 5
    have key : ∀ d, oW.toFun ![a, v, b, c, d] =
        (Equiv.Perm.sign π : ℤ) * oW.toFun (Fin.cons d ![a, v, b, c]) := fun d => by
      rw [← oW.toFun_comp_perm]
      congr 1
      funext i
      fin_cases i <;> simp [π]
    have hof : ∀ {d}, ({a, b, c, d} : Finset E) ∈ Q →
        W.IsOrderedFace (Fin.cons d ![a, v, b, c] : Fin 5 → E) := by
      intro d hd
      by_contra hn
      have h0 := key d
      rw [oW.toFun_eq_zero _ hn, mul_zero] at h0
      rcases hor hd with e | e <;> omega
    have hg : Finset.univ.image ![a, v, b, c] ∈ W.faces := by
      refine W.down_closed ((isOrderedFace_iff hW.1).2 h).2 (fun x hx => ?_)
        (Finset.univ_nonempty.image _)
      simp [Fin.exists_fin_succ] at hx ⊢
      tauto
    have := oW.opposite d d' ![a, v, b, c] hne hg (hof h) (hof h')
    have hk := key d
    rw [this, mul_neg, ← key d'] at hk
    rcases hor h' with e | e <;> rw [e] at hk <;> simp [hk, e]
  have hpos : oW.fanPos v = fun a b c =>
      ∃ w, ({w, a, b, c} : Finset E) ∈ Q ∧ oW.toFun ![w, v, a, b, c] = 1 := by
    funext a b c
    exact propext ⟨fun ⟨w, hw⟩ =>
      ⟨w, (isOrderedFace_iff hW.1).1 (oW.isOrderedFace_of_eq_one hw), hw⟩,
      fun ⟨w, _, hw⟩ => ⟨w, hw⟩⟩
  have hcoh := isCoherent_apexFirst hP (fun q hq => ((hQmem q).1 hq).2.2) h5 h1
    fun u => mem_boundaryTriangles
  rw [← hpos] at hcoh
  exact hS ▸ ⟨h1, h2, h3, h4, hcoh⟩

end Geometry.SimplicialComplex.Orientation
