import Canon.Ptolemy.ToManifold
import Canon.Lemmas.FurtherTheory.Ptolemy.TruncatedManifold
import Canon.Lemmas.StatementNotions.Ptolemy.ExcludedPoints
import Canon.Models.DoubledTetrahedron
import Canon.Models.TruncatedDoubleAllCorners
import Canon.Topology.Triangulation.OrderedGluing.Sanity

/-!
# Tests for the complement of the vertices as the interior of the manifold

The map is the only lift of the homeomorphism into the interior, and bijective on classes of paths;
it is natural in the triangulation, and an exchange of two tetrahedra changes it.
The tetrahedra less their corners, glued along their faces, are homeomorphic to the interior by the
map, which is the definition of an ideal triangulation.  Truncating the tetrahedra gives the
manifold back: without the truncation triangles they make the interior by the map, with them they
have the homotopy type of the manifold, and where the manifold is given as glued from them, as the
doubled truncated tetrahedron is, the map is that gluing off the boundary.  The two tetrahedra that
triangulate the 3-sphere are no example: their vertices are no cone points.

If cone points or vertices lie anywhere, the map off all of them lifts the homeomorphism, as for the
doubled truncated tetrahedron turned by the antipodal map of the 3-sphere.
-/

noncomputable section

namespace TetrahedralGluing.Sanity

open Set
open scoped Manifold

universe u v

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M] {τ : Type v}
  (g : TetrahedralGluing τ) (h : g.space ≃ₜ BoundaryCollapse M)

/-- Off the vertices and the points over cone points, wherever those lie, the map lifts the
homeomorphism. -/
theorem mk_excludedPoints_map (z : ↥(g.excludedPoints h)ᶜ) :
    (Quot.mk _ (g.excludedMap h z) : BoundaryCollapse M) = h z.1 :=
  congrArg Subtype.val ((BoundaryCollapse.interiorHomeo _).apply_symm_apply _)

/-- A lift into the interior can be defined only off a set over all cone points. -/
theorem subset_of_lift {E : Set g.space} (f : ↥(Eᶜ) → M)
    (hf : ∀ z, f z ∉ (𝓡∂ 3).boundary M ∧ (Quot.mk _ (f z) : BoundaryCollapse M) = h z.1) :
    BoundaryCollapse.conePoints M ⊆ h '' E := fun c hc => by
  refine ⟨h.symm c, by_contra fun hE => (hf ⟨_, hE⟩).1 ?_, h.apply_symm_apply c⟩
  exact BoundaryCollapse.preimage_conePoints.subset
    (show Quot.mk _ (f ⟨h.symm c, hE⟩) ∈ BoundaryCollapse.conePoints M by
      rwa [(hf ⟨_, hE⟩).2, h.apply_symm_apply])

/-- No point off the excluded ones goes to the boundary. -/
theorem excludedPoints_map_notMem_boundary (z : ↥(g.excludedPoints h)ᶜ) :
    g.excludedMap h z ∉ (𝓡∂ 3).boundary M := fun hb =>
  z.2 (Or.inr ⟨_, hb, mk_excludedPoints_map g h z⟩)

/-- Off the vertices and the points over cone points, wherever those lie, the map reaches exactly
the interior points that lie over no vertex. -/
theorem range_excludedPoints_map :
    range (g.excludedMap h) =
      {x | x ∉ (𝓡∂ 3).boundary M ∧ h.symm (Quot.mk _ x) ∉ g.idealVertices} := by
  ext x
  refine ⟨?_, fun hx => ?_⟩
  · rintro ⟨z, rfl⟩
    refine ⟨excludedPoints_map_notMem_boundary g h z, ?_⟩
    rw [mk_excludedPoints_map, h.symm_apply_apply]
    exact fun hv => z.2 (Or.inl hv)
  · have hv : h.symm (Quot.mk _ x) ∉ g.excludedPoints h := by
      rintro (hv | hv)
      · exact hx.2 hv
      · refine hx.1 (BoundaryCollapse.preimage_conePoints.subset ?_)
        show Quot.mk _ x ∈ BoundaryCollapse.conePoints M
        rwa [mem_preimage, h.apply_symm_apply] at hv
    refine ⟨⟨_, hv⟩, ?_⟩
    have e := congrArg BoundaryCollapse.interiorLift
      ((mk_excludedPoints_map g h ⟨_, hv⟩).trans (h.apply_symm_apply _))
    rw [BoundaryCollapse.interiorLift_mk hx.1,
      BoundaryCollapse.interiorLift_mk (excludedPoints_map_notMem_boundary g h _)] at e
    exact Option.some_inj.1 e

section Vertices

include h in
/-- There is a point to map unless the manifold is empty. -/
theorem nonempty_domain [Nonempty M] : Nonempty ↥(g.idealVerticesᶜ) := by
  obtain ⟨⟨t, -⟩, -⟩ := Quot.exists_rep (h.symm (Quot.mk _ (Classical.arbitrary M)))
  exact ⟨⟨Quot.mk _ ⟨t, ⟨fun _ => 1 / 4, fun _ => by norm_num, by norm_num⟩⟩,
    not_mem_idealVertices g fun _ => show (1 : ℝ) / 4 ≠ 1 by norm_num⟩⟩

variable [T2Space M] [CompactSpace M] (hv : h '' g.idealVertices = BoundaryCollapse.conePoints M)

/-- The image in the collapsed manifold is the image under the homeomorphism. -/
theorem mk_toManifold (z : ↥(g.idealVerticesᶜ)) :
    (Quot.mk _ ((g.toManifold h hv).1 z) : BoundaryCollapse M) = h z.1 :=
  g.mk_complementMap h hv.ge z

/-- The values are exactly the points off the boundary. -/
theorem range_toManifold : range (g.toManifold h hv).1 = ((𝓡∂ 3).boundary M)ᶜ :=
  (g.toManifold h hv).2.2.trans (𝓡∂ 3).compl_boundary.symm

/-- It is the only lift of the homeomorphism into the interior. -/
theorem eq_toManifold_of_lift (z : ↥(g.idealVerticesᶜ)) {x : M} (hx : x ∉ (𝓡∂ 3).boundary M)
    (he : (Quot.mk _ x : BoundaryCollapse M) = h z.1) : x = (g.toManifold h hv).1 z := by
  have e := congrArg BoundaryCollapse.interiorLift (he.trans (mk_toManifold g h hv z).symm)
  rw [BoundaryCollapse.interiorLift_mk hx, BoundaryCollapse.interiorLift_mk
    ((range_toManifold g h hv).subset (mem_range_self z))] at e
  exact Option.some_inj.1 e

/-- The glued space less its vertices is homeomorphic to the interior of the manifold by the map,
with the collapse, read back by `h`, as inverse. -/
theorem exists_homeomorph_interior :
    ∃ e : ↥(g.idealVerticesᶜ) ≃ₜ ↥((𝓡∂ 3).boundary M)ᶜ,
      (∀ z, (e z : M) = (g.toManifold h hv).1 z) ∧
        ∀ x, h (e.symm x).1 = (Quot.mk _ x.1 : BoundaryCollapse M) := by
  let e := (g.toManifold h hv).2.1.toIsEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr (range_toManifold g h hv))
  have he : ∀ z, (e z : M) = (g.toManifold h hv).1 z := fun z => rfl
  exact ⟨e, he, fun x => by
    rw [← mk_toManifold g h hv (e.symm x), ← he, e.apply_symm_apply]⟩

/-- The definition of an ideal triangulation comes back: the tetrahedra less their corners, with
their faces identified by the pairings, make a space homeomorphic to the interior of the manifold by
the map. -/
theorem exists_homeomorph_quotient :
    ∃ e : Quot (fun x y : IdealPoint τ => g.Glued x.1 y.1) ≃ₜ ↥((𝓡∂ 3).boundary M)ᶜ,
      ∀ x, (e (Quot.mk _ x) : M) = (g.toManifold h hv).1 (g.idealMk x) := by
  let f : Quot (fun x y : IdealPoint τ => g.Glued x.1 y.1) → ↥(g.idealVerticesᶜ) :=
    Quot.lift g.idealMk fun _ _ hxy => Subtype.ext (Quot.sound hxy)
  have hq : Topology.IsQuotientMap f := .of_comp continuous_quot_mk
    (continuous_quot_lift _ g.continuous_idealMk) g.isQuotientMap_idealMk
  have hinj : Function.Injective f := by
    rintro ⟨x⟩ ⟨y⟩ hxy
    exact g.idealMk_induction (R := fun x y => (Quot.mk _ x : Quot _) = Quot.mk _ y)
      (fun _ => rfl) (fun _ _ => .symm) (fun _ _ _ => .trans) (fun _ _ hz => Quot.sound hz) hxy
  obtain ⟨e, he, -⟩ := exists_homeomorph_interior g h hv
  exact ⟨((isHomeomorph_iff_isQuotientMap_injective.2 ⟨hq, hinj⟩).homeomorph f).trans e,
    fun x => he _⟩

/-- Thurston's ideal triangulations come back: the tetrahedra, with their vertices deleted, are by
the map an ideal triangulation of the open submanifold of all interior points. -/
theorem exists_idealTetrahedralDecomposition {n : ℕ} (g : TetrahedralGluing (Fin n))
    (h : g.space ≃ₜ BoundaryCollapse M)
    (hv : h '' g.idealVertices = BoundaryCollapse.conePoints M) :
    ∃ (U : TopologicalSpace.Opens M) (e : ↥(g.idealVerticesᶜ) ≃ₜ U),
      (U : Set M) = ((𝓡∂ 3).boundary M)ᶜ ∧
      ∀ z, ((IdealTetrahedralDecomposition.mk n g e).homeo z : M) = (g.toManifold h hv).1 z :=
  ⟨⟨_, (g.toManifold h hv).2.1.isOpen_range⟩,
    (g.toManifold h hv).2.1.toIsEmbedding.toHomeomorph, range_toManifold g h hv,
    fun _ => rfl⟩

/-- Deleting the vertices does not change the fundamental group: two paths off the vertices are
homotopic exactly when their images are, and every class of paths of the manifold between values
comes from one off the vertices. -/
theorem bijective_map_toManifold [Finite τ] [PathConnectedSpace M] (p q : ↥(g.idealVerticesᶜ)) :
    Function.Bijective fun η : Path.Homotopic.Quotient p q => η.map (g.toManifold h hv).1 :=
  g.bijective_quotientMap_complementMap h hv.ge p q

/-- The truncated tetrahedra, as a part of the whole ones, have the homotopy type of the manifold by
this map. -/
theorem exists_homotopyEquiv_truncated [Finite τ] :
    ∃ e : ContinuousMap.HomotopyEquiv ↥(FurtherTheory.truncatedPart g) M,
      ∀ z, e z = (g.toManifold h hv).1 z.1 := by
  obtain ⟨e, he⟩ := FurtherTheory.exists_homotopyEquiv_truncatedPart g h hv
  exact ⟨e, fun z => (DFunLike.congr_fun he z :)⟩

end Vertices

/-- The source's case: for a closed 3-cycle `K` and a homeomorphism of it with a compact oriented
manifold with each boundary component collapsed, the vertices going to the cone points, the
truncated tetrahedra glued together have the homotopy type of the manifold by this map, so `M(K)`
is `M` to that extent. -/
theorem closedCycle_homotopyEquiv {N : Type u} [TopologicalSpace N] [T2Space N] [CompactSpace N]
    [ChartedSpace (EuclideanHalfSpace 3) N] [IsManifold (𝓡∂ 3) 1 N]
    (_o : Manifold.Orientation (𝓡∂ 3) N) (K : OrderedGluing) :
    let g := OrderedGluingSanity.toTetrahedralGluing K
    ∀ (h : g.space ≃ₜ BoundaryCollapse N)
      (hv : h '' g.idealVertices = BoundaryCollapse.conePoints N),
    let G : TruncatedTetrahedralGluing :=
      ⟨Fin K.numTet, inferInstance, g, fun _ _ => True, fun _ _ _ => Iff.rfl⟩
    ∃ e : ContinuousMap.HomotopyEquiv G.Glued N,
      ∀ (p : G.Pieces) (hp : Quot.mk g.Glued ⟨p.1, ⟨p.2.1, p.2.2.1⟩⟩ ∈ g.idealVerticesᶜ),
        e (Quot.mk _ p) = (g.toManifold h hv).1 ⟨_, hp⟩ := by
  intro g h hv G
  obtain ⟨e, he⟩ := exists_homotopyEquiv_truncated g h hv
  obtain ⟨f, hf⟩ := FurtherTheory.exists_homeomorph_glued g
  refine ⟨f.toHomotopyEquiv.trans e, fun p hp => (he (f (Quot.mk _ p))).trans ?_⟩
  exact congrArg _ (Subtype.ext (hf p))

section Truncation

variable {σ : Type} [Finite σ] (k : TetrahedralGluing σ)

/-- The tetrahedra of a gluing, all corners to be truncated. -/
abbrev truncatedGluing : TruncatedTetrahedralGluing :=
  ⟨σ, inferInstance, k, fun _ _ => True, fun _ _ _ => Iff.rfl⟩

/-- The glued truncated tetrahedra are those of ideal triangulations. -/
theorem truncatedSpace_eq : k.truncatedSpace = (truncatedGluing k).Glued :=
  rfl

/-- The collapse of the truncation triangles is continuous. -/
theorem continuous_collapseTriangles : Continuous k.collapseTriangles :=
  FurtherTheory.continuous_slideGlued (truncatedGluing k) (fun _ _ => trivial) (by norm_num) le_rfl

/-- It is onto the glued whole tetrahedra. -/
theorem surjective_collapseTriangles : Function.Surjective k.collapseTriangles :=
  FurtherTheory.slideGlued_surjective (truncatedGluing k) fun _ _ => trivial

/-- It takes exactly the truncation triangles to the vertices. -/
theorem collapseTriangles_mem_idealVertices_iff (p : (truncatedGluing k).Pieces) :
    k.collapseTriangles (Quot.mk _ p) ∈ k.idealVertices ↔ ∃ i, p.2.1 i = 2 / 3 :=
  (FurtherTheory.slideGlued_one_mem_iff (truncatedGluing k) (fun _ _ => trivial) p).trans
    (exists_congr fun _ => ⟨And.right, .intro trivial⟩)

/-- Off the truncation triangles nothing is collapsed. -/
theorem injOn_collapseTriangles :
    InjOn k.collapseTriangles (k.collapseTriangles ⁻¹' k.idealVerticesᶜ) := by
  let G := truncatedGluing k
  have hG : ∀ a i, G.truncated a i := fun _ _ => trivial
  let up : ∀ p : G.Pieces, k.collapseTriangles (Quot.mk _ p) ∉ k.idealVertices → IdealPoint σ :=
    fun p hp => ⟨⟨p.1, _, FurtherTheory.slide_piece_mem G hG p (r := 1) (by norm_num) le_rfl⟩,
      fun i hi => hp ((collapseTriangles_mem_idealVertices_iff k p).2
        ⟨i, (FurtherTheory.slide_one_eq_one_iff G hG p i).1 hi⟩)⟩
  have hup : ∀ p hp, FurtherTheory.shrink G (up p hp) = p := fun p hp =>
    Sigma.ext rfl (heq_of_eq (Subtype.ext (FurtherTheory.slide_slide p.2.2.1
      (FurtherTheory.piece_ne_one G hG p) (by norm_num) (by norm_num)
      (FurtherTheory.slide_piece_mem G hG p (by norm_num) le_rfl) (up p hp).2)))
  intro x hx y hy e
  obtain ⟨p, rfl⟩ := Quot.exists_rep x
  obtain ⟨q, rfl⟩ := Quot.exists_rep y
  rw [← hup p hx, ← hup q hy]
  exact k.idealMk_induction (R := fun z w => (Quot.mk _ (FurtherTheory.shrink G z) : G.Glued) =
    Quot.mk _ (FurtherTheory.shrink G w)) (fun _ => rfl) (fun _ _ => .symm) (fun _ _ _ => .trans)
    (fun z w ⟨a, ha, ht, hc⟩ => Quot.sound ⟨a, FurtherTheory.slide_eq_zero ha _, ht, fun c =>
      (FurtherTheory.slide_comp _ _ _ c).symm.trans
        (congrFun (congrArg (FurtherTheory.slide _) (funext hc)) c)⟩) (Subtype.ext e)

/-- The source's choice `M = M(K)`: let a manifold be the space glued from the truncated
tetrahedra, the truncation triangles making its boundary.  Then collapsing them makes the space
glued from the whole tetrahedra the manifold with each boundary component collapsed, the vertices
being the cone points, and off the truncation triangles the map is the identification of the glued
truncated tetrahedra with the manifold. -/
theorem exists_toManifold_collapseTriangles_eq [T2Space M] [CompactSpace M]
    (φ : k.truncatedSpace ≃ₜ M)
    (hφ : (φ ∘ Quot.mk _) '' (truncatedGluing k).truncationTriangles = (𝓡∂ 3).boundary M) :
    ∃ (h : k.space ≃ₜ BoundaryCollapse M)
      (hv : h '' k.idealVertices = BoundaryCollapse.conePoints M),
      (∀ p, (Quot.mk _ (φ p) : BoundaryCollapse M) = h (k.collapseTriangles p)) ∧
      ∀ p hp, (k.toManifold h hv).1 ⟨k.collapseTriangles p, hp⟩ = φ p := by
  let T : PartiallyIdealTriangulation M := ⟨truncatedGluing k, φ, hφ⟩
  have hT : ∀ a i, T.gluing.truncated a i := fun _ _ => trivial
  let e := (FurtherTheory.isHomeomorph_collapseMap T hT).homeomorph
  have hv : e.symm '' k.idealVertices = BoundaryCollapse.conePoints M := by
    rw [e.symm.image_eq_preimage_symm]
    ext c
    obtain ⟨x, rfl⟩ := Quot.exists_rep c
    exact (FurtherTheory.collapseMap_mk_mem_iff T hT x).trans
      ⟨fun hx => ⟨x, hx, rfl⟩, fun hx => BoundaryCollapse.preimage_conePoints.subset hx⟩
  have he : ∀ p, (Quot.mk _ (φ p) : BoundaryCollapse M) = e.symm (k.collapseTriangles p) :=
    fun p => e.eq_symm_apply.2 (congrArg k.collapseTriangles (φ.symm_apply_apply p))
  exact ⟨e.symm, hv, he, k.complementMap_collapseTriangles e.symm hv.ge φ he⟩

end Truncation

/-- The truncated tetrahedra as part of the whole ones: let a manifold be glued from tetrahedra
truncated at all corners, the truncation triangles making its boundary.  Then the space glued from
the whole tetrahedra is the manifold with each boundary component collapsed, the vertices being the
cone points, and on the truncated tetrahedra the map off the vertices is isotopic to the gluing of
the manifold from them. -/
theorem exists_isotopy_truncated [T2Space M] [CompactSpace M] (T : PartiallyIdealTriangulation M)
    (hT : ∀ a k, T.gluing.truncated a k) :
    let g := T.gluing.toTetrahedralGluing
    ∃ (h : g.space ≃ₜ BoundaryCollapse M)
      (hv : h '' g.idealVertices = BoundaryCollapse.conePoints M)
      (H : C(T.gluing.Glued × unitInterval, M)), (∀ p, H (p, 0) = T.homeo p) ∧
      (∀ s, Function.Injective fun p => H (p, s)) ∧
      ∀ (p : T.gluing.Pieces) (hp : Quot.mk g.Glued ⟨p.1, ⟨p.2.1, p.2.2.1⟩⟩ ∈ g.idealVerticesᶜ),
        H (Quot.mk _ p, 1) = (g.toManifold h hv).1 ⟨_, hp⟩ :=
  FurtherTheory.exists_isotopy_complementMap T hT

/-- The doubled truncated tetrahedron is such a manifold: it is glued from its two truncated
tetrahedra. -/
def truncatedDoubleGluing : PartiallyIdealTriangulation TruncatedDoubleFour.Manifold where
  gluing := ⟨Fin 2, inferInstance, Canon.Models.DoubledTetrahedron.doubleGluing, fun _ _ => True,
    fun _ _ _ => Iff.rfl⟩
  homeo :=
    { toFun := Quot.map (fun p => ⟨p.1, p.2.1, p.2.2.1, fun k => p.2.2.2 k trivial⟩)
        fun p q ⟨j, hj, ht, hc⟩ => ⟨(funext hc).symm, fun e => by
          have := ht.trans e.symm
          revert this
          exact (by decide : ∀ t : Fin 2, t.rev ≠ t) p.1, j, hj⟩
      invFun := Quot.map (fun p => ⟨p.1, p.2.1, p.2.2.1, fun k _ => p.2.2.2 k⟩)
        fun p q ⟨hc, ht, j, hj⟩ => ⟨j, hj, (by decide : ∀ t u : Fin 2, t ≠ u → t.rev = u) _ _ ht,
          fun k => (congrFun hc k).symm⟩
      left_inv := fun x => Quot.inductionOn x fun _ => rfl
      right_inv := fun x => Quot.inductionOn x fun _ => rfl
      continuous_toFun := continuous_quot_lift _ (continuous_quot_mk.comp (continuous_sigma
        fun _ => continuous_sigmaMk.comp (continuous_subtype_val.subtype_mk _)))
      continuous_invFun :=
        let f : TruncatedDoubleFour.Trunc → truncatedTetrahedron fun _ => True :=
          fun x => ⟨x.1, x.2.1, fun k _ => x.2.2 k⟩
        have hf : Continuous f := Topology.IsInducing.subtypeVal.continuous_iff.2
          (show Continuous (Subtype.val ∘ f) from continuous_subtype_val)
        continuous_quot_lift _ (continuous_quot_mk.comp
          (continuous_sigma fun _ => continuous_sigmaMk.comp hf)) }
  image_truncationTriangles := by
    rw [TruncatedDoubleFour.boundary_eq]
    ext m
    constructor
    · rintro ⟨p, ⟨k, -, hk⟩, rfl⟩
      exact ⟨k, hk⟩
    · rintro ⟨k, hk⟩
      obtain ⟨p, rfl⟩ := TruncatedDoubleFour.mk_surjective m
      exact ⟨⟨p.1, p.2.1, p.2.2.1, fun k _ => p.2.2.2 k⟩, ⟨k, trivial, hk⟩, rfl⟩

/-- Off its boundary the map is this gluing. -/
theorem exists_toManifold_truncatedDouble :
    let g := Canon.Models.DoubledTetrahedron.doubleGluing
    ∃ (h : g.space ≃ₜ BoundaryCollapse TruncatedDoubleFour.Manifold)
      (hv : h '' g.idealVertices = BoundaryCollapse.conePoints TruncatedDoubleFour.Manifold),
      ∀ p hp, (g.toManifold h hv).1 ⟨g.collapseTriangles p, hp⟩ = truncatedDoubleGluing.homeo p :=
  let ⟨h, hv, _, H⟩ := exists_toManifold_collapseTriangles_eq
    Canon.Models.DoubledTetrahedron.doubleGluing truncatedDoubleGluing.homeo
    truncatedDoubleGluing.image_truncationTriangles
  ⟨h, hv, H⟩

/-- All its corners are truncated. -/
theorem truncatedDoubleGluing_truncated (a k) : truncatedDoubleGluing.gluing.truncated a k :=
  trivial

/-- The doubled truncated tetrahedron glued from its two truncated tetrahedra has, by the map off
the vertices, the homotopy type of the manifold. -/
theorem truncatedDouble_homotopyEquiv :
    let T := TruncatedDoubleFour.triangulation
    let G : TruncatedTetrahedralGluing :=
      ⟨Fin 2, inferInstance, T.gluing, fun _ _ => True, fun _ _ _ => Iff.rfl⟩
    ∃ e : ContinuousMap.HomotopyEquiv G.Glued TruncatedDoubleFour.Manifold,
      ∀ (p : G.Pieces)
        (hp : Quot.mk T.gluing.Glued ⟨p.1, ⟨p.2.1, p.2.2.1⟩⟩ ∈ T.gluing.idealVerticesᶜ),
        e (Quot.mk _ p) = (T.gluing.toManifold T.homeo T.image_vertices).1 ⟨_, hp⟩ := by
  intro T G
  obtain ⟨e, he⟩ := exists_homotopyEquiv_truncated T.gluing T.homeo T.image_vertices
  obtain ⟨f, hf⟩ := FurtherTheory.exists_homeomorph_glued T.gluing
  refine ⟨f.toHomotopyEquiv.trans e, fun p hp => (he (f (Quot.mk _ p))).trans ?_⟩
  exact congrArg _ (Subtype.ext (hf p))

/-- In a compact 3-manifold with non-empty boundary, the doubled truncated tetrahedron, the values
on its two ideal tetrahedra fill the interior, and the collapse takes them back to the
triangulation. -/
theorem exists_fills_interior :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : ChartedSpace (EuclideanHalfSpace 3) X)
      (_ : T2Space X) (_ : CompactSpace X) (g : TetrahedralGluing (Fin 2))
      (h : g.space ≃ₜ BoundaryCollapse X)
      (hv : h '' g.idealVertices = BoundaryCollapse.conePoints X),
      ((𝓡∂ 3).boundary X).Nonempty ∧ range (g.toManifold h hv).1 = ((𝓡∂ 3).boundary X)ᶜ ∧
      ∀ z, (Quot.mk _ ((g.toManifold h hv).1 z) : BoundaryCollapse X) = h z.1 := by
  let T := TruncatedDoubleFour.triangulation
  have hv : T.homeo '' T.gluing.idealVertices =
    BoundaryCollapse.conePoints TruncatedDoubleFour.Manifold := T.image_vertices
  obtain ⟨_, x, hx, -⟩ : (BoundaryCollapse.conePoints TruncatedDoubleFour.Manifold).Nonempty :=
    hv ▸ ⟨_, _, ⟨((0 : Fin 2), (0 : Fin 4)), rfl⟩, rfl⟩
  exact ⟨_, _, _, inferInstance, inferInstance, T.gluing, T.homeo, hv, ⟨x, hx⟩,
    range_toManifold _ _ hv, mk_toManifold _ _ hv⟩

/-- In the doubled truncated tetrahedron only the vertices are left out. -/
theorem truncatedDouble_excludedPoints :
    TruncatedDoubleFour.triangulation.gluing.excludedPoints
      TruncatedDoubleFour.triangulation.homeo =
        TruncatedDoubleFour.triangulation.gluing.idealVertices :=
  excludedPoints_eq_idealVertices _ _ TruncatedDoubleFour.triangulation.image_vertices.ge

section Sphere

open Metric
open scoped Canon.Models.DoubledTetrahedron
open Canon.Models.DoubledTetrahedron (doubleGluing kHomeoSphere)

/-- The unit sphere of the 4-dimensional Euclidean space. -/
abbrev S3 := (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)

/-- The 3-sphere, charted into the open half-space, has no boundary. -/
theorem boundary_sphere : (𝓡∂ 3).boundary S3 = ∅ := by
  refine eq_empty_of_forall_notMem fun x hx => ?_
  refine ((𝓡∂ 3).compl_interior (M := S3)).symm.subset hx ?_
  show extChartAt (𝓡∂ 3) x x ∈ interior (range (𝓡∂ 3))
  rw [interior_range_modelWithCornersEuclideanHalfSpace]
  exact Real.exp_pos _

/-- The 3-sphere is its own collapse. -/
def collapseSphere : S3 ≃ₜ BoundaryCollapse S3 where
  toFun := Quot.mk _
  invFun := Quot.lift id fun x y h => absurd h.1 (by simp [boundary_sphere])
  left_inv := fun _ => rfl
  right_inv := fun q => Quot.inductionOn q fun _ => rfl
  continuous_toFun := continuous_quot_mk
  continuous_invFun := continuous_quot_lift _ continuous_id

/-- The two tetrahedra glued along all their faces triangulate the 3-sphere, but this is no
triangulation of a collapsed manifold by ideal tetrahedra: the vertices are no cone points. -/
theorem exists_vertices_ne_conePoints :
    ∃ h : doubleGluing.space ≃ₜ BoundaryCollapse S3,
      h '' doubleGluing.idealVertices ≠ BoundaryCollapse.conePoints S3 := by
  refine ⟨kHomeoSphere.trans collapseSphere, fun e => ?_⟩
  have hempty : BoundaryCollapse.conePoints S3 = ∅ := image_eq_empty.2 boundary_sphere
  exact (e.trans hempty).subset ⟨_, ⟨((0 : Fin 2), (0 : Fin 4)), rfl⟩, rfl⟩

/-- There too the map off the vertices and the cone points lifts the homeomorphism, and points are
left out although there is no cone point. -/
theorem exists_excluded_without_conePoints :
    ∃ h : doubleGluing.space ≃ₜ BoundaryCollapse S3,
      BoundaryCollapse.conePoints S3 = ∅ ∧ (doubleGluing.excludedPoints h).Nonempty ∧
      ∀ z, (Quot.mk _ (doubleGluing.excludedMap h z) : BoundaryCollapse S3) = h z.1 :=
  ⟨kHomeoSphere.trans collapseSphere, image_eq_empty.2 boundary_sphere,
    ⟨_, Or.inl ⟨((0 : Fin 2), (0 : Fin 4)), rfl⟩⟩, fun z => mk_excludedPoints_map _ _ z⟩

end Sphere

open scoped Canon.Models.DoubledTetrahedron in
open Metric Canon.Models.DoubledTetrahedron in
/-- Cone points off the vertices: the four boundary spheres of the doubled truncated tetrahedron,
collapsed, can be carried to four points of the glued space none of which is a vertex. The map is
defined off them and the vertices, and lifts the homeomorphism. -/
theorem exists_conePoint_off_vertices :
    ∃ (g : TetrahedralGluing (Fin 2))
      (h : g.space ≃ₜ BoundaryCollapse TruncatedDoubleFour.Manifold),
      (BoundaryCollapse.conePoints TruncatedDoubleFour.Manifold).Nonempty ∧
      Disjoint (BoundaryCollapse.conePoints TruncatedDoubleFour.Manifold) (h '' g.idealVertices) ∧
      ∀ z, (Quot.mk _ (g.excludedMap h z) :
        BoundaryCollapse TruncatedDoubleFour.Manifold) = h z.1 := by
  let T := TruncatedDoubleFour.triangulation
  let a : doubleGluing.space ≃ₜ doubleGluing.space :=
    (kHomeoSphere.trans (Homeomorph.neg _)).trans kHomeoSphere.symm
  have ha : ∀ v ∈ doubleGluing.idealVertices, a v ∉ doubleGluing.idealVertices := by
    rintro _ ⟨⟨t, k⟩, rfl⟩ ⟨⟨t', j⟩, e⟩
    have e' : (toSphere ⟨t', ⟨Pi.single j 1, single_mem_stdSimplex ℝ j⟩⟩).1 =
        -(toSphere ⟨t, ⟨Pi.single k 1, single_mem_stdSimplex ℝ k⟩⟩).1 :=
      congrArg Subtype.val ((congrArg kHomeoSphere e).trans (kHomeoSphere.apply_symm_apply _))
    have hp : ∀ (s : Fin 2) (i : Fin 4), 0 < ‖lift s (Pi.single i 1)‖⁻¹ := fun s i =>
      inv_pos.2 (norm_pos_iff.2 (lift_ne_zero s (single_mem_stdSimplex ℝ i)))
    have key : ∀ (r q : ℝ), 0 < r → 0 < q →
        r • lift t' (Pi.single j 1) ≠ -(q • lift t (Pi.single k 1)) := by
      intro r q hr hq e''
      have e0 := congrArg (fun w : EuclideanSpace ℝ (Fin 4) => w 0) e''
      have e1 := congrArg (fun w : EuclideanSpace ℝ (Fin 4) => w 1) e''
      have e2 := congrArg (fun w : EuclideanSpace ℝ (Fin 4) => w 2) e''
      fin_cases j <;> fin_cases k <;> simp [lift] at e0 e1 e2 <;> linarith
    exact key _ _ (hp t' j) (hp t k) e'
  refine ⟨doubleGluing, a.trans T.homeo,
    T.image_vertices ▸ ⟨_, _, ⟨((0 : Fin 2), (0 : Fin 4)), rfl⟩, rfl⟩, ?_,
    fun z => mk_excludedPoints_map _ _ z⟩
  refine disjoint_left.2 fun p hp hp' => ?_
  obtain ⟨v, hv, rfl⟩ := hp'
  obtain ⟨w, hw, e⟩ := T.image_vertices.symm.subset hp
  exact ha v hv ((T.homeo.injective e : w = a v) ▸ hw)

end TetrahedralGluing.Sanity

namespace Supplements.ToManifoldSanity

open Set TetrahedralGluing TetrahedralGluing.Sanity
open scoped Manifold

universe u v w

variable {M : Type u} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M]

/-- Two triangulations that a homeomorphism carries to each other, vertices to vertices, give the
same map. -/
theorem toManifold_trans {τ : Type v} {τ' : Type w} (g : TetrahedralGluing τ)
    (g' : TetrahedralGluing τ') (h : g.space ≃ₜ BoundaryCollapse M)
    (hv : h '' g.idealVertices = BoundaryCollapse.conePoints M) (a : g'.space ≃ₜ g.space)
    (ha : a '' g'.idealVertices = g.idealVertices) (z : ↥(g'.idealVerticesᶜ)) :
    ∃ hv' hz, (g'.toManifold (a.trans h) hv').1 z = (g.toManifold h hv).1 ⟨a z.1, hz⟩ := by
  have hv' : (a.trans h) '' g'.idealVertices = BoundaryCollapse.conePoints M := by
    rw [← hv, ← ha, image_image]
    rfl
  have hz : a z.1 ∈ g.idealVerticesᶜ := fun hz => by
    rw [← ha] at hz
    exact z.2 ((a.injective.mem_set_image).1 hz)
  refine ⟨hv', hz, eq_toManifold_of_lift g h hv _ ?_ (mk_toManifold g' (a.trans h) hv' z)⟩
  exact (range_toManifold g' (a.trans h) hv').subset (mem_range_self z)

open Canon.Models.DoubledTetrahedron in
/-- The map depends on the homeomorphism with the collapsed manifold: for the doubled truncated
tetrahedron an exchange of the two tetrahedra changes it. -/
theorem exists_toManifold_ne :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : ChartedSpace (EuclideanHalfSpace 3) X)
      (_ : T2Space X) (_ : CompactSpace X) (g : TetrahedralGluing (Fin 2))
      (h h' : g.space ≃ₜ BoundaryCollapse X)
      (hv : h '' g.idealVertices = BoundaryCollapse.conePoints X)
      (hv' : h' '' g.idealVertices = BoundaryCollapse.conePoints X),
      (g.toManifold h hv).1 ≠ (g.toManifold h' hv').1 := by
  let T := TruncatedDoubleFour.triangulation
  let f : doubleGluing.space → doubleGluing.space :=
    Quot.map (fun x => ⟨x.1.rev, x.2⟩) fun x y ⟨a, ha, ht, hc⟩ => ⟨a, ha, congrArg Fin.rev ht, hc⟩
  have hf : Function.Involutive f := by
    rintro ⟨t, x⟩
    exact congrArg (Quot.mk _) (Sigma.ext (Fin.rev_rev t) HEq.rfl)
  have hc : Continuous f := continuous_quot_lift _ (continuous_quot_mk.comp
    (continuous_sigma fun t =>
      @continuous_sigmaMk (Fin 2) (fun _ => ↥(stdSimplex ℝ (Fin 4))) _ t.rev))
  let a : doubleGluing.space ≃ₜ doubleGluing.space := ⟨hf.toPerm, hc, hc⟩
  have ha : a '' doubleGluing.idealVertices = doubleGluing.idealVertices := by
    refine subset_antisymm ?_ fun v hv => ⟨a v, ?_, hf v⟩
    · rintro _ ⟨_, ⟨⟨t, k⟩, rfl⟩, rfl⟩
      exact ⟨(t.rev, k), rfl⟩
    · obtain ⟨⟨t, k⟩, rfl⟩ := hv
      exact ⟨(t.rev, k), rfl⟩
  let c : stdSimplex ℝ (Fin 4) := ⟨fun _ => 1 / 4, fun _ => by norm_num, by norm_num⟩
  let z : ↥(doubleGluing.idealVerticesᶜ) :=
    ⟨Quot.mk _ ⟨0, c⟩, not_mem_idealVertices _ fun _ => show (1 : ℝ) / 4 ≠ 1 by norm_num⟩
  obtain ⟨hv', hz, e⟩ := toManifold_trans doubleGluing doubleGluing T.homeo T.image_vertices a ha z
  refine ⟨_, _, _, inferInstance, inferInstance, doubleGluing, T.homeo, a.trans T.homeo,
    T.image_vertices, hv', fun H => ?_⟩
  have e' := (doubleGluing.toManifold T.homeo T.image_vertices).2.1.injective
    ((DFunLike.congr_fun H z).trans e)
  let q : doubleGluing.space → ℝ := Quot.lift (fun x => if x.1 = 0 then ∏ i, x.2.1 i else 0)
    fun x y ⟨k, hk, _, hy⟩ => by
      have h1 : ∏ i, x.2.1 i = 0 := Finset.prod_eq_zero (Finset.mem_univ k) hk
      have h2 : ∏ i, y.2.1 i = 0 := Finset.prod_eq_zero (Finset.mem_univ k) ((hy k).trans hk)
      simp only [h1, h2, ite_self]
  have e'' : (if (0 : Fin 2) = 0 then ∏ _i : Fin 4, (1 / 4 : ℝ) else 0) =
      if (Fin.rev 0 : Fin 2) = 0 then ∏ _i : Fin 4, (1 / 4 : ℝ) else 0 :=
    congrArg (fun w => q w.1) e'
  norm_num at e''

/-- The source's `M(K)`: glued along their faces, the truncated tetrahedra without the truncation
triangles are homeomorphic to the interior of the manifold, by the map after the triangles are
collapsed to the vertices. -/
theorem exists_homeomorph_truncated {σ : Type} [Finite σ] (k : TetrahedralGluing σ)
    (h : k.space ≃ₜ BoundaryCollapse M)
    (hv : h '' k.idealVertices = BoundaryCollapse.conePoints M) :
    let G := truncatedGluing k
    ∃ e : {p : G.Glued // p ∉ Quot.mk _ '' G.truncationTriangles} ≃ₜ ↥((𝓡∂ 3).interior M),
      ∀ p hp, (e p : M) = (k.toManifold h hv).1 ⟨k.collapseTriangles p.1, hp⟩ := by
  have := t2Space_space k
  have : ∀ t, CompactSpace (truncatedTetrahedron ((truncatedGluing k).truncated t)) := fun t =>
    isCompact_iff_compactSpace.1 <| (isCompact_stdSimplex ℝ (Fin 4)).inter_right <| by
      show IsClosed {x : Fin 4 → ℝ | ∀ k, True → x k ≤ 2 / 3}
      simp only [ofPred_forall]
      exact isClosed_iInter fun k => isClosed_iInter fun _ =>
        isClosed_le (continuous_apply k) continuous_const
  have hc := continuous_collapseTriangles k
  have hopen : IsOpen k.idealVerticesᶜ := by
    rw [← preimage_image_eq k.idealVertices h.injective, hv]
    exact BoundaryCollapse.isOpen_compl_conePoints.preimage h.continuous
  have hq := (hc.isClosedMap.isQuotientMap hc
    (surjective_collapseTriangles k)).restrictPreimage_isOpen hopen
  have hi : Function.Injective (k.idealVerticesᶜ.restrictPreimage k.collapseTriangles) :=
    fun p q e => Subtype.ext (injOn_collapseTriangles k p.2 q.2 (congrArg Subtype.val e))
  have hd : {p | p ∉ Quot.mk _ '' (truncatedGluing k).truncationTriangles} =
      k.collapseTriangles ⁻¹' k.idealVerticesᶜ := by
    ext p
    refine not_congr ⟨?_, fun hp => ?_⟩
    · rintro ⟨q, ⟨i, -, hi⟩, rfl⟩
      exact (collapseTriangles_mem_idealVertices_iff k q).2 ⟨i, hi⟩
    · obtain ⟨q, rfl⟩ := Quot.exists_rep p
      obtain ⟨i, hi⟩ := (collapseTriangles_mem_idealVertices_iff k q).1 hp
      exact ⟨q, ⟨i, trivial, hi⟩, rfl⟩
  exact ⟨(Homeomorph.setCongr hd).trans <|
    ((isHomeomorph_iff_isQuotientMap_injective.2 ⟨hq, hi⟩).homeomorph _).trans <|
      (k.toManifold h hv).2.1.toIsEmbedding.toHomeomorph.trans <|
        Homeomorph.setCongr (k.toManifold h hv).2.2, fun _ _ => rfl⟩

end Supplements.ToManifoldSanity

end
