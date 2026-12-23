/-
Tests for spaces glued from truncated tetrahedra.
-/
import Canon.Lemmas.Links2.Triangulation.TruncatedGluing
import Canon.Lemmas.Topology.TruncatedDoubledTetrahedron
import Canon.Published2.Triangulation.TruncatedGluing
import Canon.Topology.ThreeManifold.IdealTriangulation

/-!
# Tests for spaces glued from truncated tetrahedra

The running example is the doubled tetrahedron with the corner `0` of both tetrahedra cut off, a
triangulation of a closed 3-ball with one ideal vertex and three interior vertices.
-/

namespace Published2.Triangulation.Sanity

open Set Topology
open scoped Manifold

noncomputable section

variable (G : TruncatedTetrahedralGluing)

/-! ### The glued space -/

/-- With no corner truncated, `GluedSpace` is the space glued from whole tetrahedra. -/
theorem nonempty_gluedSpace_homeomorph (h : ∀ t k, ¬G.truncated t k) :
    Nonempty (GluedSpace G ≃ₜ G.toTetrahedralGluing.space) := by
  have hs (x : Σ _ : G.ι, stdSimplex ℝ (Fin 4)) : Survives G x := fun k hk => absurd hk (h _ k)
  refine ⟨⟨⟨toComplex G, Quot.lift (fun x => GluedSpace.mk G ⟨x.1, x.2.1, x.2.2, hs x⟩)
    fun x y h => GluedSpace.mk_eq_mk G h, ?_, ?_⟩, continuous_toComplex G, ?_⟩⟩
  · rintro ⟨p⟩
    rfl
  · rintro ⟨x⟩
    rfl
  · refine continuous_quot_lift _ ((GluedSpace.isQuotientMap_mk G).continuous.comp
      (continuous_sigma fun t => ?_))
    exact continuous_sigmaMk.comp (continuous_induced_rng.2 continuous_subtype_val)

variable {G} in
/-- Two points of faces become one point of `GluedSpace` when the face pairing matches them. -/
theorem mk_eq_mk_of_face {t : G.ι} {a : Fin 4} {x : truncatedTetrahedron (G.truncated t)}
    {y : truncatedTetrahedron (G.truncated (G.toTetrahedralGluing.partner (t, a)).1)}
    (hx : (x : Fin 4 → ℝ) a = 0)
    (hy : ∀ c, (y : Fin 4 → ℝ) (G.toTetrahedralGluing.vertexMap (t, a) c) = (x : Fin 4 → ℝ) c) :
    GluedSpace.mk G ⟨t, x⟩ = GluedSpace.mk G ⟨_, y⟩ :=
  GluedSpace.mk_eq_mk G ⟨a, hx, rfl, hy⟩

variable {G} in
/-- A point of a tetrahedron that lies on none of its faces is identified with no other point in
`GluedSpace`. In particular the inner points of the truncation triangles are glued to nothing. -/
theorem eq_of_mk_eq_of_pos {p q : G.Pieces} (hp : ∀ k, 0 < (p.2 : Fin 4 → ℝ) k)
    (h : GluedSpace.mk G p = GluedSpace.mk G q) : p = q := by
  have hrel : ∀ r s, G.rel r s → (p = r) = (p = s) := by
    rintro r s ⟨a, ha, hrs, hc⟩
    refine propext ⟨?_, ?_⟩
    · rintro rfl
      exact absurd ha (hp a).ne'
    · rintro rfl
      have := hc a
      rw [ha] at this
      exact absurd this (hp _).ne'
  exact (iff_of_eq (congrArg (Quot.lift (p = ·) hrel) h)).1 rfl

/-! ### The truncation triangles -/

/-- There are `truncationTriangles` exactly when some corner is truncated. -/
theorem truncationTriangles_nonempty_iff :
    (truncationTriangles G).Nonempty ↔ ∃ t k, G.truncated t k := by
  constructor
  · rintro ⟨_, p, ⟨k, hk, -⟩, rfl⟩
    exact ⟨p.1, k, hk⟩
  · rintro ⟨t, k, hk⟩
    let x : Fin 4 → ℝ := fun i => 1 / 9 + if i = k then 5 / 9 else 0
    have hx : x ∈ truncatedTetrahedron (G.truncated t) := by
      refine ⟨⟨fun i => ?_, ?_⟩, fun i _ => ?_⟩
      · simp only [x]
        split_ifs <;> norm_num
      · simp only [x, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
        norm_num
      · simp only [x]
        split_ifs <;> norm_num
    refine ⟨_, ⟨t, x, hx⟩, ⟨k, hk, ?_⟩, rfl⟩
    simp only [x, if_true]
    norm_num

/-- The `truncationTriangles` are a closed part of the glued space. -/
theorem isClosed_truncationTriangles : IsClosed (truncationTriangles G) := by
  have h : GluedSpace.mk G ⁻¹' truncationTriangles G = G.truncationTriangles := by
    ext p
    exact mk_mem_truncationTriangles_iff
  rw [← (GluedSpace.isQuotientMap_mk G).isClosed_preimage, h, isClosed_sigma_iff]
  intro t
  have : Sigma.mk t ⁻¹' G.truncationTriangles =
      ⋃ k ∈ {k | G.truncated t k}, {x : truncatedTetrahedron (G.truncated t) | x.1 k = 2 / 3} := by
    ext x
    simp [TruncatedTetrahedralGluing.truncationTriangles]
  rw [this]
  exact (toFinite _).isClosed_biUnion fun k _ =>
    isClosed_eq ((continuous_apply k).comp continuous_subtype_val) continuous_const

section

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  (T : PartiallyIdealTriangulation M)

/-- In a partially ideal triangulation of a 3-manifold the `truncationTriangles` make up the
boundary. -/
theorem image_truncationTriangles :
    gluedHomeo T '' truncationTriangles T.gluing = (𝓡∂ 3).boundary M := by
  rw [← T.image_truncationTriangles, truncationTriangles, ← image_comp]
  rfl

end

/-! ### Ideal vertices -/

variable {G} in
/-- A vertex of the whole complex is an `IsIdealVertex` exactly when it is cut off, that is, not a
point of the truncated space. -/
theorem isIdealVertex_vertex_iff_notMem_range {t : G.ι} {a : Fin 4} :
    IsIdealVertex G (G.toTetrahedralGluing.vertex t a) ↔
      G.toTetrahedralGluing.vertex t a ∉ range (toComplex G) := by
  rw [isIdealVertex_vertex, vertex_mem_range_toComplex_iff, not_not]

/-- With all corners truncated every vertex of the complex is ideal, and no other point. -/
theorem setOf_isIdealVertex (h : ∀ t k, G.truncated t k) :
    {v | IsIdealVertex G v} = G.toTetrahedralGluing.idealVertices := by
  ext v
  exact ⟨fun ⟨t, a, _, e⟩ => ⟨(t, a), e⟩, fun ⟨p, e⟩ => ⟨p.1, p.2, h _ _, e⟩⟩

/-! ### The number of interior vertices -/

section

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  (T : PartiallyIdealTriangulation M)

/-- The number of interior vertices is the number of the vertices of the complex glued from whole
tetrahedra that are not ideal. -/
theorem interiorVertexCount_eq_ncard :
    interiorVertexCount T = {v | (∃ t a, T.gluing.toTetrahedralGluing.vertex t a = v) ∧
      ¬IsIdealVertex T.gluing v}.ncard := by
  have hinj : Function.Injective (toComplex T.gluing ∘ (gluedHomeo T).symm) :=
    toComplex_injective.comp (gluedHomeo T).symm.injective
  have hmap (p : T.gluing.Pieces) : (toComplex T.gluing ∘ (gluedHomeo T).symm) (T.pieceMap p) =
      Quot.mk _ (wholePoint T.gluing p) := by
    rw [← gluedHomeo_mk, Function.comp_apply, Homeomorph.symm_apply_apply, toComplex_mk]
  rw [interiorVertexCount, ← ncard_image_of_injective _ hinj]
  congr 1
  ext v
  constructor
  · rintro ⟨_, ⟨p, ⟨k, hk, hp⟩, rfl⟩, rfl⟩
    have h : T.gluing.toTetrahedralGluing.vertex p.1 k =
        (toComplex T.gluing ∘ (gluedHomeo T).symm) (T.pieceMap p) := by
      simp only [hmap, TetrahedralGluing.vertex, wholePoint, hp]
    exact ⟨⟨p.1, k, h⟩, h ▸ fun hi => hk (isIdealVertex_vertex.1 hi)⟩
  · rintro ⟨⟨t, a, rfl⟩, hv⟩
    rw [isIdealVertex_vertex] at hv
    have hs : (Pi.single a 1 : Fin 4 → ℝ) ∈ truncatedTetrahedron (T.gluing.truncated t) := by
      refine ⟨single_mem_stdSimplex ℝ a, fun k hk => ?_⟩
      rw [Pi.single_eq_of_ne (by rintro rfl; exact hv hk)]
      norm_num
    exact ⟨T.pieceMap ⟨t, _, hs⟩, ⟨_, ⟨a, hv, rfl⟩, rfl⟩, hmap _⟩

/-- An ideal triangulation, with all corners truncated, has no interior vertices. -/
theorem interiorVertexCount_eq_zero (h : ∀ t k, T.gluing.truncated t k) :
    interiorVertexCount T = 0 := by
  have : T.interiorVertices = ∅ := by
    ext v
    simp [PartiallyIdealTriangulation.interiorVertices, h]
  rw [interiorVertexCount, this, ncard_empty]

end

/-! ### The doubled tetrahedron with one corner cut off -/

/-- Two tetrahedra glued along all four faces by the identity of the vertex labels, with the
corner `0` of both truncated. -/
abbrev doubled : TruncatedTetrahedralGluing where
  ι := Fin 2
  finite := inferInstance
  toTetrahedralGluing := TruncatedDouble.faceSwap
  truncated _ k := k = 0
  truncated_glue _ _ _ := Iff.rfl

theorem truncatedTetrahedron_doubled :
    truncatedTetrahedron (fun k : Fin 4 => k = 0) = TruncatedDouble.Trunc := by
  ext x
  simp [truncatedTetrahedron, TruncatedDouble.Trunc]

theorem doubled_rel_iff (p q : doubled.Pieces) :
    doubled.rel p q ↔ p.2.1 = q.2.1 ∧ p.1 ≠ q.1 ∧ ∃ j, p.2.1 j = 0 := by
  have hrev : ∀ s t : Fin 2, s.rev = t ↔ s ≠ t := by decide
  exact ⟨fun ⟨j, hj, hpart, hv⟩ => ⟨funext fun k => (hv k).symm, (hrev _ _).1 hpart, j, hj⟩,
    fun ⟨h, hne, j, hj⟩ => ⟨j, hj, (hrev _ _).2 hne, fun k => (congrFun h k).symm⟩⟩

/-- The `GluedSpace` of the doubled tetrahedron with one corner cut off is a closed 3-ball, a
closed hemisphere of the 3-sphere. -/
def ballHomeo : GluedSpace doubled ≃ₜ TruncatedDouble.Hemisphere :=
  TruncatedDouble.spaceHomeo truncatedTetrahedron_doubled doubled_rel_iff

/-- The `GluedSpace` of the example is connected, since the two tetrahedra are glued together. -/
theorem connectedSpace_gluedSpace_doubled : ConnectedSpace (GluedSpace doubled) := by
  have hs : (Pi.single 1 1 : Fin 4 → ℝ) ∈ truncatedTetrahedron fun k : Fin 4 => k = 0 :=
    ⟨single_mem_stdSimplex ℝ 1, fun k hk => by
      rw [hk, Pi.single_eq_of_ne (by decide)]
      norm_num⟩
  have hconv : Convex ℝ (truncatedTetrahedron fun k : Fin 4 => k = 0) := by
    have : truncatedTetrahedron (fun k : Fin 4 => k = 0) =
        stdSimplex ℝ (Fin 4) ∩ {x | x 0 ≤ 2 / 3} := by
      ext x
      simp [truncatedTetrahedron]
    rw [this]
    exact (convex_stdSimplex ℝ _).inter (convex_halfSpace_le (LinearMap.proj 0).isLinear _)
  have := Subtype.preconnectedSpace hconv.isPreconnected
  let f (t : Fin 2) (x : truncatedTetrahedron fun k : Fin 4 => k = 0) : GluedSpace doubled :=
    GluedSpace.mk doubled ⟨t, x⟩
  have hf (t : Fin 2) : IsPreconnected (range (f t)) :=
    isPreconnected_range ((GluedSpace.isQuotientMap_mk doubled).continuous.comp continuous_sigmaMk)
  have hcommon (t : Fin 2) : f 0 ⟨_, hs⟩ ∈ range (f t) := by
    refine ⟨⟨_, hs⟩, ?_⟩
    by_cases h : t = 0
    · rw [h]
    · exact GluedSpace.mk_eq_mk doubled ((doubled_rel_iff _ _).2 ⟨rfl, h, 0,
        Pi.single_eq_of_ne (by decide : (0 : Fin 4) ≠ 1) (1 : ℝ)⟩)
  have huniv : ⋃ t, range (f t) = univ :=
    eq_univ_of_forall fun v => by
      obtain ⟨⟨t, x⟩, rfl⟩ := GluedSpace.mk_surjective doubled v
      exact mem_iUnion.2 ⟨t, x, rfl⟩
  have hpre := isPreconnected_iUnion ⟨_, mem_iInter.2 hcommon⟩ hf
  rw [huniv] at hpre
  exact { isPreconnected_univ := hpre, toNonempty := ⟨f 0 ⟨_, hs⟩⟩ }

/-- The doubled tetrahedron with one corner cut off, as a triangulation of the 3-ball. -/
def ball : PartiallyIdealTriangulation TruncatedDouble.Hemisphere where
  gluing := doubled
  homeo := ballHomeo
  image_truncationTriangles := by
    rw [← TruncatedDouble.image_spaceHomeo_triangles truncatedTetrahedron_doubled doubled_rel_iff]
    congr 1
    ext p
    simp [TruncatedTetrahedralGluing.truncationTriangles]

/-- Points of the complex glued from the two whole tetrahedra have well defined coordinates. -/
theorem doubled_vertex_eq_iff {t t' : Fin 2} {a a' : Fin 4} :
    doubled.toTetrahedralGluing.vertex t a = doubled.toTetrahedralGluing.vertex t' a' ↔ a = a' := by
  constructor
  · intro h
    have h1 := congrArg (Quot.lift (fun x : Σ _ : Fin 2, stdSimplex ℝ (Fin 4) => x.2.1)
      fun x y ⟨_, _, _, hv⟩ => funext fun c => (hv c).symm) h
    have h2 := congrFun (show (Pi.single a 1 : Fin 4 → ℝ) = Pi.single a' 1 from h1) a
    rw [Pi.single_eq_same] at h2
    by_contra hne
    rw [Pi.single_eq_of_ne hne] at h2
    exact one_ne_zero h2
  · rintro rfl
    by_cases h : t = t'
    · rw [h]
    · obtain ⟨b, hb⟩ := exists_ne a
      have hrev : ∀ s t : Fin 2, s ≠ t → s.rev = t := by decide
      exact Quot.sound ⟨b, Pi.single_eq_of_ne hb 1, hrev _ _ h, fun _ => rfl⟩

/-- In the example the vertex of the corners `0` is an `IsIdealVertex`, that of the corners `1`
is not. -/
theorem doubled_isIdealVertex (t : Fin 2) :
    IsIdealVertex doubled (doubled.toTetrahedralGluing.vertex t 0) ∧
      ¬IsIdealVertex doubled (doubled.toTetrahedralGluing.vertex t 1) :=
  ⟨isIdealVertex_vertex.2 rfl, fun h => absurd (isIdealVertex_vertex.1 h) (by decide : (1 : Fin 4) ≠ 0)⟩

/-- The example has three interior vertices, each common to the two tetrahedra. -/
theorem interiorVertexCount_ball : interiorVertexCount ball = 3 := by
  have h : {v | (∃ t a, doubled.toTetrahedralGluing.vertex t a = v) ∧ ¬IsIdealVertex doubled v} =
      range fun i : Fin 3 => doubled.toTetrahedralGluing.vertex (0 : Fin 2) i.succ := by
    ext v
    constructor
    · rintro ⟨⟨t, a, rfl⟩, hv⟩
      obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.2 fun h => hv (isIdealVertex_vertex.2 h)
      exact ⟨i, doubled_vertex_eq_iff.2 rfl⟩
    · rintro ⟨i, rfl⟩
      exact ⟨⟨_, _, rfl⟩, fun hv => Fin.succ_ne_zero i (isIdealVertex_vertex.1 hv)⟩
  rw [interiorVertexCount_eq_ncard]
  refine (congrArg ncard h).trans ?_
  rw [ncard_range_of_injective fun i j h => Fin.succ_injective _ (doubled_vertex_eq_iff.1 h),
    Nat.card_fin]

end

end Published2.Triangulation.Sanity
