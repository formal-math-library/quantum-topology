/-
Tests for surfaces in normal position.
-/
import Canon.Lemmas.Links2.NormalPosition.Examples
import Canon.Lemmas.Links2.NormalPosition.Pieces
import Canon.Lemmas.Links2.NormalPosition.Tetrahedron
import Canon.Lemmas.NormalSurfaces.Tube.Parallel
import Canon.NormalSurface.Gluing
import Canon.Published2.NormalPosition
import Canon.Published2.SimplicialRealization

/-!
# Tests for surfaces in normal position

* Characteristic maps: every simplex has one for each order of its vertices, they are embeddings,
  and their restrictions to faces are characteristic maps.
* Discs: triangles, squares and octagons are examples; a surface inside a tetrahedron, an annulus
  and infinitely many triangles are non-examples.
-/

namespace Published2.NormalPosition.Sanity

open Set Topology Geometry NormalSurface

variable {X Y : Type*} [TopologicalSpace X] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {T : SpaceTriangulation X E} {S : Set X} {m n : ℕ}

/-! ### Characteristic maps -/

/-- A characteristic map is the map of a simplex. -/
theorem exists_eq_simplexMap {τ : stdSimplex ℝ (Fin (n + 1)) → X}
    (h : IsCharacteristicMap T τ) :
    ∃ (v : Fin (n + 1) ↪ E) (hv : Finset.univ.map v ∈ T.complex.faces), τ = simplexMap T hv := by
  obtain ⟨v, hv, h⟩ := h
  exact ⟨v, hv, eq_simplexMap hv h⟩

/-- The map of a simplex is characteristic. -/
theorem isCharacteristicMap_simplexMap {v : Fin (n + 1) ↪ E}
    (hv : Finset.univ.map v ∈ T.complex.faces) : IsCharacteristicMap T (simplexMap T hv) :=
  ⟨v, hv, symm_simplexMap hv⟩

/-- A simplex of the triangulation has exactly one characteristic map for each order of its
vertices. -/
theorem existsUnique_characteristicMap {v : Fin (n + 1) ↪ E}
    (hv : Finset.univ.map v ∈ T.complex.faces) :
    ∃! τ : stdSimplex ℝ (Fin (n + 1)) → X, ∀ x, (T.homeo.symm (τ x)).1 = ∑ i, x i • v i :=
  ⟨simplexMap T hv, symm_simplexMap hv, fun _ => eq_simplexMap hv⟩

/-- The characteristic maps are those of the realisation of the abstract complex, for the orders of
its simplices, with each point placed in `X` by its barycentric coordinates. -/
theorem isCharacteristicMap_iff_realization {τ : stdSimplex ℝ (Fin (n + 1)) → X} :
    IsCharacteristicMap T τ ↔ ∃ (K : OrderedSimplicialComplex E) (σ : K.OrderedSimplex n),
      K.faces = T.complex.faces ∧ ∀ x, (T.homeo.symm (τ x)).1 =
        (SimplicialRealization.characteristicMap σ x).1.weights.sum fun v w => w • v := by
  have key (v : Fin (n + 1) → E) (x : stdSimplex ℝ (Fin (n + 1))) :
      ((Finsupp.equivFunOnFinite.symm x.1).mapDomain v).sum (fun v w => w • v) = ∑ i, x i • v i :=
    (Finsupp.sum_mapDomain_index (fun b => zero_smul ℝ b) fun b w w' => add_smul w w' b).trans
      (Finsupp.sum_fintype _ _ fun _ => zero_smul _ _)
  constructor
  · rintro ⟨v, hv, h⟩
    classical
    obtain ⟨_, -⟩ := exists_wellFoundedLT E
    let f (e : E) : ℕ ×ₗ E := toLex (if h : e ∈ range v then (h.choose : Fin (n + 1)) else 0, e)
    have hf (i) : f (v i) = toLex (↑i, v i) := by
      simp only [f, dif_pos (mem_range_self i), v.injective (mem_range_self i).choose_spec]
    refine ⟨{ T.complex.toPreAbstractSimplicialComplex with
      lt v w := f v < f w ∧ ∃ s ∈ T.complex.faces, v ∈ s ∧ w ∈ s
      exists_mem_of_lt h := h.2
      irrefl _ h := lt_irrefl _ h.1
      trans s hs _ hu _ _ _ hw h h' := ⟨h.1.trans h'.1, s, hs, hu, hw⟩
      total s hs v hv w hw hvw :=
        (lt_or_gt_of_ne fun h => hvw (congrArg (fun p => (ofLex p).2) h)).imp
          (fun h => ⟨h, s, hs, hv, hw⟩) fun h => ⟨h, s, hs, hw, hv⟩ },
      ⟨v, fun i j hij => ⟨?_, _, hv, ?_, ?_⟩, _, hv, fun i => ?_⟩, rfl,
      fun x => (h x).trans (key _ _).symm⟩
    · rw [hf, hf]
      exact Prod.Lex.toLex_lt_toLex.2 (Or.inl hij)
    all_goals exact Finset.mem_map_of_mem _ (Finset.mem_univ _)
  · rintro ⟨K, σ, hK, h⟩
    have hσ : Function.Injective σ.1 := fun i j hij => by
      by_contra hne
      exact (lt_or_gt_of_ne hne).elim (fun h => K.irrefl (σ.1 j) (hij ▸ σ.2.1 i j h)) fun h =>
        K.irrefl (σ.1 j) (hij ▸ σ.2.1 j i h)
    refine ⟨⟨σ.1, hσ⟩, ?_, fun x => (h x).trans (key _ _)⟩
    obtain ⟨s, hs, hσs⟩ := σ.2.2
    rw [hK] at hs
    refine (T.complex.isRelLowerSet_faces hs).2 (fun v hv => ?_) Finset.univ_nonempty.map
    obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 hv
    exact hσs i

/-- A characteristic map is an embedding of the standard simplex. -/
theorem isEmbedding_characteristicMap {τ : stdSimplex ℝ (Fin (n + 1)) → X}
    (h : IsCharacteristicMap T τ) : IsEmbedding τ := by
  obtain ⟨v, hv, rfl⟩ := exists_eq_simplexMap h
  exact isEmbedding_simplexMap hv

/-- The restriction of a characteristic map to a face is a characteristic map. -/
theorem isCharacteristicMap_face {τ : stdSimplex ℝ (Fin (n + 1)) → X}
    (h : IsCharacteristicMap T τ) (f : Fin (m + 1) ↪ Fin (n + 1)) :
    IsCharacteristicMap T (τ ∘ stdSimplex.map f) := by
  obtain ⟨v, hv, rfl⟩ := exists_eq_simplexMap h
  rw [simplexMap_comp_map hv f]
  exact isCharacteristicMap_simplexMap _

/-- Example.  The characteristic maps of the faces of the standard simplex are the maps of standard
simplices that belong to injections of the vertices. -/
theorem isCharacteristicMap_standard_iff
    {τ : stdSimplex ℝ (Fin (m + 1)) → stdSimplex ℝ (Fin (n + 1))} :
    IsCharacteristicMap (standard n) τ ↔
      ∃ f : Fin (m + 1) ↪ Fin (n + 1), τ = stdSimplex.map f := by
  constructor
  · intro h
    obtain ⟨v, hv, rfl⟩ := exists_eq_simplexMap h
    exact exists_simplexMap_standard_eq hv
  · rintro ⟨f, rfl⟩
    have h := isCharacteristicMap_face (isCharacteristicMap_simplexMap (T := standard n)
      (map_corner_mem n)) f
    rwa [show simplexMap (standard n) (map_corner_mem n) ∘ stdSimplex.map f = stdSimplex.map f from
      funext fun x => simplexMap_standard _] at h

/-- Non-example.  A constant map is no characteristic map of an edge. -/
theorem not_isCharacteristicMap_const :
    ¬ IsCharacteristicMap (standard 3) fun _ : stdSimplex ℝ (Fin 2) => stdSimplex.vertex 0 :=
  fun h => absurd ((isEmbedding_characteristicMap h).injective
    (a₁ := stdSimplex.vertex 0) (a₂ := stdSimplex.vertex 1) rfl)
    (stdSimplex.vertex_injective.ne zero_ne_one)

/-! ### Discs in a tetrahedron -/

/-- A set that is a finite disjoint union of triangles, squares and octagons in the tetrahedron
meets it in discs. -/
theorem meetsInDiscs_of_pieces {τ : stdSimplex ℝ (Fin 4) → Y} {S : Set Y}
    {F : Set (Set (stdSimplex ℝ (Fin 4)))} (hF : F.Finite) (hd : F.PairwiseDisjoint id)
    (h : ∀ D ∈ F, IsNormalDisc D ∨ IsOctagon D) (hu : ⋃₀ F = τ ⁻¹' S) : MeetsInDiscs τ S :=
  have hc := fun D hD => isCompact_and_isPreconnected (isProperDisc_of_piece (h D hD))
  ⟨finite_components hF hd hc hu, fun _ hx =>
    isProperDisc_of_piece (h _ (connectedComponentIn_mem hF hd hc hu hx))⟩

/-- The condition does not depend on the parametrisation of the tetrahedron. -/
theorem meetsInDiscs_comp_homeomorph {τ : stdSimplex ℝ (Fin 4) → Y} {S : Set Y}
    (h : MeetsInDiscs τ S) (e : stdSimplex ℝ (Fin 4) ≃ₜ stdSimplex ℝ (Fin 4)) :
    MeetsInDiscs (τ ∘ e) S := by
  have key : ∀ x ∈ (τ ∘ e) ⁻¹' S, connectedComponentIn ((τ ∘ e) ⁻¹' S) x =
      e.symm '' connectedComponentIn (τ ⁻¹' S) (e x) := fun x hx => by
    rw [e.symm.image_connectedComponentIn (show e x ∈ τ ⁻¹' S from hx), e.symm_apply_apply,
      e.symm.image_eq_preimage_symm, e.symm_symm, preimage_comp]
  refine ⟨(h.1.image fun D => e.symm '' D).subset ?_, fun x hx => ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨_, ⟨e x, hx, rfl⟩, (key x hx).symm⟩
  · rw [key x hx]
    obtain ⟨g, hg, hr, hb⟩ := h.2 (e x) hx
    refine ⟨e.symm ∘ g, e.symm.isEmbedding.comp hg, by rw [range_comp, hr], ?_⟩
    rw [preimage_comp, TopManifold.preimage_boundary, hb]

/-- Example.  A normal disc of the tetrahedron, a triangle or a square, meets it in discs. -/
theorem meetsInDiscs_normalDisc {D : Set (stdSimplex ℝ (Fin 4))} (h : IsNormalDisc D) :
    MeetsInDiscs id D :=
  meetsInDiscs_of_pieces (finite_singleton D) (pairwiseDisjoint_singleton D id)
    (fun _ hD => Or.inl (hD ▸ h)) (sUnion_singleton D)

/-- Example.  An octagon is a disc too, though no normal disc. -/
theorem meetsInDiscs_octagon {D : Set (stdSimplex ℝ (Fin 4))} (h : IsOctagon D) :
    MeetsInDiscs id D :=
  meetsInDiscs_of_pieces (finite_singleton D) (pairwiseDisjoint_singleton D id)
    (fun _ hD => Or.inr (hD ▸ h)) (sUnion_singleton D)

/-- A surface meets a tetrahedron in discs exactly when it has finitely many pieces there, each
piece reaches the faces, and each piece that reaches the faces is a properly embedded disc. -/
theorem meetsInDiscs_iff (τ : stdSimplex ℝ (Fin 4) → Y) (S : Set Y) :
    MeetsInDiscs τ S ↔ {D | ∃ x ∈ τ ⁻¹' S, D = connectedComponentIn (τ ⁻¹' S) x}.Finite ∧
      (∀ x ∈ τ ⁻¹' S, ∃ y ∈ connectedComponentIn (τ ⁻¹' S) x, ∃ a, y a = 0) ∧
      ∀ x ∈ τ ⁻¹' S, (∃ a, x a = 0) →
        Manifold3.IsProperDisc (connectedComponentIn (τ ⁻¹' S) x) := by
  refine ⟨fun h => ⟨h.1, fun x hx => ?_, fun x hx _ => h.2 x hx⟩, fun ⟨h, h', h''⟩ =>
    ⟨h, fun x hx => ?_⟩⟩
  · obtain ⟨f, -, hr, hb⟩ := h.2 x hx
    have h1 : (⟨1, by simp⟩ : Metric.closedBall (0 : ℂ) 1) ∈ f ⁻¹' TopManifold.boundary 3 _ := by
      rw [hb]
      exact norm_one
    rw [TopManifold.boundary_stdSimplex 3] at h1
    exact ⟨_, hr ▸ mem_range_self _, h1⟩
  · obtain ⟨y, hy, hya⟩ := h' x hx
    rw [connectedComponentIn_eq hy]
    exact h'' y (connectedComponentIn_subset _ _ hy) hya

/-- Non-example.  A nonempty surface that lies inside the tetrahedron, for instance a small sphere,
does not meet it in discs. -/
theorem not_meetsInDiscs_inside {τ : stdSimplex ℝ (Fin 4) → Y} {S : Set Y}
    (hne : (τ ⁻¹' S).Nonempty) (h : ∀ x ∈ τ ⁻¹' S, ∀ a, x a ≠ 0) : ¬ MeetsInDiscs τ S := by
  intro hS
  obtain ⟨x, hx⟩ := hne
  obtain ⟨y, hy, a, ha⟩ := ((meetsInDiscs_iff τ S).1 hS).2.1 x hx
  exact h y (connectedComponentIn_subset _ _ hy) a ha

/-- Non-example.  A round disc inside the tetrahedron is not properly embedded there. -/
theorem not_meetsInDiscs_innerDisc :
    ¬ MeetsInDiscs id {x : stdSimplex ℝ (Fin 4) |
      x 0 + x 1 = x 2 + x 3 ∧ (x 0 - x 1) ^ 2 + (x 2 - x 3) ^ 2 ≤ 1 / 16} := by
  obtain ⟨f, -, hf⟩ := exists_isEmbedding_innerDisc
  exact not_meetsInDiscs_inside ⟨f 0, hf.subset (mem_range_self _)⟩ fun _ => innerDisc_ne_zero

/-- Non-example.  Infinitely many parallel planes meet the tetrahedron in infinitely many discs. -/
theorem not_meetsInDiscs_planes :
    ¬ MeetsInDiscs id {x : stdSimplex ℝ (Fin 4) | x 0 ∈ range fun n : ℕ => 1 / (n + 2 : ℝ)} := by
  rintro ⟨hfin, -⟩
  let f : ℕ → ℝ := fun n => 1 / (n + 2)
  have hf : ∀ n, f n ∈ Ioo 0 1 := fun n =>
    ⟨by positivity, (div_lt_one (by positivity)).2 (by linarith [n.cast_nonneg (α := ℝ)])⟩
  let x : ℕ → stdSimplex ℝ (Fin 4) := fun n => ⟨![f n, 1 - f n, 0, 0], fun i => by
    fin_cases i <;> simp [(hf n).1.le, (hf n).2.le], by simp [Fin.sum_univ_four]⟩
  have hc : ∀ n, connectedComponentIn {y : stdSimplex ℝ (Fin 4) | y 0 ∈ range f} (x n) =
      {y | y 0 = f n} := fun n =>
    connectedComponentIn_planes (countable_range f) (range_subset_iff.2 hf) (mem_range_self n)
  refine absurd hfin (infinite_of_injective_forall_mem (f := fun n =>
    connectedComponentIn {y : stdSimplex ℝ (Fin 4) | y 0 ∈ range f} (x n))
    (fun m n hmn => ?_) fun n => ⟨x n, mem_range_self (f := f) n, rfl⟩)
  have h : f m = f n := ((hc m).symm.trans (hmn.trans (hc n))).subset (show x m 0 = f m from rfl)
  exact_mod_cast add_right_cancel (inv_injective (by simpa [f] using h) : (m : ℝ) + 2 = n + 2)

/-- Non-example.  A tubed piece of an almost normal surface, two normal discs joined by a tube, is
an annulus and no disc. -/
theorem not_meetsInDiscs_tubedPiece {A : Set (stdSimplex ℝ (Fin 4))} (h : IsTubedPiece A) :
    ¬ MeetsInDiscs id A := fun hA => by
  obtain ⟨a, b, -, hne⟩ := h.exists_edge_twice
  obtain ⟨x, hx, -⟩ := (not_subsingleton_iff.1 hne).nonempty
  have := hA.2 x hx
  rw [show id ⁻¹' A = A from rfl,
    (NormalSurfaces.IsTubedPiece.isPreconnected h).connectedComponentIn hx] at this
  exact not_isProperDisc_of_isTubedPiece h this

/-! ### Normal position -/

/-- Every point of a glued space lies in a tetrahedron, so a simplex of a triangulation by the
tetrahedra of the gluing is a face of one of them. -/
theorem exists_eq_comp_map {ι : Type*} {g : TetrahedralGluing ι} {T : SpaceTriangulation g.space E}
    (hT : ∀ t, IsCharacteristicMap T fun x => Quot.mk g.Glued ⟨t, x⟩)
    {σ : stdSimplex ℝ (Fin (n + 1)) → g.space} (hσ : IsCharacteristicMap T σ) :
    ∃ t, ∃ f : Fin (n + 1) ↪ Fin 4, σ = (fun x => Quot.mk g.Glued ⟨t, x⟩) ∘ stdSimplex.map f := by
  obtain ⟨w, hw, rfl⟩ := exists_eq_simplexMap hσ
  let b : stdSimplex ℝ (Fin (n + 1)) := stdSimplex.barycenter
  obtain ⟨⟨t, y⟩, hy⟩ := Quot.exists_rep (simplexMap T hw b)
  obtain ⟨v, hv, ht⟩ := exists_eq_simplexMap (hT t)
  have hb : ∀ j, b j ≠ 0 := fun _ => inv_ne_zero (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
  obtain ⟨f, rfl⟩ := exists_simplexMap_eq_comp hv hw hb ⟨y, by rw [← hy, ← ht]⟩
  exact ⟨t, f, by rw [ht, simplexMap_comp_map hv f]⟩

/-- Example.  A closed surface that consists of disjoint triangles, squares and octagons in the
tetrahedra of a triangulation is in normal position. -/
theorem isInNormalPosition_of_pieces {ι : Type*} {g : TetrahedralGluing ι}
    {T : SpaceTriangulation g.space E}
    (hT : ∀ t, IsCharacteristicMap T fun x => Quot.mk g.Glued ⟨t, x⟩) {S : Set g.space}
    (h : ∀ t, ∃ F : Set (Set (stdSimplex ℝ (Fin 4))), F.Finite ∧ F.PairwiseDisjoint id ∧
      (∀ D ∈ F, IsNormalDisc D ∨ IsOctagon D) ∧ ⋃₀ F = g.tetrahedronPart t S) :
    IsInNormalPosition T S := by
  refine ⟨fun σ hσ => ?_, fun σ hσ => ?_⟩ <;> obtain ⟨t, f, rfl⟩ := exists_eq_comp_map hT hσ <;>
    obtain ⟨F, hF, hd, hD, hu⟩ := h t
  · let π : Fin 4 ≃ Fin 4 := .ofBijective f (Finite.injective_iff_bijective.1 f.injective)
    let e : stdSimplex ℝ (Fin 4) ≃ₜ stdSimplex ℝ (Fin 4) :=
      { toFun := stdSimplex.map π
        invFun := stdSimplex.map π.symm
        left_inv := fun x => by
          rw [stdSimplex.map_comp_apply, π.symm_comp_self, stdSimplex.map_id_apply]
        right_inv := fun x => by
          rw [stdSimplex.map_comp_apply, π.self_comp_symm, stdSimplex.map_id_apply]
        continuous_toFun := stdSimplex.continuous_map _
        continuous_invFun := stdSimplex.continuous_map _ }
    exact meetsInDiscs_comp_homeomorph
      (meetsInDiscs_of_pieces (τ := fun x => Quot.mk g.Glued ⟨t, x⟩) hF hd hD hu) e
  · exact meetsInNormalArcs_of_pieces (τ := fun x => Quot.mk g.Glued ⟨t, x⟩) hF hd hD hu f

/-- Example.  A normal surface, made of triangles and squares, is in normal position. -/
theorem isInNormalPosition_of_isNormalSurface {ι : Type*} {g : TetrahedralGluing ι}
    {T : SpaceTriangulation g.space E}
    (hT : ∀ t, IsCharacteristicMap T fun x => Quot.mk g.Glued ⟨t, x⟩) {S : Set g.space}
    (h : g.IsNormalSurface S) : IsInNormalPosition T S :=
  isInNormalPosition_of_pieces hT fun t => by
    obtain ⟨F, hF, hd, hD, hu⟩ := h t
    exact ⟨F, hF, hd, fun D hDF => Or.inl (hD D hDF), hu⟩

/-- Example.  An almost normal surface with an octagon is in normal position too, though it is not
normal. -/
theorem isInNormalPosition_of_isOctagonalAlmostNormalSurface {ι : Type*} {g : TetrahedralGluing ι}
    {T : SpaceTriangulation g.space E}
    (hT : ∀ t, IsCharacteristicMap T fun x => Quot.mk g.Glued ⟨t, x⟩) {S : Set g.space}
    (h : g.IsOctagonalAlmostNormalSurface S) : IsInNormalPosition T S := by
  obtain ⟨t₀, A, B, hA, ⟨F, hF, hd, hD, rfl⟩, hAB, hu, h⟩ := h
  refine isInNormalPosition_of_pieces hT fun t => ?_
  by_cases ht : t = t₀
  · subst ht
    refine ⟨insert A F, hF.insert A, hd.insert fun D hDF _ => hAB.mono_right
      (subset_sUnion_of_mem hDF), ?_, by rw [sUnion_insert, hu]⟩
    rintro D (rfl | hDF)
    exacts [Or.inr hA, Or.inl (hD D hDF)]
  · obtain ⟨F, hF, hd, hD, hu⟩ := h t ht
    exact ⟨F, hF, hd, fun D hDF => Or.inl (hD D hDF), hu⟩

/-- The surface around the vertex `v` at the height `t`: the points with the barycentric coordinate
`t` at `v`. -/
def vertexLink (T : SpaceTriangulation X E) (v : E) (t : ℝ) : Set X :=
  {p | ∃ w, GeometricComplex.IsBarycentric T.complex (T.homeo.symm p).1 w ∧ w v = t}

/-- The points of a simplex on a surface around a vertex. -/
theorem simplexMap_mem_vertexLink {u : Fin (n + 1) ↪ E} (hu : Finset.univ.map u ∈ T.complex.faces)
    (v : E) (t : ℝ) (x : stdSimplex ℝ (Fin (n + 1))) :
    simplexMap T hu x ∈ vertexLink T v t ↔ weights u x v = t := by
  simp only [vertexLink, mem_ofPred_eq, symm_simplexMap, isBarycentric_iff hu, exists_eq_left]

/-- Example.  The sphere around a vertex of a triangulated 3-manifold is in normal position: it
meets each tetrahedron at the vertex in a triangle. -/
theorem isInNormalPosition_vertexLink (T : SpaceTriangulation X E) (v : E) {t : ℝ} (h0 : 0 < t)
    (h1 : t < 1) : IsInNormalPosition T (vertexLink T v t) := by
  refine ⟨fun τ hτ => ?_, fun τ hτ => ?_⟩ <;> obtain ⟨u, hu, rfl⟩ := exists_eq_simplexMap hτ <;>
    by_cases hv : v ∈ range u
  · obtain ⟨i, rfl⟩ := hv
    have h : simplexMap T hu ⁻¹' vertexLink T (u i) t = id ⁻¹' {x | x i = t} := by
      ext x
      exact (simplexMap_mem_vertexLink hu _ _ _).trans (by rw [weights_apply]; rfl)
    rw [MeetsInDiscs, h]
    exact meetsInDiscs_normalDisc (isNormalDisc_level i h0 h1)
  · have h : simplexMap T hu ⁻¹' vertexLink T v t = ∅ := by
      ext x
      exact (simplexMap_mem_vertexLink hu _ _ _).trans
        (by simp [weights_of_notMem u x hv, h0.ne])
    rw [MeetsInDiscs, h]
    simp
  · obtain ⟨i, rfl⟩ := hv
    have h : simplexMap T hu ⁻¹' vertexLink T (u i) t =
        (id ∘ stdSimplex.map Fin.castSuccEmb) ⁻¹' {x | x i.castSucc = t} := by
      ext x
      refine (simplexMap_mem_vertexLink hu _ _ _).trans ?_
      rw [weights_apply, ← map_apply Fin.castSuccEmb]
      rfl
    rw [NormalArc.MeetsInNormalArcs, h]
    exact meetsInNormalArcs_of_pieces (finite_singleton _) (pairwiseDisjoint_singleton _ id)
      (fun _ hD => Or.inl (hD ▸ isNormalDisc_level i.castSucc h0 h1)) (sUnion_singleton _)
      Fin.castSuccEmb
  · have h : simplexMap T hu ⁻¹' vertexLink T v t = ∅ := by
      ext x
      exact (simplexMap_mem_vertexLink hu _ _ _).trans
        (by simp [weights_of_notMem u x hv, h0.ne])
    rw [NormalArc.MeetsInNormalArcs, h]
    simp

/-- A surface in normal position meets no vertex of a triangle. -/
theorem vertex_notMem (h : IsInNormalPosition T S) {σ : stdSimplex ℝ (Fin 3) → X}
    (hσ : IsCharacteristicMap T σ) (i : Fin 3) : σ (stdSimplex.vertex i) ∉ S := fun hi => by
  obtain ⟨γ, -, hr, hb, j, k, -, hj, hk⟩ := (h.2 σ hσ).2 _ hi
  obtain ⟨t, ht⟩ := hr.symm.subset (mem_connectedComponentIn hi)
  obtain ⟨a, b, hab, ha, hb'⟩ : ∃ a b, a ≠ b ∧ γ t a = 0 ∧ γ t b = 0 := by
    rw [ht]
    fin_cases i
    exacts [⟨1, 2, by decide, by simp, by simp⟩, ⟨0, 2, by decide, by simp, by simp⟩,
      ⟨0, 1, by decide, by simp, by simp⟩]
  rcases (hb t).1 ⟨a, ha⟩ with rfl | rfl
  exacts [hab (((hj a).1 ha).trans ((hj b).1 hb').symm),
    hab (((hk a).1 ha).trans ((hk b).1 hb').symm)]

/-- Non-example.  A plane through an edge of the tetrahedron meets it in a disc, but two of its
faces in medians, which are no normal arcs. -/
theorem not_isInNormalPosition_diagonal :
    ¬ IsInNormalPosition (standard 3) {x | x 0 = x 1} := fun h =>
  vertex_notMem h (isCharacteristicMap_standard_iff.2 ⟨Fin.castSuccEmb, rfl⟩) 2 (by
    simp [stdSimplex.map_vertex])

/-- Non-example.  A round disc inside the tetrahedron meets no face. -/
theorem not_isInNormalPosition_innerDisc :
    ¬ IsInNormalPosition (standard 3) {x |
      x 0 + x 1 = x 2 + x 3 ∧ (x 0 - x 1) ^ 2 + (x 2 - x 3) ^ 2 ≤ 1 / 16} := fun h =>
  not_meetsInDiscs_innerDisc (h.1 id (isCharacteristicMap_standard_iff.2
    ⟨.refl _, (funext stdSimplex.map_id_apply).symm⟩))

/-- A piece of a surface in normal position in a triangle has at most one point on each side. -/
theorem subsingleton_side (h : IsInNormalPosition T S) {σ : stdSimplex ℝ (Fin 3) → X}
    (hσ : IsCharacteristicMap T σ) {x : stdSimplex ℝ (Fin 3)} (hx : σ x ∈ S) (i : Fin 3) :
    {y ∈ connectedComponentIn (σ ⁻¹' S) x | y i = 0}.Subsingleton := by
  obtain ⟨γ, -, hr, hb, j, k, hjk, hj, hk⟩ := (h.2 σ hσ).2 x hx
  rw [← hr]
  rintro _ ⟨⟨s, rfl⟩, hs⟩ _ ⟨⟨t, rfl⟩, ht⟩
  obtain rfl | rfl := (hb s).1 ⟨i, hs⟩ <;> obtain rfl | rfl := (hb t).1 ⟨i, ht⟩
  exacts [rfl, (hjk (((hj i).1 hs).symm.trans ((hk i).1 ht))).elim,
    (hjk (((hj i).1 ht).symm.trans ((hk i).1 hs))).elim, rfl]

/-! ### Weight -/

/-- The weight of a union of disjoint surfaces is the sum of their weights. -/
theorem weight_union (T : SpaceTriangulation X E) {S S' : Set X} (h : Disjoint S S') :
    weight T (S ∪ S') = weight T S + weight T S' := by
  rw [weight, weight, weight, ← encard_union_eq (h.mono (sep_subset _ _) (sep_subset _ _))]
  exact congrArg encard (union_inter_distrib_right S S' _)

/-- In a triangle, a surface in normal position has finitely many points on the sides. -/
theorem finite_sides (h : IsInNormalPosition T S) {σ : stdSimplex ℝ (Fin 3) → X}
    (hσ : IsCharacteristicMap T σ) : {x | σ x ∈ S ∧ ∃ i, x i = 0}.Finite := by
  refine ((h.2 σ hσ).1.biUnion (t := fun A => ⋃ i, {y ∈ A | y i = 0}) ?_).subset ?_
  · rintro _ ⟨x, hx, rfl⟩
    exact finite_iUnion fun i => (subsingleton_side h hσ hx i).finite
  · rintro x ⟨hx, i, hi⟩
    exact mem_biUnion ⟨x, hx, rfl⟩ (mem_iUnion.2 ⟨i, mem_connectedComponentIn hx, hi⟩)

/-- A surface in normal position for a finite triangulation of a 3-manifold has finite weight.  Of
the triangulation it is used that each simplex lies in one of dimension at least two. -/
theorem weight_ne_top (h : IsInNormalPosition T S) (hT : T.complex.faces.Finite)
    (h2 : ∀ s ∈ T.complex.faces, ∃ t ∈ T.complex.faces, s ⊆ t ∧ 3 ≤ t.card) :
    weight T S ≠ ⊤ := by
  rw [weight, encard_ne_top_iff]
  refine ((hT.subset (sep_subset _ fun t : Finset E => t.card = 3)).biUnion
    (t := fun t => {p ∈ S | ∃ e ⊂ t, e.Nonempty ∧
      (T.homeo.symm p).1 ∈ convexHull ℝ (e : Set E)}) ?_).subset ?_
  · rintro t ⟨ht, h3⟩
    obtain ⟨v, rfl⟩ := exists_map_eq_of_card h3
    refine ((finite_sides h (isCharacteristicMap_simplexMap ht)).image (simplexMap T ht)).subset ?_
    rintro p ⟨hp, e, he, hne, hpe⟩
    obtain ⟨x, rfl⟩ := (mem_range_simplexMap ht).2
      (convexHull_mono (Finset.coe_subset.2 he.subset) hpe)
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.card_pos.2 hne).ne'
    obtain ⟨w, rfl⟩ := exists_map_eq_of_card hk
    obtain ⟨y, hy⟩ := exists_sum_smul_eq hpe
    obtain ⟨_, hu, hue⟩ := Finset.exists_of_ssubset he
    obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 hu
    refine ⟨x, ⟨hp, i, ?_⟩, rfl⟩
    rw [← weights_apply v, weights_eq ht (T.complex.down_closed ht he.subset hne)
      ((symm_simplexMap ht x).symm.trans hy.symm)]
    exact weights_of_notMem w y fun ⟨j, hj⟩ =>
      hue (Finset.mem_map.2 ⟨j, Finset.mem_univ j, hj⟩)
  · rintro p ⟨hp, e, he, hcard, hpe⟩
    obtain ⟨t, ht, het, h3⟩ := h2 e he
    obtain ⟨u, heu, hut, hu⟩ := Finset.exists_subsuperset_card_eq het (n := 3) (by omega) h3
    refine mem_biUnion (x := u) ⟨T.complex.down_closed ht hut (Finset.card_pos.1 (by omega)), hu⟩
      ⟨hp, e, ⟨heu, fun hue => ?_⟩, T.complex.nonempty_of_mem_faces he, hpe⟩
    have := Finset.card_le_card hue
    omega

/-- Value.  The sphere around a vertex has one point on each edge at the vertex, so its weight is
the number of vertices that are joined to this one by an edge. -/
theorem weight_vertexLink (T : SpaceTriangulation X E) (v : E) {t : ℝ} (h0 : 0 < t) (h1 : t < 1) :
    weight T (vertexLink T v t) =
      {u | u ≠ v ∧ ∃ s ∈ T.complex.faces, v ∈ s ∧ u ∈ s}.encard := by
  have ht : 1 - t ≠ 0 := (sub_pos.2 h1).ne'
  have hinj : Function.Injective fun p : X => (1 - t)⁻¹ • ((T.homeo.symm p).1 - t • v) :=
    fun p q h => T.homeo.symm.injective (Subtype.ext
      (sub_left_injective (smul_right_injective E (inv_ne_zero ht) h)))
  rw [weight, ← hinj.encard_image]
  congr 1
  ext u
  constructor
  · rintro ⟨p, ⟨hp, e, he, hcard, hpe⟩, rfl⟩
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero
      (Finset.card_pos.2 (T.complex.nonempty_of_mem_faces he)).ne'
    obtain ⟨f, rfl⟩ := exists_map_eq_of_card hk
    obtain ⟨x, hx⟩ := exists_sum_smul_eq hpe
    obtain rfl : simplexMap T he x = p :=
      T.homeo.symm.injective (Subtype.ext ((symm_simplexMap he x).trans hx))
    rw [simplexMap_mem_vertexLink] at hp
    obtain ⟨i, rfl⟩ : v ∈ range f := by
      by_contra hv
      exact h0.ne ((weights_of_notMem f x hv).symm.trans hp)
    rw [weights_apply] at hp
    have hsum := stdSimplex.sum_eq_one x
    obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
    · rw [Fin.sum_univ_one, ← Fin.fin_one_eq_zero i, hp] at hsum
      exact (h1.ne hsum).elim
    · obtain ⟨j, hji, hj⟩ : ∃ j, j ≠ i ∧ (Finset.univ : Finset (Fin 2)) = {i, j} := by
        fin_cases i
        exacts [⟨1, by decide, by decide⟩, ⟨0, by decide, by decide⟩]
      rw [hj, Finset.sum_pair hji.symm, hp] at hsum
      have hg : (1 - t)⁻¹ • ((T.homeo.symm (simplexMap T he x)).1 - t • f i) = f j := by
        rw [symm_simplexMap, hj, Finset.sum_pair hji.symm, hp, add_sub_cancel_left,
          eq_sub_of_add_eq' hsum, inv_smul_smul₀ ht]
      refine ⟨?_, _, he, Finset.mem_map_of_mem f (Finset.mem_univ i), ?_⟩ <;> dsimp only <;> rw [hg]
      exacts [f.injective.ne hji, Finset.mem_map_of_mem f (Finset.mem_univ j)]
  · rintro ⟨hne, s, hs, hvs, hus⟩
    let f : Fin 2 ↪ E := ⟨![v, u], injective_pair_iff_ne.2 hne.symm⟩
    have hf : Finset.univ.map f ∈ T.complex.faces := by
      refine T.complex.down_closed hs (fun z hz => ?_) Finset.univ_nonempty.map
      obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 hz
      fin_cases i
      exacts [hvs, hus]
    let x : stdSimplex ℝ (Fin 2) := ⟨![t, 1 - t], fun i => by fin_cases i <;> simp [h0.le, h1.le],
      by simp⟩
    refine ⟨simplexMap T hf x, ⟨(simplexMap_mem_vertexLink hf v t x).2 (weights_apply f x 0), _, hf,
      by simp, ?_⟩, ?_⟩
    · rw [symm_simplexMap]
      exact sum_smul_mem_convexHull f x
    · dsimp only
      rw [symm_simplexMap, Fin.sum_univ_two]
      exact (congrArg _ (add_sub_cancel_left (t • v) ((1 - t) • u))).trans (inv_smul_smul₀ ht u)

/-- Value.  Points on the same edge count separately: a disc that leaves an edge of the tetrahedron
and returns to it has weight two. -/
theorem weight_bump :
    weight (standard 3) {x | x 2 + x 3 + (x 0 - x 1) ^ 2 = 1 / 4} = 2 := by
  have h : {x ∈ bump | ((standard 3).homeo.symm x).1 ∈
      SimplicialSkeleton.skeleton (standard 3).complex 1} = range bumpEnd := by
    simp only [mem_skeleton_standard, ← bump_inter_edges]
  rw [weight, show {x | x 2 + x 3 + (x 0 - x 1) ^ 2 = 1 / 4} = bump from rfl, h,
    encard_range_bumpEnd]

/-- For a triangulation by the tetrahedra of a gluing, the weight is that of surfaces in the glued
space. -/
theorem weight_eq_surfaceWeight {ι : Type*} {g : TetrahedralGluing ι}
    {T : SpaceTriangulation g.space E}
    (hT : ∀ t, IsCharacteristicMap T fun x => Quot.mk g.Glued ⟨t, x⟩) (S : Set g.space) :
    weight T S = g.surfaceWeight S := by
  rw [weight, TetrahedralGluing.surfaceWeight]
  congr 1
  ext p
  refine and_congr_right fun _ => ?_
  simp only [mem_iUnion, exists_prop]
  constructor
  · rintro ⟨e, he, hcard, hpe⟩
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero
      (Finset.card_pos.2 (T.complex.nonempty_of_mem_faces he)).ne'
    obtain ⟨w, rfl⟩ := exists_map_eq_of_card hk
    obtain ⟨x, rfl⟩ := (mem_range_simplexMap he).2 hpe
    obtain ⟨t, f, hf⟩ := exists_eq_comp_map hT (isCharacteristicMap_simplexMap he)
    obtain ⟨F, hfF, hF⟩ := Finset.exists_superset_card_eq (s := Finset.univ.map f) (n := 2)
      (by simpa using hcard) (by simp)
    refine ⟨t, F, hF, stdSimplex.map f x, fun i hi => map_apply_of_notMem (fun ⟨j, hj⟩ => hi
      (hfF (Finset.mem_map.2 ⟨j, Finset.mem_univ j, hj⟩))) x, (congrFun hf x).symm⟩
  · rintro ⟨t, F, hF, x, hx, rfl⟩
    obtain ⟨v, hv, ht⟩ := exists_eq_simplexMap (hT t)
    refine ⟨F.map v, T.complex.down_closed hv (Finset.map_subset_map.2 (Finset.subset_univ F))
      ((Finset.card_pos.1 (by omega)).map), by rw [Finset.card_map, hF], ?_⟩
    have hval := congrFun ht x
    dsimp only at hval ⊢
    rw [hval, symm_simplexMap, ← Finset.sum_subset (Finset.subset_univ F) fun i _ hi => by
      rw [show x i = 0 from hx i hi, zero_smul]]
    refine (convex_convexHull ℝ _).sum_mem (fun i _ => stdSimplex.zero_le x i) ?_ fun i hi =>
      subset_convexHull ℝ _ (Finset.mem_coe.2 (Finset.mem_map_of_mem v hi))
    rw [← stdSimplex.sum_eq_one x]
    exact Finset.sum_subset (Finset.subset_univ F) fun i _ hi => hx i hi

end Published2.NormalPosition.Sanity
