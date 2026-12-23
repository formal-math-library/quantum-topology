/-
Tests for triangulations by geometric simplicial complexes.
-/
import Canon.Topology.PiecewiseLinear.OrientedTriangulation
import Canon.Lemmas.Order.LinearOrderCount
import Canon.Lemmas.Triangulation.SimplicialComplexLink

/-!
# Tests for `Triangulation`

A triangulation of a space is a geometric simplicial complex with finitely many faces in some
Euclidean space `ℝᴺ` with a homeomorphism from its polyhedron onto the space.

* Link: a space has such a triangulation exactly when it has a triangulation in the sense of
  `TriangulationB`, by an abstract complex and its standard realisation.
* Examples: the sphere `Sⁿ` is triangulated by the boundary of the standard simplex of `ℝⁿ⁺²`,
  with `2 ^ (n + 2) - 2` simplices; the `2`-sphere by the boundary of a tetrahedron, with its
  four vertices, six edges and four triangles.
* Non-example: the real line.
* Properties: a triangulated space is compact and Hausdorff; a space homeomorphic to a
  triangulated space is triangulated by the same complex; a triangulation of a finite space has
  one vertex for each point and no other simplex.

# Tests for `OrderedTriangulation`

An ordered triangulation is a triangulation with a linear order on the set of all its vertices.

* The ordered triangulations over a triangulation are the linear orders of its vertices; there
  are `n !` of them when the triangulation has `n` vertices, so two for two vertices and one for
  a point.
* Examples: every triangulation can be ordered; a height function, that is an injective real
  function on the vertices, orders it, and every order of the vertices comes from a height
  function; the sphere `S²` by the boundary of a tetrahedron with its vertices ordered.
* Non-example: the real line.
* Properties: the order restricts to a linear order of the vertices of each simplex, which are
  listed in increasing order in exactly one way.

# Tests for `Geometry.SimplicialComplex.faceOrientation`

In a complex whose vertices are linearly ordered each face receives an orientation of its
tangent space from the order of its own vertices.

* Properties: for the vertices `p₀ < p₁ < ⋯ < pₖ` of a face in increasing order, the edge vectors
  `p₁ - p₀, …, pₖ - p₀` are a basis of the tangent space, and the face has the orientation of
  this basis; the opposite order of the vertices gives each edge the opposite orientation.
* Values: an edge with the vertices `a < b` has the orientation of the vector `b - a`, and the
  positively oriented bases of its tangent line are the positive multiples of `b - a`.
* Examples: the segment `[0, 1]` of the real line with `0 < 1` has the standard orientation of
  the line, and with `1` before `0` the opposite one.
-/

namespace OrientedTriangulationSanity

open Set TriangulationB

variable {M : Type*} [TopologicalSpace M]

/-! ### The two notions of triangulation -/

/-- Link. A space has a triangulation by a geometric simplicial complex with finitely many faces
exactly when it has a triangulation by an abstract simplicial complex on finitely many vertices
and its standard realisation. -/
theorem nonempty_triangulation_iff_nonempty_triangulationB :
    Nonempty (Triangulation M) ↔ Nonempty (TriangulationB M) := by
  constructor
  · rintro ⟨T⟩
    obtain ⟨T'⟩ := nonempty_of_simplicialComplex T.complex T.finite_faces
    exact ⟨⟨T'.numVertices, T'.faces, T'.nonempty_of_mem, T'.down_closed, T'.singleton_mem,
      T'.toHomeomorph.trans T.homeo⟩⟩
  · rintro ⟨T⟩
    obtain ⟨e⟩ := nonempty_homeomorph_space_euclideanComplex T.complex
    exact ⟨⟨T.numVertices, euclideanComplex T.complex, finite_faces_euclideanComplex T.complex,
      e.trans T.toHomeomorph⟩⟩

/-! ### Properties -/

/-- Property. A triangulated space is compact: the polyhedron of the complex is a finite union
of simplices. -/
theorem compactSpace_of_triangulation (T : Triangulation M) : CompactSpace M := by
  have hc : IsCompact (⋃ s ∈ T.complex.faces,
      convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin T.N)))) :=
    T.finite_faces.isCompact_biUnion fun s _ => s.finite_toSet.isCompact_convexHull ℝ
  have : CompactSpace T.complex.space := isCompact_iff_compactSpace.1 hc
  exact T.homeo.compactSpace

/-- Property. A triangulated space is Hausdorff. -/
theorem t2Space_of_triangulation (T : Triangulation M) : T2Space M :=
  T.homeo.t2Space

/-- Non-example. The real line is not compact, so it has no triangulation. -/
theorem isEmpty_triangulation_real : IsEmpty (Triangulation ℝ) :=
  ⟨fun T => by
    have := compactSpace_of_triangulation T
    exact noncompact_univ ℝ isCompact_univ⟩

/-- Property. A space homeomorphic to a triangulated space is triangulated, by the same
complex. -/
theorem exists_triangulation_of_homeomorph {M' : Type*} [TopologicalSpace M']
    (T : Triangulation M) (e : M ≃ₜ M') :
    ∃ T' : Triangulation M', T'.N = T.N ∧ HEq T'.complex T.complex :=
  ⟨⟨T.N, T.complex, T.finite_faces, T.homeo.trans e⟩, rfl, HEq.rfl⟩

/-- Property. A triangulation of a finite space has no simplex of positive dimension, and as
many vertices as the space has points. -/
theorem ncard_faces_of_finite [Finite M] (T : Triangulation M) :
    (∀ s ∈ T.complex.faces, s.card = 1) ∧ T.complex.faces.ncard = Nat.card M := by
  have : Finite T.complex.space := T.homeo.toEquiv.finite_iff.2 inferInstance
  have hsingle : ∀ s ∈ T.complex.faces, ∃ x, s = {x} := by
    intro s hs
    obtain ⟨x, hx⟩ := T.complex.nonempty_of_mem_faces hs
    refine ⟨x, Finset.eq_singleton_iff_unique_mem.2 ⟨hx, fun y hy => ?_⟩⟩
    have hfin : (convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin T.N)))).Finite :=
      (Set.toFinite T.complex.space).subset
        (Geometry.SimplicialComplex.convexHull_subset_space hs)
    by_contra hne
    have hconn : IsPreconnected (convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin T.N)))) :=
      (convex_convexHull ℝ _).isPreconnected
    obtain ⟨z, hz, hzx, hz'⟩ := hconn {x}ᶜ
      (convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin T.N))) \ {x})ᶜ isOpen_compl_singleton
      (hfin.subset Set.diff_subset).isClosed.isOpen_compl
      (fun z _ => by
        by_cases h : z = x
        · exact Or.inr fun hz' => hz'.2 h
        · exact Or.inl h)
      ⟨y, subset_convexHull ℝ _ (Finset.mem_coe.2 hy), hne⟩
      ⟨x, subset_convexHull ℝ _ (Finset.mem_coe.2 hx), fun h => h.2 (Set.mem_singleton x)⟩
    exact hz' ⟨hz, hzx⟩
  have hfaces : T.complex.faces =
      (Singleton.singleton : EuclideanSpace ℝ (Fin T.N) → Finset (EuclideanSpace ℝ (Fin T.N))) ''
        T.complex.space := by
    ext s
    constructor
    · intro hs
      obtain ⟨x, rfl⟩ := hsingle s hs
      exact ⟨x, Geometry.SimplicialComplex.convexHull_subset_space hs
        (subset_convexHull ℝ _ (Finset.mem_coe.2 (Finset.mem_singleton_self x))), rfl⟩
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨t, ht, hxt⟩ := Geometry.SimplicialComplex.mem_space_iff.1 hx
      obtain ⟨y, rfl⟩ := hsingle t ht
      rw [Finset.coe_singleton, convexHull_singleton, Set.mem_singleton_iff] at hxt
      rw [hxt]
      exact ht
  constructor
  · intro s hs
    rw [hfaces] at hs
    obtain ⟨x, -, rfl⟩ := hs
    exact Finset.card_singleton x
  · rw [hfaces, Set.ncard_image_of_injective _ Finset.singleton_injective,
      ← Nat.card_coe_set_eq, Nat.card_congr T.homeo.toEquiv]

/-! ### Examples -/

/-- Example. The unit sphere `Sⁿ` is triangulated by the boundary of the standard simplex of
`ℝⁿ⁺²`: the simplices are spanned by the non-empty proper sets of basis vectors, and there are
`2 ^ (n + 2) - 2` of them. -/
theorem exists_triangulation_sphere (n : ℕ) :
    ∃ T : Triangulation (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1),
      T.N = n + 2 ∧ T.complex.faces.ncard = 2 ^ (n + 2) - 2 :=
  ⟨⟨n + 2, euclideanComplex (AbstractSimplicialComplex.simplexBoundaryB n),
    finite_faces_euclideanComplex _,
    Classical.choice (nonempty_homeomorph_space_euclideanComplex_simplexBoundaryB n)⟩, rfl,
    (ncard_faces_euclideanComplex _).trans (ncard_faces_simplexBoundaryB n)⟩

/-- Example. The unit sphere of `ℝ³` is triangulated by the boundary of a tetrahedron, with
fourteen simplices: four vertices, six edges and four triangles. -/
theorem exists_triangulation_sphere_two :
    ∃ T : Triangulation (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1),
      T.N = 4 ∧ T.complex.faces.ncard = 14 :=
  exists_triangulation_sphere 2

/-! ### Ordered triangulations -/

/-- The ordered triangulations with a given underlying triangulation are the linear orders of
the set of its vertices. -/
theorem nonempty_equiv_linearOrder_vertices (T : Triangulation M) :
    Nonempty ({T' : OrderedTriangulation M // T'.toTriangulation = T} ≃
      LinearOrder T.complex.vertices) :=
  ⟨{  toFun := fun T' => Eq.rec (motive := fun X _ => LinearOrder X.complex.vertices)
        T'.1.vertexOrder T'.2
      invFun := fun o => ⟨⟨T, o⟩, rfl⟩
      left_inv := by
        rintro ⟨⟨T₀, o⟩, rfl⟩
        rfl
      right_inv := fun _ => rfl }⟩

/-- The set of vertices of a triangulation is finite. -/
theorem finite_vertices (T : Triangulation M) : Finite T.complex.vertices := by
  have h : T.complex.vertices ⊆ ⋃ s ∈ T.complex.faces, (s : Set _) :=
    Geometry.SimplicialComplex.vertices_eq.subset
  exact (T.finite_faces.biUnion fun s _ => s.finite_toSet).subset h

/-- Values. A triangulation with `n` vertices underlies exactly `n !` ordered triangulations. -/
theorem natCard_orderedTriangulation (T : Triangulation M) :
    Nat.card {T' : OrderedTriangulation M // T'.toTriangulation = T} =
      (Nat.card T.complex.vertices).factorial := by
  obtain ⟨e⟩ := nonempty_equiv_linearOrder_vertices T
  have := finite_vertices T
  rw [Nat.card_congr e, LinearOrder.natCard_eq_factorial]

/-- Values. A triangulation with two vertices underlies exactly two ordered triangulations: the
order is a datum that the triangulation does not determine. -/
theorem natCard_orderedTriangulation_of_two (T : Triangulation M)
    (h : Nat.card T.complex.vertices = 2) :
    Nat.card {T' : OrderedTriangulation M // T'.toTriangulation = T} = 2 := by
  rw [natCard_orderedTriangulation, h]
  rfl

/-- Values. A triangulation of a point underlies exactly one ordered triangulation. -/
theorem natCard_orderedTriangulation_of_one (T : Triangulation M)
    (h : Nat.card T.complex.vertices = 1) :
    Nat.card {T' : OrderedTriangulation M // T'.toTriangulation = T} = 1 := by
  rw [natCard_orderedTriangulation, h]
  rfl

/-- Example. Every triangulation can be ordered. -/
theorem exists_orderedTriangulation (T : Triangulation M) :
    ∃ T' : OrderedTriangulation M, T'.toTriangulation = T := by
  have := finite_vertices T
  have hpos : 0 < Nat.card {T' : OrderedTriangulation M // T'.toTriangulation = T} := by
    rw [natCard_orderedTriangulation]
    exact Nat.factorial_pos _
  obtain ⟨T'⟩ := (Nat.card_pos_iff.1 hpos).1
  exact ⟨T'.1, T'.2⟩

/-- A space has an ordered triangulation exactly when it has a triangulation. -/
theorem nonempty_orderedTriangulation_iff :
    Nonempty (OrderedTriangulation M) ↔ Nonempty (Triangulation M) :=
  ⟨fun ⟨T⟩ => ⟨T.toTriangulation⟩, fun ⟨T⟩ => (exists_orderedTriangulation T).nonempty⟩

/-- Non-example. The real line has no ordered triangulation. -/
theorem isEmpty_orderedTriangulation_real : IsEmpty (OrderedTriangulation ℝ) :=
  ⟨fun T => isEmpty_triangulation_real.false T.toTriangulation⟩

/-- Example. A height function, that is an injective real function on the vertices, orders a
triangulation: a vertex comes before another when its height is smaller. -/
theorem vertexOrder_mk_linearOrder (T : Triangulation M) (h : T.complex.HeightFunction)
    (v w : T.complex.vertices) :
    (OrderedTriangulation.mk T h.linearOrder).vertexOrder.le v w ↔ h v ≤ h w :=
  Iff.rfl

/-- Every ordered triangulation is ordered by a height function. -/
theorem exists_heightFunction (T : OrderedTriangulation M) :
    ∃ h : T.complex.HeightFunction, ∀ v w, T.vertexOrder.le v w ↔ h v ≤ h w := by
  let _ := T.vertexOrder
  have := finite_vertices T.toTriangulation
  cases nonempty_fintype T.complex.vertices
  let e := (Fintype.orderIsoFinOfCardEq T.complex.vertices rfl).symm
  have hmono : StrictMono fun v : T.complex.vertices => ((e v : ℕ) : ℝ) := fun v w hvw =>
    Nat.cast_lt.2 (Fin.lt_def.1 (e.strictMono hvw))
  exact ⟨⟨_, hmono.injective⟩, fun v w => hmono.le_iff_le.symm⟩

/-- Property. Two distinct vertices of an ordered triangulation are comparable, in exactly one
way. -/
theorem vertexOrder_lt_iff_not_lt (T : OrderedTriangulation M) {v w : T.complex.vertices}
    (h : v ≠ w) : T.vertexOrder.lt v w ↔ ¬T.vertexOrder.lt w v := by
  let _ := T.vertexOrder
  exact ⟨fun hvw => lt_asymm hvw, fun hwv => lt_of_le_of_ne (not_lt.1 hwv) h⟩

/-- Property. The order of an ordered triangulation restricts to each simplex: the vertices of
a simplex, as those of any finite set of points, are listed in increasing order in exactly one
way. -/
theorem existsUnique_pairwise_lt_list (T : OrderedTriangulation M)
    (s : Finset (EuclideanSpace ℝ (Fin T.N))) :
    ∃! l : List T.complex.vertices, l.Pairwise T.vertexOrder.lt ∧
      ∀ v, v ∈ l ↔ (v : EuclideanSpace ℝ (Fin T.N)) ∈ s := by
  classical
  let _ := T.vertexOrder
  have := finite_vertices T.toTriangulation
  cases nonempty_fintype T.complex.vertices
  let S : Finset T.complex.vertices :=
    Finset.univ.filter fun v => (v : EuclideanSpace ℝ (Fin T.N)) ∈ s
  refine ⟨S.sort fun a b => a ≤ b, ⟨S.sortedLT_sort.pairwise, fun v => by simp [S]⟩, ?_⟩
  rintro l ⟨hl, hmem⟩
  exact hl.sortedLT.eq_of_mem_iff S.sortedLT_sort fun v => by rw [hmem]; simp [S]

/-- Example. The unit sphere of `ℝ³` has an ordered triangulation by the boundary of a
tetrahedron: fourteen simplices, with the four vertices in some order. -/
theorem exists_orderedTriangulation_sphere_two :
    ∃ T : OrderedTriangulation (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1),
      T.N = 4 ∧ T.complex.faces.ncard = 14 := by
  obtain ⟨T, hN, hf⟩ := exists_triangulation_sphere_two
  obtain ⟨T', rfl⟩ := exists_orderedTriangulation T
  exact ⟨T', hN, hf⟩

/-! ### The orientation of the faces of a complex with ordered vertices -/

section FaceOrientation

open Module Geometry

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- A point of a face of a simplicial complex as a vertex of the complex. -/
abbrev faceVertex (K : SimplicialComplex ℝ E) {s : Finset E} (hs : s ∈ K.faces) {x : E}
    (hx : x ∈ s) : K.vertices :=
  ⟨x, K.mem_vertices.2 (K.down_closed hs (Finset.singleton_subset_iff.2 hx)
    (Finset.singleton_nonempty _))⟩

/-- Property. A face of a complex with linearly ordered vertices has the orientation of each
basis `p₁ - p₀, …, pₖ - p₀` of its tangent space, where `p₀ < p₁ < ⋯ < pₖ` are the vertices of
the face in increasing order, for the order of the vertices of the complex restricted to the
face. -/
theorem faceOrientation_eq_orientation_of_lt (K : SimplicialComplex ℝ E)
    [LinearOrder K.vertices] {s : Finset E} (hs : s ∈ K.faces) (p : Fin (s.card - 1 + 1) → E)
    (hp : ∀ i, p i ∈ s) (hlt : ∀ i j, i < j → faceVertex K hs (hp i) < faceVertex K hs (hp j))
    (b : Basis (Fin (s.card - 1)) ℝ (vectorSpan ℝ (s : Set E)))
    (hb : ∀ i, (b i : E) = p i.succ -ᵥ p 0) :
    K.faceOrientation hs = b.orientation := by
  let _ : LinearOrder s := LinearOrder.lift' (fun x : s => faceVertex K hs x.2)
    fun x y hxy => Subtype.ext (congrArg (fun v : K.vertices => (v : E)) hxy)
  have hc : Fintype.card s = s.card - 1 + 1 := by
    rw [Fintype.card_coe]
    exact (Nat.sub_add_cancel (Finset.card_pos.2 (K.nonempty_of_mem_faces hs))).symm
  have hc' : (Finset.univ : Finset s).card = s.card - 1 + 1 := Finset.card_univ.trans hc
  have h1 := Finset.orderEmbOfFin_unique hc' (f := fun i => (⟨p i, hp i⟩ : s))
    (fun x => Finset.mem_univ _) fun i j hij => hlt i j hij
  have h2 := Finset.orderEmbOfFin_unique hc' (f := monoEquivOfFin s hc)
    (fun x => Finset.mem_univ _) (OrderIso.strictMono _)
  have h3 : ∀ i, ((monoEquivOfFin s hc) i : E) = p i := fun i =>
    congrArg Subtype.val (congrFun (h2.trans h1.symm) i)
  unfold SimplicialComplex.faceOrientation
  simp only []
  unfold SimplicialComplex.orderedSimplexOrientation
  rw [← Basis.orientation_map]
  refine congrArg Basis.orientation (Basis.eq_of_apply_eq fun i => Subtype.ext ?_)
  rw [Basis.map_apply, LinearEquiv.coe_ofEq_apply, hb]
  simp [SimplicialComplex.orderedSimplexBasis]
  exact congrArg₂ _ (h3 i.succ) (h3 0)

/-- Property. The vertices `p₀ < p₁ < ⋯ < pₖ` of a face of a complex with linearly ordered
vertices, in increasing order, give a basis `p₁ - p₀, …, pₖ - p₀` of the tangent space of the
face, and the face has the orientation of this basis. -/
theorem exists_basis_faceOrientation_eq (K : SimplicialComplex ℝ E) [LinearOrder K.vertices]
    {s : Finset E} (hs : s ∈ K.faces) (p : Fin (s.card - 1 + 1) → E) (hp : ∀ i, p i ∈ s)
    (hlt : ∀ i j, i < j → faceVertex K hs (hp i) < faceVertex K hs (hp j)) :
    ∃ b : Basis (Fin (s.card - 1)) ℝ (vectorSpan ℝ (s : Set E)),
      (∀ i, (b i : E) = p i.succ -ᵥ p 0) ∧ K.faceOrientation hs = b.orientation := by
  have hinj : Function.Injective p := fun i j hij => by
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact (hlt i j h).ne (Subtype.ext hij)
    · exact (hlt j i h).ne (Subtype.ext hij.symm)
  have hsurj : Set.range p = (s : Set E) := by
    classical
    have himg : Finset.univ.image p = s := Finset.eq_of_subset_of_card_le
      (fun x hx => by
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
        exact hp i)
      (by
        rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
        omega)
    have hrange : Set.range p = ((Finset.univ.image p : Finset E) : Set E) := by simp
    rw [hrange, himg]
  have hind : AffineIndependent ℝ p := by
    have h := (K.indep hs).comp_embedding
      (⟨fun i => (⟨p i, hp i⟩ : (s : Set E)), fun i j hij => hinj (congrArg Subtype.val hij)⟩ :
        Fin (s.card - 1 + 1) ↪ (s : Set E))
    exact h
  let b := (SimplicialComplex.orderedSimplexBasis p hind).map
    (LinearEquiv.ofEq _ _ (congrArg (vectorSpan ℝ) hsurj))
  have hb : ∀ i, (b i : E) = p i.succ -ᵥ p 0 := fun i => by
    simp [b, SimplicialComplex.orderedSimplexBasis]
  exact ⟨b, hb, faceOrientation_eq_orientation_of_lt K hs p hp hlt b hb⟩

/-- Value. An edge with the vertices `a < b` has the orientation of the basis vector `b - a` of
its tangent line, the vector from the smaller vertex to the larger. -/
theorem exists_basis_faceOrientation_eq_of_card_eq_two (K : SimplicialComplex ℝ E)
    [LinearOrder K.vertices] {s : Finset E} (hs : s ∈ K.faces) (h2 : s.card = 2) {a b : E}
    (ha : a ∈ s) (hb : b ∈ s) (hlt : faceVertex K hs ha < faceVertex K hs hb) :
    ∃ c : Basis (Fin (s.card - 1)) ℝ (vectorSpan ℝ (s : Set E)),
      (∀ i, (c i : E) = b - a) ∧ K.faceOrientation hs = c.orientation := by
  let p : Fin (s.card - 1 + 1) → E := fun i => if (i : ℕ) = 0 then a else b
  have hp : ∀ i, p i ∈ s := fun i => by
    by_cases hi : (i : ℕ) = 0
    · rw [show p i = a from if_pos hi]
      exact ha
    · rw [show p i = b from if_neg hi]
      exact hb
  have hlt' : ∀ i j, i < j → faceVertex K hs (hp i) < faceVertex K hs (hp j) := by
    intro i j hij
    have hj : (j : ℕ) < 2 := by
      have := j.2
      omega
    have hi0 : (i : ℕ) = 0 := by
      have : (i : ℕ) < j := hij
      omega
    have hj1 : (j : ℕ) ≠ 0 := by
      have : (i : ℕ) < j := hij
      omega
    have e1 : faceVertex K hs (hp i) = faceVertex K hs ha := Subtype.ext (if_pos hi0)
    have e2 : faceVertex K hs (hp j) = faceVertex K hs hb := Subtype.ext (if_neg hj1)
    rw [e1, e2]
    exact hlt
  obtain ⟨c, hc, ho⟩ := exists_basis_faceOrientation_eq K hs p hp hlt'
  refine ⟨c, fun i => ?_, ho⟩
  rw [hc, vsub_eq_sub]
  simp [p]

/-- Value. On an edge with the vertices `a < b` the positively oriented bases of the tangent line
are the positive multiples of the vector `b - a` from the smaller vertex to the larger. -/
theorem faceOrientation_eq_iff_of_card_eq_two (K : SimplicialComplex ℝ E) [LinearOrder K.vertices]
    {s : Finset E} (hs : s ∈ K.faces) (h2 : s.card = 2) {a b : E} (ha : a ∈ s) (hb : b ∈ s)
    (hlt : faceVertex K hs ha < faceVertex K hs hb)
    (c : Basis (Fin (s.card - 1)) ℝ (vectorSpan ℝ (s : Set E))) :
    K.faceOrientation hs = c.orientation ↔ ∀ i, ∃ t : ℝ, 0 < t ∧ (c i : E) = t • (b - a) := by
  have hab : a ≠ b := fun h => hlt.ne (Subtype.ext h)
  obtain ⟨b₀, hb₀, ho⟩ := exists_basis_faceOrientation_eq_of_card_eq_two K hs h2 ha hb hlt
  have hu : Unique (Fin (s.card - 1)) := by
    have h1 : s.card - 1 = 1 := by omega
    rw [h1]
    infer_instance
  have key : ∀ i, (c i : E) = (b₀.repr (c i) default) • (b - a) := fun i => by
    conv_lhs => rw [← b₀.sum_repr (c i)]
    rw [Fintype.sum_unique]
    simp [hb₀]
  rw [ho, Basis.orientation_eq_iff_det_pos, Basis.det_apply, Matrix.det_unique,
    Basis.toMatrix_apply]
  constructor
  · intro h i
    rw [Unique.eq_default i]
    exact ⟨_, h, key default⟩
  · intro h
    obtain ⟨t, ht, hct⟩ := h default
    have heq : b₀.repr (c default) default = t :=
      smul_left_injective ℝ (sub_ne_zero.2 (Ne.symm hab)) ((key default).symm.trans hct)
    rw [heq]
    exact ht

/-- The orientation that the linear order `o` of the vertices of a complex gives a face. -/
noncomputable abbrev faceOrientationFor (K : SimplicialComplex ℝ E) (o : LinearOrder K.vertices) {s : Finset E}
    (hs : s ∈ K.faces) : Orientation ℝ (vectorSpan ℝ (s : Set E)) (Fin (s.card - 1)) :=
  @SimplicialComplex.faceOrientation E _ _ K o s hs

/-- Property. The opposite order of the vertices of a complex gives each edge the opposite
orientation. -/
theorem faceOrientationFor_orderDual_of_card_eq_two (K : SimplicialComplex ℝ E)
    [LinearOrder K.vertices] {s : Finset E} (hs : s ∈ K.faces) (h2 : s.card = 2) :
    faceOrientationFor K (OrderDual.instLinearOrder K.vertices) hs = -K.faceOrientation hs := by
  have aux : ∀ {a b : E} (ha : a ∈ s) (hb : b ∈ s), faceVertex K hs ha < faceVertex K hs hb →
      faceOrientationFor K (OrderDual.instLinearOrder K.vertices) hs = -K.faceOrientation hs := by
    intro a b ha hb h₁
    have hab : a ≠ b := fun h => h₁.ne (Subtype.ext h)
    obtain ⟨c, -, hc⟩ := exists_basis_faceOrientation_eq_of_card_eq_two K hs h2 ha hb h₁
    have i₀ : Fin (s.card - 1) := ⟨0, by omega⟩
    obtain ⟨t, ht, hct⟩ := (faceOrientation_eq_iff_of_card_eq_two K hs h2 ha hb h₁ c).1 hc i₀
    rw [hc]
    rcases c.orientation_eq_or_eq_neg
      (faceOrientationFor K (OrderDual.instLinearOrder K.vertices) hs) with h | h
    · obtain ⟨t', ht', hct'⟩ :=
        (@faceOrientation_eq_iff_of_card_eq_two E _ _ K (OrderDual.instLinearOrder K.vertices) s
          hs h2 b a hb ha h₁ c).1 h i₀
      have hsum : (t + t') • (b - a) = 0 := by
        rw [add_smul, ← hct, hct', ← smul_add]
        simp
      rcases smul_eq_zero.1 hsum with h0 | h0
      · linarith
      · exact absurd (sub_eq_zero.1 h0).symm hab
    · exact h
  classical
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 h2
  have ha : a ∈ ({a, b} : Finset E) := Finset.mem_insert_self a {b}
  have hb : b ∈ ({a, b} : Finset E) := Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
  have hne : faceVertex K hs ha ≠ faceVertex K hs hb := fun h => hab (congrArg Subtype.val h)
  rcases lt_or_gt_of_ne hne with h | h
  · exact aux ha hb h
  · exact aux hb ha h

/-- The two points `0` and `1` of the real line are affinely independent. -/
theorem affineIndependent_zero_one :
    AffineIndependent ℝ (fun x : ((({0, 1} : Finset ℝ)) : Set ℝ) => (x : ℝ)) := by
  have h0 : AffineIndependent ℝ ![(0 : ℝ), 1] := affineIndependent_of_ne ℝ zero_ne_one
  have hsub : ((({0, 1} : Finset ℝ)) : Set ℝ) ⊆ Set.range ![(0 : ℝ), 1] := by
    intro x hx
    have hx' : x = 0 ∨ x = 1 := by simpa using hx
    rcases hx' with rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
  exact h0.range.mono hsub

/-- The segment `[0, 1]` of the real line as a simplicial complex, with the vertices `0` and `1`
and one edge. -/
noncomputable def SimplicialComplex.unitSegment : Geometry.SimplicialComplex ℝ ℝ :=
  Geometry.SimplicialComplex.ofErase {s : Finset ℝ | s ⊆ {0, 1}}
    (fun s hs => by
      have hs' : s ⊆ {0, 1} := hs
      exact affineIndependent_zero_one.mono (Finset.coe_subset.2 hs'))
    (fun s t hts hs => by
      have hs' : s ⊆ {0, 1} := hs
      have ht' : t ⊆ {0, 1} := Finset.Subset.trans hts hs'
      exact ht')
    (fun s hs t ht => by
      have hs' : s ⊆ {0, 1} := hs
      have ht' : t ⊆ {0, 1} := ht
      have h : AffineIndependent ℝ ((↑) : ({0, 1} : Finset ℝ) → ℝ) := affineIndependent_zero_one
      exact (h.convexHull_inter hs' ht').symm.subset)

/-- The faces of the unit segment are the non-empty sets of its end points. -/
theorem SimplicialComplex.mem_faces_unitSegment {s : Finset ℝ} :
    s ∈ SimplicialComplex.unitSegment.faces ↔ s.Nonempty ∧ s ⊆ {0, 1} := by
  change (s ⊆ {0, 1} ∧ s ≠ ∅) ↔ _
  rw [Finset.nonempty_iff_ne_empty]
  exact and_comm

/-- The two vertices of the unit segment span it. -/
theorem pair_mem_faces_unitSegment :
    ({0, 1} : Finset ℝ) ∈ SimplicialComplex.unitSegment.faces :=
  SimplicialComplex.mem_faces_unitSegment.2 ⟨Finset.insert_nonempty 0 {1}, subset_rfl⟩

/-- Example. On the segment `[0, 1]` of the real line, its vertices `0 < 1` in the order of the
line, the positively oriented bases of the tangent line are the positive numbers: the segment
has the standard orientation of the line. -/
theorem faceOrientation_unitSegment_eq_iff
    (c : Basis (Fin (({0, 1} : Finset ℝ).card - 1)) ℝ
      (vectorSpan ℝ ((({0, 1} : Finset ℝ)) : Set ℝ))) :
    SimplicialComplex.unitSegment.faceOrientation pair_mem_faces_unitSegment = c.orientation ↔
      ∀ i, 0 < (c i : ℝ) := by
  rw [faceOrientation_eq_iff_of_card_eq_two SimplicialComplex.unitSegment
    pair_mem_faces_unitSegment (Finset.card_pair zero_ne_one) (Finset.mem_insert_self 0 {1})
    (Finset.mem_insert_of_mem (Finset.mem_singleton_self 1)) (Subtype.mk_lt_mk.2 zero_lt_one)]
  refine forall_congr' fun i => ⟨?_, fun hi => ⟨_, hi, by simp⟩⟩
  rintro ⟨t, ht, hct⟩
  rw [hct]
  simpa using ht

/-- Example. On the segment `[0, 1]` of the real line with its vertices in the order opposite to
that of the line, so that `1` comes before `0`, the positively oriented bases of the tangent line
are the negative numbers: the segment has the orientation opposite to the standard one. -/
theorem faceOrientationFor_unitSegment_orderDual_eq_iff
    (c : Basis (Fin (({0, 1} : Finset ℝ).card - 1)) ℝ
      (vectorSpan ℝ ((({0, 1} : Finset ℝ)) : Set ℝ))) :
    faceOrientationFor SimplicialComplex.unitSegment
        (OrderDual.instLinearOrder SimplicialComplex.unitSegment.vertices)
        pair_mem_faces_unitSegment = c.orientation ↔ ∀ i, (c i : ℝ) < 0 := by
  have h : faceVertex SimplicialComplex.unitSegment pair_mem_faces_unitSegment
        (Finset.mem_insert_self 0 {1}) <
      faceVertex SimplicialComplex.unitSegment pair_mem_faces_unitSegment
        (Finset.mem_insert_of_mem (Finset.mem_singleton_self 1)) :=
    Subtype.mk_lt_mk.2 zero_lt_one
  unfold faceOrientationFor
  rw [@faceOrientation_eq_iff_of_card_eq_two ℝ _ _
    SimplicialComplex.unitSegment (OrderDual.instLinearOrder SimplicialComplex.unitSegment.vertices)
    _ pair_mem_faces_unitSegment (Finset.card_pair zero_ne_one) 1 0
    (Finset.mem_insert_of_mem (Finset.mem_singleton_self 1)) (Finset.mem_insert_self 0 {1}) h]
  refine forall_congr' fun i => ⟨?_, fun hi => ⟨-(c i : ℝ), by linarith, by simp⟩⟩
  rintro ⟨t, ht, hct⟩
  rw [hct]
  simpa using ht

end FaceOrientation

end OrientedTriangulationSanity
