/-
Tests for ideal triangles, glued spaces of triangles and ideal triangulations.
-/
import Canon.Surface.IdealTriangulation
import Canon.AlgebraicTopology.EulerCharacteristic.Sanity
import Canon.Surface.IdealTriangulation.Witnesses.Disc
import Canon.Surface.IdealTriangulation.Witnesses.FoldedDisc
import Canon.Surface.IdealTriangulation.Witnesses.Triangle
import Canon.Surface.IdealTriangulation.Witnesses.Square
import Canon.Lemmas.Surface.IdealRealization.BoundaryComponents
import Canon.Lemmas.Surface.IdealRealization.EulerCharacteristic

/-!
# Tests for ideal triangulations

* The ideal triangle: which points it contains, the closed triangle minus its vertices, convex,
  not compact, every point on at most one side; it is homeomorphic to the closed disc minus three
  points of its boundary circle, the sides going to the circle.
* The glued space: sides with the same label are identified with opposite directions and nothing
  else is identified; a point has at most two preimages.
* Ideal triangulations: the triangle, the square without corners and a folded triangle (the disc
  minus its centre and a point of its circle) as examples, compact spaces as non-examples, the
  faces cover, the edges are disjoint arcs, the count of sides, the parameter along a side.
* A triangulated space is a surface with boundary, and the boundary of the glued space of
  triangles is the union of the boundary edges; the pattern of the once-punctured torus gives a
  surface without boundary.
* The Euler characteristic of a triangulated space is the number of edges minus twice the number
  of faces, so that a triangulation with `d` boundary edges has `-3 χ(S) + 2 d` edges and
  `-2 χ(S) + d` faces, counted as labels or as subsets of the surface; the values `1`, `1`, `-1`
  for the triangle, the square and the once-punctured torus, with their three, four and no
  boundary edges, and `0` for the folded triangle.
* The boundary of a triangulated surface, in the topological sense, is the union of the boundary
  edges, which are its connected components: `d` is the number of components of the boundary, and
  all ideal triangulations of a surface have the same numbers of edges and of faces.  A
  contractible triangulated surface has at least three boundary components.  The plane and the
  open annulus (the sphere minus one or two points), the closed half-plane and the closed strip
  (the disc minus one or two points of its circle: the monogon and the bigon) have no ideal
  triangulation.
-/

namespace Surface

namespace IdealTriangulationSanity

/-! ### The ideal triangle -/

/-- The barycentre lies in the ideal triangle. -/
theorem barycentre_mem : (![1 / 3, 1 / 3, 1 / 3] : Fin 3 → ℝ) ∈ idealTriangle := by
  rw [mem_idealTriangle_iff]
  refine ⟨fun i => ?_, by simp; norm_num, fun i => ?_⟩ <;> fin_cases i <;> simp

/-- The midpoint of a side lies in the ideal triangle: the sides are not removed. -/
theorem midpoint_mem : (![1 / 2, 1 / 2, 0] : Fin 3 → ℝ) ∈ idealTriangle := by
  rw [mem_idealTriangle_iff]
  refine ⟨fun i => ?_, by simp; norm_num, fun i => ?_⟩ <;> fin_cases i <;> simp

/-- The midpoint of the vertices `1` and `2` lies in the ideal triangle. -/
theorem midpoint_one_mem : (![0, 1 / 2, 1 / 2] : Fin 3 → ℝ) ∈ idealTriangle := by
  refine ⟨⟨fun i => ?_, ?_⟩, fun i => ?_⟩
  · fin_cases i <;> simp
  · simp [Fin.sum_univ_three]; norm_num
  · fin_cases i <;> simp

/-- The midpoint of the vertices `2` and `0` lies in the ideal triangle. -/
theorem midpoint_two_mem : (![1 / 2, 0, 1 / 2] : Fin 3 → ℝ) ∈ idealTriangle := by
  refine ⟨⟨fun i => ?_, ?_⟩, fun i => ?_⟩
  · fin_cases i <;> simp
  · simp [Fin.sum_univ_three]; norm_num
  · fin_cases i <;> simp

/-- The three vertices are removed. -/
theorem vertex_notMem (i : Fin 3) : (Pi.single i 1 : Fin 3 → ℝ) ∉ idealTriangle :=
  fun h => h.2 i (by simp)

/-- A point with a negative coordinate is outside. -/
theorem outside_notMem : (![2, -1, 0] : Fin 3 → ℝ) ∉ idealTriangle := fun h => by
  have := idealTriangle_nonneg h 1
  norm_num at this

/-- The ideal triangle is the closed triangle minus its three vertices. -/
theorem idealTriangle_eq :
    idealTriangle =
      stdSimplex ℝ (Fin 3) \ Set.range fun i : Fin 3 => (Pi.single i 1 : Fin 3 → ℝ) := by
  ext x
  constructor
  · rintro ⟨hx, h1⟩
    refine ⟨hx, ?_⟩
    rintro ⟨i, rfl⟩
    exact h1 i (by simp)
  · rintro ⟨hx, h1⟩
    refine ⟨hx, fun i hi => h1 ⟨i, ?_⟩⟩
    have hsum := hx.2
    have h0 := hx.1
    rw [Fin.sum_univ_three] at hsum
    funext j
    have a := h0 0; have b := h0 1; have c := h0 2
    fin_cases i <;> fin_cases j <;> simp at hi ⊢ <;> linarith

/-- The ideal triangle is convex. -/
theorem convex_idealTriangle : Convex ℝ idealTriangle := by
  intro x hx y hy a b ha hb hab
  refine ⟨convex_stdSimplex ℝ (Fin 3) hx.1 hy.1 ha hb hab, fun i => ne_of_lt ?_⟩
  have hx1 := idealTriangle_lt_one hx i
  have hy1 := idealTriangle_lt_one hy i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rcases eq_or_lt_of_le ha with rfl | ha'
  · have : b = 1 := by linarith
    subst this
    simpa using hy1
  · nlinarith

/-- A point of the ideal triangle lies on at most one side: the sides are disjoint open
segments, since their common end points are removed. -/
theorem side_unique' {x : Fin 3 → ℝ} (hx : x ∈ idealTriangle) {j k : Fin 3}
    (hj : x (j + 2) = 0) (hk : x (k + 2) = 0) : j = k :=
  side_unique hx hj hk

/-- The side `k` of the ideal triangle is an open interval: its points are given by a parameter
`0 < t < 1`, the point at the parameter `t` having the coordinates `1 - t`, `t` and `0` at the
indices `k`, `k + 1` and `k + 2`. -/
theorem mem_side_iff (k : Fin 3) (x : Fin 3 → ℝ) :
    x ∈ idealTriangle ∧ x (k + 2) = 0 ↔
      ∃ t : ℝ, 0 < t ∧ t < 1 ∧ x k = 1 - t ∧ x (k + 1) = t ∧ x (k + 2) = 0 := by
  constructor
  · rintro ⟨hx, h0⟩
    have hsum := idealTriangle_sum hx k
    have hpos := idealTriangle_pos_of_side hx h0
    exact ⟨x (k + 1), hpos.2, idealTriangle_lt_one hx _, by linarith, rfl, h0⟩
  · rintro ⟨t, ht0, ht1, hk, hk1, hk2⟩
    have hx : x = sideAt k t := by
      refine fin3_ext_cyclic k ?_ ?_ ?_
      · rw [hk, sideAt_self]
      · rw [hk1, sideAt_add_one]
      · rw [hk2, sideAt_add_two]
    exact ⟨hx ▸ sideAt_mem k ht0 ht1, hk2⟩

/-- The boundary of the ideal triangle is the union of its three sides: a point with a vanishing
coordinate lies on exactly one side. -/
theorem existsUnique_side {x : Fin 3 → ℝ} (hx : x ∈ idealTriangle) {i : Fin 3} (h : x i = 0) :
    ∃! k : Fin 3, x (k + 2) = 0 := by
  obtain ⟨k, hk⟩ := exists_side_of_eq_zero h
  exact ⟨k, hk, fun j hj => side_unique hx hj hk⟩

/-- The ideal triangle is not compact: the vertices are missing. -/
theorem not_compactSpace_idealTriangle : ¬ CompactSpace idealTriangle :=
  IdealTriangulation.triangle.not_compactSpace

/-- The ideal triangle is a closed disc with three points of its boundary circle taken away: there
is a homeomorphism from it onto the closed unit disc minus the three points `(1, 0)`,
`(-3/5, 4/5)` and `(-3/5, -4/5)` of the unit circle, under which exactly the points of the three
sides go to the boundary circle. -/
theorem exists_homeomorph_disc_compl :
    ∃ h : idealTriangle ≃ₜ ↥({y : Manifold.ClosedBall 2 | (y.val 0 = 1 ∧ y.val 1 = 0) ∨
        (y.val 0 = -(3 / 5) ∧ y.val 1 = 4 / 5) ∨ (y.val 0 = -(3 / 5) ∧ y.val 1 = -(4 / 5))}ᶜ),
      ∀ x : idealTriangle,
        ‖(h x).1.val‖ = 1 ↔ ∃ k : Fin 3, (x : Fin 3 → ℝ) (k + 2) = 0 := by
  refine ⟨MarkedDisc.triangleHomeomorph, fun x => ?_⟩
  change ‖(MarkedDisc.toDisc (toSimplex x)).val‖ = 1 ↔ _
  rw [MarkedDisc.norm_toDisc_eq_one_iff, mul_eq_zero, mul_eq_zero]
  constructor
  · rintro ((h | h) | h)
    · exact ⟨1, h⟩
    · exact ⟨2, h⟩
    · exact ⟨0, h⟩
  · rintro ⟨k, h⟩
    fin_cases k
    · exact Or.inr h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)

/-! ### The glued space -/

section Glued

variable {F E : Type*} (side : F → Fin 3 → E)

/-- Sides with the same label are glued with opposite directions: the point at the distance `t`
from the first vertex of one side is identified with the point at the distance `t` from the last
vertex of the other side. -/
theorem mk_eq_mk_of_opposite {f f' : F} {k l : Fin 3} (hne : (f, k) ≠ (f', l))
    (hs : side f k = side f' l) {x y : idealTriangle}
    (hx : (x : Fin 3 → ℝ) (k + 2) = 0) (hy : (y : Fin 3 → ℝ) (l + 2) = 0)
    (h : (y : Fin 3 → ℝ) l = (x : Fin 3 → ℝ) (k + 1)) :
    IdealRealization.mk side f x = IdealRealization.mk side f' y := by
  refine IdealRealization.mk_eq_mk_of_glued ⟨k, l, hne, hs, hx, hy, h, ?_⟩
  have h1 := idealTriangle_sum x.2 k
  have h2 := idealTriangle_sum y.2 l
  simp only at h1 h2 ⊢
  linarith

/-- Nothing else is identified: when no label is carried by three sides, two points of the
triangles give the same point of the glued space only if they are equal or lie on two different
sides with the same label, at positions that correspond under the reversal of direction. -/
theorem mk_eq_mk_iff (hle : ∀ p q r : F × Fin 3, side p.1 p.2 = side q.1 q.2 →
      side q.1 q.2 = side r.1 r.2 → p = q ∨ q = r ∨ p = r) {f f' : F} {x y : idealTriangle} :
    IdealRealization.mk side f x = IdealRealization.mk side f' y ↔
      (f = f' ∧ x = y) ∨ ∃ k l : Fin 3, (f, k) ≠ (f', l) ∧ side f k = side f' l ∧
        (x : Fin 3 → ℝ) (k + 2) = 0 ∧ (y : Fin 3 → ℝ) (l + 2) = 0 ∧
        (y : Fin 3 → ℝ) l = (x : Fin 3 → ℝ) (k + 1) := by
  rw [IdealRealization.mk_eq_mk_iff hle]
  constructor
  · rintro (h | ⟨k, l, hne, hs, hx, hy, h1, -⟩)
    · exact Or.inl h
    · exact Or.inr ⟨k, l, hne, hs, hx, hy, h1⟩
  · rintro (h | ⟨k, l, hne, hs, hx, hy, h1⟩)
    · exact Or.inl h
    · refine Or.inr ⟨k, l, hne, hs, hx, hy, h1, ?_⟩
      have h1 := idealTriangle_sum x.2 k
      have h2 := idealTriangle_sum y.2 l
      simp only at h1 h2 ⊢
      linarith

/-- If all sides carry different labels, nothing is glued: in particular no side is folded onto
itself. -/
theorem mk_injective_of_injective (hside : Function.Injective fun p : F × Fin 3 => side p.1 p.2)
    {f f' : F} {x y : idealTriangle}
    (h : IdealRealization.mk side f x = IdealRealization.mk side f' y) : f = f' ∧ x = y := by
  have hle : SideLeTwo side := fun p q r hpq _ => Or.inl (hside hpq)
  rcases (IdealRealization.mk_eq_mk_iff hle).1 h with h | ⟨k, l, hne, hs, -⟩
  · exact h
  · exact absurd (hside (a₁ := (f, k)) (a₂ := (f', l)) hs) hne

/-- A point in the interior of a triangle is identified with no other point. -/
theorem eq_of_mk_eq_mk_of_pos {f f' : F} {x y : idealTriangle}
    (hx : ∀ i, 0 < (x : Fin 3 → ℝ) i)
    (h : IdealRealization.mk side f x = IdealRealization.mk side f' y) : f = f' ∧ x = y := by
  have h' : Relation.EqvGen (SideGlued side) ⟨f, x⟩ ⟨f', y⟩ := Quot.eqvGen_exact h
  have key : ∀ p q : (_ : F) × idealTriangle, Relation.EqvGen (SideGlued side) p q →
      ((∀ i, 0 < (p.2 : Fin 3 → ℝ) i) ∨ ∀ i, 0 < (q.2 : Fin 3 → ℝ) i) → p = q := by
    intro p q hpq
    induction hpq with
    | rel a b hab =>
      rintro (h | h)
      · obtain ⟨k, -, -, -, h0, -⟩ := hab
        exact absurd h0 (h (k + 2)).ne'
      · obtain ⟨-, l, -, -, -, h0, -⟩ := hab
        exact absurd h0 (h (l + 2)).ne'
    | refl a => exact fun _ => rfl
    | symm a b _ ih => exact fun h => (ih h.symm).symm
    | trans a b c _ _ ih1 ih2 =>
      rintro (h | h)
      · have e := ih1 (Or.inl h)
        subst e
        exact ih2 (Or.inl h)
      · have e := ih2 (Or.inr h)
        subst e
        exact ih1 (Or.inr h)
  have e := key _ _ h' (Or.inl hx)
  rw [Sigma.mk.injEq] at e
  exact ⟨e.1, eq_of_heq e.2⟩

/-- Every point of the glued space comes from a point of a triangle, and the inclusions of the
triangles are continuous. -/
theorem exists_mk_and_continuous :
    (∀ z : IdealRealization side, ∃ f x, IdealRealization.mk side f x = z) ∧
      ∀ f, Continuous (IdealRealization.mk side f) :=
  ⟨IdealRealization.exists_rep, IdealRealization.continuous_mk side⟩

/-- The glued space of a non-empty family of triangles is not compact: the vertices are
missing. -/
theorem not_compactSpace_idealRealization [Nonempty F] : ¬ CompactSpace (IdealRealization side) :=
  IdealRealization.not_compactSpace

end Glued

/-- The glued space of a single triangle with three different edges is the ideal triangle
itself. -/
theorem triangle_homeomorph :
    ∃ h : IdealRealization (fun (_ : Unit) (k : Fin 3) => k) ≃ₜ idealTriangle,
      ∀ x, h (IdealRealization.mk _ () x) = x :=
  ⟨IdealTriangulation.triangle.toHomeomorph, fun _ => rfl⟩

/-- Two triangles glued along one side give the unit square without its corners, the two
triangles lying below and above the diagonal. -/
theorem square_homeomorph :
    ∃ h : IdealRealization IdealTriangulation.squareSide ≃ₜ
        (IdealTriangulation.squareCornersᶜ : Set (unitInterval × unitInterval)),
      ∀ f x, (h (IdealRealization.mk _ f x) : unitInterval × unitInterval) =
        IdealTriangulation.squareMap f (toSimplex x) :=
  ⟨IdealTriangulation.square.toHomeomorph, fun _ _ => rfl⟩

/-! ### Ideal triangulations: general properties -/

section TriangulationB

variable {S F E : Type*} [TopologicalSpace S] (T : IdealTriangulation S F E)

/-- The characteristic maps of the faces are continuous. -/
theorem continuous_faceMap (f : F) : Continuous (T.faceMap f) :=
  T.continuous_faceMap f

/-- The faces cover the surface. -/
theorem iUnion_faceSet : ⋃ f, T.faceSet f = Set.univ :=
  T.iUnion_faceSet

/-- The characteristic map of a face is injective on the interior of the triangle, and the
interiors of different faces are disjoint. -/
theorem faceMap_eq_of_pos {f f' : F} {x x' : idealTriangle}
    (hx : ∀ i, 0 < (x : Fin 3 → ℝ) i) (h : T.faceMap f x = T.faceMap f' x') :
    f = f' ∧ x = x' :=
  T.eq_of_faceMap_eq_of_pos hx h

/-- The characteristic map of a face is injective exactly when the face is not folded, that is,
when its three sides lie on three different edges: if the map of a triangle into the surface is
not an embedding, two sides of that triangle are glued to each other. -/
theorem faceMap_injective_iff (f : F) :
    Function.Injective (T.faceMap f) ↔ Function.Injective (T.side f) :=
  T.faceMap_injective_iff f

/-- A point of the surface is the image of at most two points of the triangles: edges are sides
at most twice. -/
theorem preimage_le_two {p q r : (_ : F) × idealTriangle}
    (hpq : T.faceMap p.1 p.2 = T.faceMap q.1 q.2) (hqr : T.faceMap q.1 q.2 = T.faceMap r.1 r.2) :
    p = q ∨ q = r ∨ p = r :=
  T.preimage_le_two hpq hqr

/-- There are finitely many edges. -/
theorem finite_edges (T : IdealTriangulation S F E) : Finite E :=
  T.finite_edges

/-- Counting the sides of the faces: three times the number of faces is twice the number of
interior edges plus the number of boundary edges. -/
theorem three_mul_card_faces :
    3 * Nat.card F =
      2 * Nat.card {e : E // ¬ T.IsBoundaryEdge e} + Nat.card {e : E // T.IsBoundaryEdge e} :=
  T.three_mul_card_faces

/-- Every edge is a non-empty subset of the surface. -/
theorem edgeSet_nonempty (e : E) : (T.edgeSet e).Nonempty :=
  T.edgeSet_nonempty e

/-- Different edges are disjoint. -/
theorem edgeSet_disjoint {e e' : E} (h : e ≠ e') : Disjoint (T.edgeSet e) (T.edgeSet e') :=
  T.edgeSet_disjoint h

/-- The image of the side `k` of the face `f` lies on the edge that labels this side: the side
`k` is the one opposite to the vertex `k + 2`. -/
theorem faceMap_mem_edgeSet {f : F} {k : Fin 3} {x : idealTriangle}
    (hx : (x : Fin 3 → ℝ) (k + 2) = 0) : T.faceMap f x ∈ T.edgeSet (T.side f k) :=
  T.faceMap_mem_edgeSet hx

/-- The interior of a face meets no edge. -/
theorem faceMap_notMem_edgeSet_of_pos {f : F} {x : idealTriangle}
    (hx : ∀ i, 0 < (x : Fin 3 → ℝ) i) (e : E) : T.faceMap f x ∉ T.edgeSet e :=
  T.faceMap_notMem_edgeSet_of_pos hx e

/-- Values of the edges in barycentric coordinates: in a face the midpoint of the vertices `0`
and `1` lies on the edge of the side `0` and on no other edge, the midpoint of the vertices `1`
and `2` on the edge of the side `1` only, and the midpoint of the vertices `2` and `0` on the
edge of the side `2` only. -/
theorem faceMap_midpoint_mem_edgeSet_iff (f : F) (e : E) :
    (T.faceMap f ⟨![1 / 2, 1 / 2, 0], midpoint_mem⟩ ∈ T.edgeSet e ↔ T.side f 0 = e) ∧
      (T.faceMap f ⟨![0, 1 / 2, 1 / 2], midpoint_one_mem⟩ ∈ T.edgeSet e ↔ T.side f 1 = e) ∧
      (T.faceMap f ⟨![1 / 2, 0, 1 / 2], midpoint_two_mem⟩ ∈ T.edgeSet e ↔ T.side f 2 = e) := by
  have key : ∀ (k : Fin 3) (x : idealTriangle), (x : Fin 3 → ℝ) (k + 2) = 0 →
      (T.faceMap f x ∈ T.edgeSet e ↔ T.side f k = e) := by
    intro k x hx
    have h : T.faceMap f x ∈ T.edgeSet (T.side f k) := T.faceMap_mem_edgeSet hx
    constructor
    · intro he
      by_contra hne
      exact Set.disjoint_left.1 (T.edgeSet_disjoint hne) h he
    · rintro rfl
      exact h
  exact ⟨key 0 _ (by simp), key 1 _ (by simp), key 2 _ (by simp)⟩

/-- An edge is a boundary edge exactly when each of its points is the image of one point of the
triangles only; the points of an interior edge have two preimages. -/
theorem isBoundaryEdge_iff_existsUnique (e : E) :
    T.IsBoundaryEdge e ↔
      ∀ s ∈ T.edgeSet e, ∃! p : (_ : F) × idealTriangle, T.faceMap p.1 p.2 = s :=
  T.isBoundaryEdge_iff_existsUnique e

/-- A space with an ideal triangulation with at least one face is not compact. -/
theorem not_compactSpace (T : IdealTriangulation S F E) [Nonempty F] : ¬ CompactSpace S :=
  T.not_compactSpace

/-- An ideal triangulation can be transported along a homeomorphism. -/
theorem nonempty_of_homeomorph (T : IdealTriangulation S F E) {S' : Type*}
    [TopologicalSpace S'] (h : S ≃ₜ S') : Nonempty (IdealTriangulation S' F E) :=
  ⟨T.congr h⟩

/-- The parameter of a point of a side lies strictly between `0` and `1`. -/
theorem isSidePoint_pos_lt_one {f : F} {k : Fin 3} {t : ℝ} {s : S} (h : T.IsSidePoint f k t s) :
    0 < t ∧ t < 1 :=
  h.pos_lt_one

/-- Every parameter strictly between `0` and `1` is taken at exactly one point of the side. -/
theorem existsUnique_isSidePoint (f : F) (k : Fin 3) {t : ℝ} (h0 : 0 < t) (h1 : t < 1) :
    ∃! s, T.IsSidePoint f k t s :=
  ⟨_, T.isSidePoint_faceMap_sideAt f k h0 h1, fun _ h =>
    h.eq (T.isSidePoint_faceMap_sideAt f k h0 h1)⟩

/-- A point of a side has only one parameter on that side. -/
theorem isSidePoint_param_eq {f : F} {k : Fin 3} {t t' : ℝ} {s : S} (h : T.IsSidePoint f k t s)
    (h' : T.IsSidePoint f k t' s) : t = t' :=
  h.param_eq h'

/-- The parameter increases from the vertex `k` to the vertex `k + 1`: the point at the parameter
`t` has barycentric coordinates `1 - t` at the vertex `k` and `t` at the vertex `k + 1`. -/
theorem isSidePoint_iff {f : F} {k : Fin 3} {t : ℝ} {s : S} :
    T.IsSidePoint f k t s ↔ ∃ x : idealTriangle, (x : Fin 3 → ℝ) k = 1 - t ∧
      (x : Fin 3 → ℝ) (k + 1) = t ∧ T.faceMap f x = s := by
  constructor
  · rintro ⟨x, h0, h1, hs⟩
    have := idealTriangle_sum x.2 k
    exact ⟨x, by linarith, h1, hs⟩
  · rintro ⟨x, h0, h1, hs⟩
    have := idealTriangle_sum x.2 k
    exact ⟨x, by linarith, h1, hs⟩

/-- The edge `e` consists of the points of the sides labelled `e`. -/
theorem mem_edgeSet_iff_isSidePoint {e : E} {s : S} :
    s ∈ T.edgeSet e ↔ ∃ f k t, T.side f k = e ∧ T.IsSidePoint f k t s :=
  IdealTriangulation.mem_edgeSet_iff_isSidePoint

/-- The two sides of an interior edge run in opposite directions: the point at the parameter `t`
of one of them is the point at the parameter `1 - t` of the other. -/
theorem isSidePoint_opposite {f f' : F} {k l : Fin 3} (hne : (f, k) ≠ (f', l))
    (hs : T.side f k = T.side f' l) {t : ℝ} {s : S} :
    T.IsSidePoint f k t s ↔ T.IsSidePoint f' l (1 - t) s := by
  refine ⟨fun h => h.opposite hne hs, fun h => ?_⟩
  have h' := h.opposite (f' := f) (l := k) (fun e => hne e.symm) hs.symm
  rwa [sub_sub_cancel] at h'

end TriangulationB

/-! ### Triangulated spaces are surfaces with boundary -/

section Surface

open scoped Manifold

variable {S F E : Type*} [TopologicalSpace S]

/-- A space with an ideal triangulation is a surface with boundary: it has an atlas of charts
with values in the closed half-plane. -/
theorem nonempty_chartedSpace (T : IdealTriangulation S F E) :
    Nonempty (ChartedSpace (EuclideanHalfSpace 2) S) :=
  have : Fact (SideLeTwo T.side) := ⟨T.side_le_two⟩
  ⟨T.toHomeomorph.chartedSpace⟩

/-- Every finite gluing pattern in which each edge is one or two sides is realised: the glued
space is triangulated by its own triangles. -/
theorem exists_of_pattern [Finite F] (side : F → Fin 3 → E) (hsurj : ∀ e, ∃ f k, side f k = e)
    (hle : ∀ p q r : F × Fin 3, side p.1 p.2 = side q.1 q.2 → side q.1 q.2 = side r.1 r.2 →
      p = q ∨ q = r ∨ p = r) :
    ∃ T : IdealTriangulation (IdealRealization side) F E,
      T.side = side ∧ ∀ f x, T.faceMap f x = IdealRealization.mk side f x :=
  ⟨IdealTriangulation.ofSide side hsurj hle, rfl, fun _ _ => rfl⟩

/-- The boundary of the glued space of ideal triangles, a surface with boundary through its
charts in the half-plane, is the union of the boundary edges of its triangulation by these
triangles. -/
theorem boundary_eq_iUnion_edgeSet {side : F → Fin 3 → E} [hs : Fact (SideLeTwo side)]
    (T : IdealTriangulation (IdealRealization side) F E) (hside : T.side = side)
    (hmap : ∀ f x, T.faceMap f x = IdealRealization.mk side f x) :
    (𝓡∂ 2).boundary (IdealRealization side) = ⋃ e ∈ {e | T.IsBoundaryEdge e}, T.edgeSet e := by
  rw [IdealRealization.boundary_eq]
  ext z
  simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
  constructor
  · rintro ⟨g, x, j, rfl, hx, hb⟩
    refine ⟨T.side g j, ⟨(g, j), rfl, fun q hq => ?_⟩, g, j, x, rfl, hx, hmap g x⟩
    exact hb q (by rw [← hside]; exact hq)
  · rintro ⟨e, ⟨p, hp, huniq⟩, f, k, x, hk, hx, rfl⟩
    refine ⟨f, x, k, (hmap f x).symm, hx, fun q hq => ?_⟩
    have h1 : T.side q.1 q.2 = e := by
      rw [← hk, hside]
      exact hq
    exact (huniq q h1).trans (huniq (f, k) hk).symm

/-- Two triangles with the sides `0, 1, 2` each, glued in pairs (the gluing pattern of the
once-punctured torus), give a triangulated surface without boundary: no edge is a boundary edge
and the boundary of the glued space is empty. -/
theorem torusPattern_boundary_eq_empty :
    ∃ (_ : Fact (SideLeTwo (![![0, 1, 2], ![0, 1, 2]] : Fin 2 → Fin 3 → Fin 3)))
      (T : IdealTriangulation (IdealRealization (![![0, 1, 2], ![0, 1, 2]] : Fin 2 → Fin 3 → Fin 3))
        (Fin 2) (Fin 3)),
      T.side = ![![0, 1, 2], ![0, 1, 2]] ∧ (∀ e, ¬ T.IsBoundaryEdge e) ∧
        (𝓡∂ 2).boundary (IdealRealization (![![0, 1, 2], ![0, 1, 2]] : Fin 2 → Fin 3 → Fin 3)) =
          ∅ := by
  have hle : SideLeTwo (![![0, 1, 2], ![0, 1, 2]] : Fin 2 → Fin 3 → Fin 3) := by
    unfold SideLeTwo
    decide
  have : Fact (SideLeTwo (![![0, 1, 2], ![0, 1, 2]] : Fin 2 → Fin 3 → Fin 3)) := ⟨hle⟩
  obtain ⟨T, hside, hmap⟩ := exists_of_pattern (![![0, 1, 2], ![0, 1, 2]] : Fin 2 → Fin 3 → Fin 3)
    (by decide) hle
  have hpat : ∀ (f : Fin 2) (e : Fin 3),
      (![![0, 1, 2], ![0, 1, 2]] : Fin 2 → Fin 3 → Fin 3) f e = e := by
    decide
  have hb : ∀ e, ¬ T.IsBoundaryEdge e := by
    rintro e ⟨p, -, huniq⟩
    have h : ∀ f : Fin 2, T.side f e = e := by
      intro f
      rw [hside]
      exact hpat f e
    have h0 := huniq (0, e) (h 0)
    have h1 := huniq (1, e) (h 1)
    have h01 : (0 : Fin 2) = 1 := congrArg Prod.fst (h0.trans h1.symm)
    exact absurd h01 (by decide)
  refine ⟨⟨hle⟩, T, hside, hb, ?_⟩
  rw [boundary_eq_iUnion_edgeSet T hside hmap]
  ext z
  simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop, Set.mem_empty_iff_false, iff_false]
  rintro ⟨e, he, -⟩
  exact hb e he

end Surface

/-! ### Examples and non-examples -/

open IdealTriangulation

/-- The ideal triangle is triangulated by itself: the face map is the identity. -/
theorem triangle_faceMap (x : idealTriangle) : triangle.faceMap () x = x :=
  rfl

/-- The three sides of the ideal triangle are three boundary edges. -/
theorem triangle_isBoundaryEdge (e : Fin 3) : triangle.IsBoundaryEdge e :=
  ⟨((), e), rfl, fun _ hp => Prod.ext rfl hp⟩

/-- The edge `k` of the ideal triangle is its side `k`, opposite to the vertex `k + 2`. -/
theorem triangle_edgeSet (k : Fin 3) :
    triangle.edgeSet k = {x : idealTriangle | (x : Fin 3 → ℝ) (k + 2) = 0} := by
  ext x
  constructor
  · rintro ⟨f, l, y, hl, hy, rfl⟩
    obtain rfl : l = k := hl
    exact hy
  · intro hx
    exact ⟨(), k, x, rfl, hx, rfl⟩

/-- On the ideal triangle triangulated by itself the midpoint of the vertices `0` and `1` lies
on the edge `0` and not on the edges `1` and `2`. -/
theorem triangle_midpoint_mem_edgeSet_iff (e : Fin 3) :
    (⟨![1 / 2, 1 / 2, 0], midpoint_mem⟩ : idealTriangle) ∈ triangle.edgeSet e ↔ e = 0 := by
  have h := (faceMap_midpoint_mem_edgeSet_iff triangle () e).1
  rw [triangle_faceMap] at h
  exact h.trans eq_comm

/-- The faces of the square cut along its diagonal: the face `0` lies below the diagonal and the
face `1` above it. -/
theorem square_faceMap (x : idealTriangle) :
    ((square.faceMap 0 x : unitInterval × unitInterval).1 : ℝ) =
        (x : Fin 3 → ℝ) 1 + (x : Fin 3 → ℝ) 2 ∧
      ((square.faceMap 0 x : unitInterval × unitInterval).2 : ℝ) = (x : Fin 3 → ℝ) 2 ∧
      ((square.faceMap 1 x : unitInterval × unitInterval).1 : ℝ) = (x : Fin 3 → ℝ) 1 ∧
      ((square.faceMap 1 x : unitInterval × unitInterval).2 : ℝ) =
        (x : Fin 3 → ℝ) 1 + (x : Fin 3 → ℝ) 2 :=
  ⟨(squareMap_zero _).1, (squareMap_zero _).2, (squareMap_one _).1, (squareMap_one _).2⟩

/-- In the square cut along its diagonal the diagonal is the only interior edge: the four sides
of the square are boundary edges. -/
theorem square_isBoundaryEdge (e : Fin 5) : square.IsBoundaryEdge e ↔ e ≠ 0 := by
  have h : ∀ e : Fin 5, square.IsBoundaryEdge e ↔
      ∃! p : Fin 2 × Fin 3, squareSide p.1 p.2 = e := fun _ => Iff.rfl
  rw [h]
  unfold ExistsUnique
  revert e
  decide

/-- The edges of the square cut along its diagonal, as subsets of the square without its
corners: the edge `0` is the diagonal, the edges `1`, `2`, `3`, `4` are the bottom, the right
side, the top and the left side. -/
theorem square_edgeSet_eq :
    square.edgeSet 0 = {p : (squareCornersᶜ : Set (unitInterval × unitInterval)) |
        ((p : unitInterval × unitInterval).1 : ℝ) = ((p : unitInterval × unitInterval).2 : ℝ)} ∧
      square.edgeSet 1 = {p : (squareCornersᶜ : Set (unitInterval × unitInterval)) |
        ((p : unitInterval × unitInterval).2 : ℝ) = 0} ∧
      square.edgeSet 2 = {p : (squareCornersᶜ : Set (unitInterval × unitInterval)) |
        ((p : unitInterval × unitInterval).1 : ℝ) = 1} ∧
      square.edgeSet 3 = {p : (squareCornersᶜ : Set (unitInterval × unitInterval)) |
        ((p : unitInterval × unitInterval).2 : ℝ) = 1} ∧
      square.edgeSet 4 = {p : (squareCornersᶜ : Set (unitInterval × unitInterval)) |
        ((p : unitInterval × unitInterval).1 : ℝ) = 0} :=
  ⟨square_edgeSet 0, square_edgeSet 1, square_edgeSet 2, square_edgeSet 3, square_edgeSet 4⟩

/-- The compact square, corners included, has no ideal triangulation with two faces. -/
theorem not_nonempty_closed_square :
    ¬ Nonempty (IdealTriangulation (unitInterval × unitInterval) (Fin 2) (Fin 5)) :=
  fun ⟨T⟩ => T.not_compactSpace inferInstance

/-- The closed triangle, vertices included, is not triangulated by one ideal triangle. -/
theorem not_nonempty_closed_triangle :
    ¬ Nonempty (IdealTriangulation (stdSimplex ℝ (Fin 3)) Unit (Fin 3)) :=
  fun ⟨T⟩ => T.not_compactSpace inferInstance

/-- A folded triangle.  The closed unit disc minus its centre and the point `(-1, 0)` of its
circle is triangulated by a single triangle whose sides `1` and `2` carry the same label: they
are glued to each other, the midpoint of one going to the midpoint of the other, so that the face
map is not injective.  The remaining side is the only boundary edge. -/
theorem exists_folded_triangle :
    ∃ T : IdealTriangulation ↥({y : Manifold.ClosedBall 2 |
        (y.val 0 = 0 ∧ y.val 1 = 0) ∨ (y.val 0 = -1 ∧ y.val 1 = 0)}ᶜ) Unit (Fin 2),
      T.side () = ![0, 1, 1] ∧
      T.faceMap () ⟨![0, 1 / 2, 1 / 2], midpoint_one_mem⟩ =
        T.faceMap () ⟨![1 / 2, 0, 1 / 2], midpoint_two_mem⟩ ∧
      ¬ Function.Injective (T.faceMap ()) ∧ ∀ e, T.IsBoundaryEdge e ↔ e = 0 := by
  have heq : FoldedDisc.triangulation.faceMap () ⟨![0, 1 / 2, 1 / 2], midpoint_one_mem⟩ =
      FoldedDisc.triangulation.faceMap () ⟨![1 / 2, 0, 1 / 2], midpoint_two_mem⟩ := by
    rw [IdealTriangulation.faceMap_eq_faceMap_iff]
    refine Or.inr ⟨1, 2, by decide, rfl, ?_, ?_, ?_, ?_⟩ <;> simp
  refine ⟨FoldedDisc.triangulation, rfl, heq, fun hinj => ?_, fun e => ?_⟩
  · have h := congrArg (fun x : idealTriangle => (x : Fin 3 → ℝ) 0) (hinj heq)
    norm_num at h
  · change (∃! p : Unit × Fin 3, (![0, 1, 1] : Fin 3 → Fin 2) p.2 = e) ↔ e = 0
    constructor
    · rintro ⟨p, hp, huniq⟩
      by_contra he
      have he1 : e = 1 := by omega
      subst he1
      have h1 := huniq ((), 1) rfl
      have h2 := huniq ((), 2) rfl
      exact absurd (congrArg Prod.snd (h1.trans h2.symm)) (by decide)
    · rintro rfl
      refine ⟨((), 0), rfl, ?_⟩
      rintro ⟨⟨⟩, k⟩ hk
      fin_cases k
      · rfl
      · exact absurd hk (by decide)
      · exact absurd hk (by decide)

section Faces

variable {S F E : Type*} [TopologicalSpace S] (T : IdealTriangulation S F E)

/-- The characteristic map of a face takes its values in the face. -/
theorem faceMap_mem_faceSet (f : F) (x : idealTriangle) : T.faceMap f x ∈ T.faceSet f :=
  ⟨x, rfl⟩

/-- Every face is a non-empty subset of the surface. -/
theorem faceSet_nonempty (f : F) : (T.faceSet f).Nonempty :=
  ⟨_, faceMap_mem_faceSet T f ⟨_, barycentre_mem⟩⟩

/-- Every face is a closed subset of the surface. -/
theorem isClosed_faceSet (f : F) : IsClosed (T.faceSet f) := by
  have hQ : Topology.IsQuotientMap fun p : (_ : F) × idealTriangle => T.faceMap p.1 p.2 :=
    T.toHomeomorph.isQuotientMap.comp IdealRealization.isQuotientMap_mk
  rw [← hQ.isClosed_preimage, isClosed_sigma_iff]
  intro f'
  by_cases hf : f' = f
  · subst hf
    convert isClosed_univ
    exact Set.eq_univ_of_forall fun y => ⟨y, rfl⟩
  · have hset : Sigma.mk f' ⁻¹'
          ((fun p : (_ : F) × idealTriangle => T.faceMap p.1 p.2) ⁻¹' T.faceSet f) =
        ⋃ l ∈ {l : Fin 3 | ∃ k, T.side f k = T.side f' l},
          {y : idealTriangle | (y : Fin 3 → ℝ) (l + 2) = 0} := by
      ext y
      simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
      constructor
      · rintro ⟨x, hx⟩
        rcases T.faceMap_eq_faceMap_iff.1 hx with ⟨h, -⟩ | ⟨k, l, -, hs, -, hy, -, -⟩
        · exact absurd h.symm hf
        · exact ⟨l, ⟨k, hs⟩, hy⟩
      · rintro ⟨l, ⟨k, hs⟩, hy⟩
        have h1 : T.IsSidePoint f' l ((y : Fin 3 → ℝ) (l + 1)) (T.faceMap f' y) :=
          ⟨y, hy, rfl, rfl⟩
        obtain ⟨x, -, -, hx⟩ :=
          h1.opposite (f' := f) (l := k) (fun h => hf (congrArg Prod.fst h)) hs.symm
        exact ⟨x, hx⟩
    rw [hset]
    exact Set.Finite.isClosed_biUnion (Set.toFinite _) fun l _ =>
      isClosed_eq ((continuous_apply _).comp continuous_subtype_val) continuous_const

/-- A face contains its sides: the points of the side `k` of the face `f` lie in the face. -/
theorem isSidePoint_mem_faceSet {f : F} {k : Fin 3} {t : ℝ} {s : S} (h : T.IsSidePoint f k t s) :
    s ∈ T.faceSet f := by
  obtain ⟨x, -, -, rfl⟩ := h
  exact faceMap_mem_faceSet T f x

/-- Two different faces meet only along edges: a common point lies on an edge. -/
theorem faceSet_inter_subset_iUnion_edgeSet {f f' : F} (h : f ≠ f') :
    T.faceSet f ∩ T.faceSet f' ⊆ ⋃ e, T.edgeSet e := by
  rintro s ⟨⟨x, rfl⟩, ⟨x', hx'⟩⟩
  by_cases hpos : ∀ i, 0 < (x : Fin 3 → ℝ) i
  · exact absurd (faceMap_eq_of_pos T hpos hx'.symm).1 h
  · push Not at hpos
    obtain ⟨i, hi⟩ := hpos
    have h0 : (x : Fin 3 → ℝ) i = 0 := le_antisymm hi (idealTriangle_nonneg x.2 i)
    have hk : (x : Fin 3 → ℝ) (i + 1 + 2) = 0 := by
      have : i + 1 + 2 = i := by
        fin_cases i <;> rfl
      rw [this]
      exact h0
    exact Set.mem_iUnion.2 ⟨_, faceMap_mem_edgeSet T hk⟩

end Faces

/-- The single face of the ideal triangle is the whole triangle. -/
theorem triangle_faceSet : triangle.faceSet () = Set.univ :=
  Set.eq_univ_of_forall fun x => ⟨x, rfl⟩

/-- The face `0` of the square cut along its diagonal is the part of the square on or below the
diagonal. -/
theorem square_faceSet_zero :
    square.faceSet 0 = {p : (squareCornersᶜ : Set (unitInterval × unitInterval)) |
      ((p : unitInterval × unitInterval).2 : ℝ) ≤ ((p : unitInterval × unitInterval).1 : ℝ)} := by
  ext p
  constructor
  · rintro ⟨x, rfl⟩
    have h := square_faceMap x
    have h1 := idealTriangle_nonneg x.2 1
    simp only [Set.mem_ofPred_eq]
    rw [h.1, h.2.1]
    linarith
  · intro hp
    obtain ⟨⟨⟨u, hu0, hu1⟩, ⟨v, hv0, hv1⟩⟩, hc⟩ := p
    have hvu : v ≤ u := hp
    have hx : ![1 - u, u - v, v] ∈ idealTriangle := by
      rw [mem_idealTriangle_iff]
      refine ⟨fun i => ?_, by simp, fun i hi => hc ?_⟩
      · fin_cases i <;> simp <;> linarith
      · fin_cases i
        · have h0 : u = 0 := by simpa using hi
          exact ⟨Or.inl h0, Or.inl (by simp only; linarith)⟩
        · have h0 : u - v = 1 := by simpa using hi
          exact ⟨Or.inr (by simp only; linarith), Or.inl (by simp only; linarith)⟩
        · have h0 : v = 1 := by simpa using hi
          exact ⟨Or.inr (by simp only; linarith), Or.inr h0⟩
    refine ⟨⟨_, hx⟩, ?_⟩
    have h := square_faceMap ⟨_, hx⟩
    apply Subtype.ext
    apply Prod.ext
    · apply Subtype.ext
      rw [h.1]
      simp
    · apply Subtype.ext
      rw [h.2.1]
      simp

/-- The face `1` of the square cut along its diagonal is the part of the square on or above the
diagonal. -/
theorem square_faceSet_one :
    square.faceSet 1 = {p : (squareCornersᶜ : Set (unitInterval × unitInterval)) |
      ((p : unitInterval × unitInterval).1 : ℝ) ≤ ((p : unitInterval × unitInterval).2 : ℝ)} := by
  ext p
  constructor
  · rintro ⟨x, rfl⟩
    have h := square_faceMap x
    have h1 := idealTriangle_nonneg x.2 2
    simp only [Set.mem_ofPred_eq]
    rw [h.2.2.1, h.2.2.2]
    linarith
  · intro hp
    obtain ⟨⟨⟨u, hu0, hu1⟩, ⟨v, hv0, hv1⟩⟩, hc⟩ := p
    have huv : u ≤ v := hp
    have hx : ![1 - v, u, v - u] ∈ idealTriangle := by
      rw [mem_idealTriangle_iff]
      refine ⟨fun i => ?_, by simp, fun i hi => hc ?_⟩
      · fin_cases i <;> simp <;> linarith
      · fin_cases i
        · have h0 : v = 0 := by simpa using hi
          exact ⟨Or.inl (by simp only; linarith), Or.inl h0⟩
        · have h0 : u = 1 := by simpa using hi
          exact ⟨Or.inr h0, Or.inr (by simp only; linarith)⟩
        · have h0 : v - u = 1 := by simpa using hi
          exact ⟨Or.inl (by simp only; linarith), Or.inr (by simp only; linarith)⟩
    refine ⟨⟨_, hx⟩, ?_⟩
    have h := square_faceMap ⟨_, hx⟩
    apply Subtype.ext
    apply Prod.ext
    · apply Subtype.ext
      rw [h.2.2.1]
      simp
    · apply Subtype.ext
      rw [h.2.2.2]
      simp

/-- The two faces of the cut square meet exactly in the points of the diagonal, and neither face
is the whole square. -/
theorem square_faceSet_inter :
    square.faceSet 0 ∩ square.faceSet 1 =
      {p : (squareCornersᶜ : Set (unitInterval × unitInterval)) |
        ((p : unitInterval × unitInterval).1 : ℝ) = ((p : unitInterval × unitInterval).2 : ℝ)} := by
  rw [square_faceSet_zero, square_faceSet_one]
  ext p
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨h1, h2⟩
    exact le_antisymm h2 h1
  · intro h
    exact ⟨h.ge, h.le⟩

/-- The two faces of the cut square meet exactly along their common edge, the diagonal. -/
theorem square_faceSet_inter_eq_edgeSet :
    square.faceSet 0 ∩ square.faceSet 1 = square.edgeSet 0 := by
  rw [square_faceSet_inter]
  ext p
  simp only [Set.mem_ofPred_eq]
  constructor
  · intro hp
    have h0 : p ∈ square.faceSet 0 := by
      rw [square_faceSet_zero]
      exact hp.ge
    obtain ⟨x, rfl⟩ := h0
    have h := square_faceMap x
    rw [h.1, h.2.1] at hp
    have hx : (x : Fin 3 → ℝ) ((2 : Fin 3) + 2) = 0 := by
      have : ((2 : Fin 3) + 2) = 1 := rfl
      rw [this]
      linarith
    exact faceMap_mem_edgeSet square (f := 0) hx
  · rintro ⟨f, k, x, hk, hx, rfl⟩
    have h := square_faceMap x
    have hs : square.side f k = squareSide f k := rfl
    rw [hs] at hk
    fin_cases f <;> fin_cases k <;> simp [squareSide] at hk
    · have hx1 : (x : Fin 3 → ℝ) 1 = 0 := hx
      change ((square.faceMap 0 x : unitInterval × unitInterval).1 : ℝ) =
        ((square.faceMap 0 x : unitInterval × unitInterval).2 : ℝ)
      rw [h.1, h.2.1, hx1, zero_add]
    · have hx2 : (x : Fin 3 → ℝ) 2 = 0 := hx
      change ((square.faceMap 1 x : unitInterval × unitInterval).1 : ℝ) =
        ((square.faceMap 1 x : unitInterval × unitInterval).2 : ℝ)
      rw [h.2.2.1, h.2.2.2, hx2, add_zero]

/-! ### The Euler characteristic and the numbers of edges and faces -/

section Euler

universe u

open AlgebraicTopology

variable {S : Type u} [TopologicalSpace S] {F E : Type*}

/-- The Euler characteristic of a space with an ideal triangulation is the number of edges minus
twice the number of faces. -/
theorem eulerCharacteristic_eq (T : IdealTriangulation S F E) :
    eulerCharacteristic S = (Nat.card E : ℤ) - 2 * Nat.card F :=
  T.eulerCharacteristic_eq

/-- An ideal triangulation of a surface `S` with `d` boundary edges has `-3 χ(S) + 2 d` edges. -/
theorem card_edges_eq (T : IdealTriangulation S F E) :
    (Nat.card E : ℤ) =
      -3 * eulerCharacteristic S + 2 * Nat.card {e : E // T.IsBoundaryEdge e} :=
  T.card_edges_eq

/-- An ideal triangulation of a surface `S` with `d` boundary edges has `-2 χ(S) + d` faces. -/
theorem card_faces_eq (T : IdealTriangulation S F E) :
    (Nat.card F : ℤ) = -2 * eulerCharacteristic S + Nat.card {e : E // T.IsBoundaryEdge e} :=
  T.card_faces_eq

/-- Different edges are different arcs of the surface. -/
theorem edgeSet_injective (T : IdealTriangulation S F E) : Function.Injective T.edgeSet := by
  intro e e' h
  by_contra hne
  have hd := T.edgeSet_disjoint hne
  rw [h, disjoint_self, Set.bot_eq_empty] at hd
  exact (T.edgeSet_nonempty e').ne_empty hd

/-- Different faces are different subsets of the surface. -/
theorem faceSet_injective (T : IdealTriangulation S F E) : Function.Injective T.faceSet := by
  intro f f' h
  have hmem : T.faceMap f ⟨_, barycentre_mem⟩ ∈ T.faceSet f' := h ▸ ⟨_, rfl⟩
  obtain ⟨x', hx'⟩ := hmem
  exact (T.eq_of_faceMap_eq_of_pos (fun i => by fin_cases i <;> norm_num) hx'.symm).1

/-- The arcs `T.edgeSet e` of an ideal triangulation of a surface `S` with `d` boundary edges are
`-3 χ(S) + 2 d` in number. -/
theorem ncard_range_edgeSet (T : IdealTriangulation S F E) :
    ((Set.range T.edgeSet).ncard : ℤ) =
      -3 * eulerCharacteristic S + 2 * Nat.card {e : E // T.IsBoundaryEdge e} := by
  rw [← Set.image_univ, Set.ncard_image_of_injective _ (edgeSet_injective T), Set.ncard_univ]
  exact T.card_edges_eq

/-- The faces `T.faceSet f` of an ideal triangulation of a surface `S` with `d` boundary edges
are `-2 χ(S) + d` in number. -/
theorem ncard_range_faceSet (T : IdealTriangulation S F E) :
    ((Set.range T.faceSet).ncard : ℤ) =
      -2 * eulerCharacteristic S + Nat.card {e : E // T.IsBoundaryEdge e} := by
  rw [← Set.image_univ, Set.ncard_image_of_injective _ (faceSet_injective T), Set.ncard_univ]
  exact T.card_faces_eq

/-- When every side is glued to another one, so that there is no boundary edge, the number of
edges is `-3 χ(S)`. -/
theorem card_edges_eq_of_forall_not_isBoundaryEdge (T : IdealTriangulation S F E)
    (h : ∀ e, ¬ T.IsBoundaryEdge e) : (Nat.card E : ℤ) = -3 * eulerCharacteristic S := by
  have : IsEmpty {e : E // T.IsBoundaryEdge e} := ⟨fun e => h e.1 e.2⟩
  rw [T.card_edges_eq, Nat.card_of_isEmpty]
  simp

/-- A non-empty surface with an ideal triangulation with `d` boundary edges has
`χ(S) < d / 2`. -/
theorem two_mul_eulerCharacteristic_lt [Nonempty S] (T : IdealTriangulation S F E) :
    2 * eulerCharacteristic S < Nat.card {e : E // T.IsBoundaryEdge e} := by
  obtain ⟨s⟩ := ‹Nonempty S›
  obtain ⟨f, -, -⟩ := T.exists_faceMap_eq s
  have := T.finite_faces
  have : Nonempty F := ⟨f⟩
  have h : 0 < Nat.card F := Nat.card_pos
  have := T.card_faces_eq
  omega

/-- The ideal triangle has three edges and one face: its Euler characteristic is `1`. -/
theorem eulerCharacteristic_idealTriangle : eulerCharacteristic idealTriangle = 1 := by
  rw [triangle.eulerCharacteristic_eq]
  simp

/-- The square without its corners, cut by a diagonal, has five edges and two faces: its Euler
characteristic is `1`. -/
theorem eulerCharacteristic_square :
    eulerCharacteristic (squareCornersᶜ : Set (unitInterval × unitInterval)) = 1 := by
  rw [square.eulerCharacteristic_eq]
  simp

/-- The once-punctured torus, two triangles with the sides `0, 1, 2` each glued in pairs, has
three edges and two faces: its Euler characteristic is `-1`. -/
theorem eulerCharacteristic_torusPattern :
    eulerCharacteristic (IdealRealization (![![0, 1, 2], ![0, 1, 2]] : Fin 2 → Fin 3 → Fin 3))
      = -1 := by
  have hle : SideLeTwo (![![0, 1, 2], ![0, 1, 2]] : Fin 2 → Fin 3 → Fin 3) := by
    unfold SideLeTwo
    decide
  obtain ⟨T, -, -⟩ := exists_of_pattern (![![0, 1, 2], ![0, 1, 2]] : Fin 2 → Fin 3 → Fin 3)
    (by decide) hle
  rw [T.eulerCharacteristic_eq]
  simp

/-- The triangle has three boundary edges: with Euler characteristic `1` the counts read
`3 = -3 + 2 · 3` edges and `1 = -2 + 3` faces. -/
theorem card_isBoundaryEdge_triangle : Nat.card {e : Fin 3 // triangle.IsBoundaryEdge e} = 3 := by
  rw [Nat.card_congr (Equiv.subtypeUnivEquiv triangle_isBoundaryEdge), Nat.card_fin]

/-- The square cut by a diagonal has four boundary edges: with Euler characteristic `1` the
counts read `5 = -3 + 2 · 4` edges and `2 = -2 + 4` faces. -/
theorem card_isBoundaryEdge_square : Nat.card {e : Fin 5 // square.IsBoundaryEdge e} = 4 := by
  rw [Nat.card_congr (Equiv.subtypeEquivRight square_isBoundaryEdge), Nat.card_eq_fintype_card]
  rfl

/-- The disc minus its centre and a point of its circle has Euler characteristic `0`: the folded
triangle has two edges and one face. -/
theorem eulerCharacteristic_foldedDisc :
    eulerCharacteristic ↥({y : Manifold.ClosedBall 2 |
      (y.val 0 = 0 ∧ y.val 1 = 0) ∨ (y.val 0 = -1 ∧ y.val 1 = 0)}ᶜ) = 0 := by
  obtain ⟨T, -⟩ := exists_folded_triangle
  rw [T.eulerCharacteristic_eq]
  simp

/-- A non-empty triangulated surface whose Euler characteristic is not negative has a boundary
edge. -/
theorem exists_isBoundaryEdge_of_eulerCharacteristic_nonneg [Nonempty S]
    (T : IdealTriangulation S F E) (h : 0 ≤ eulerCharacteristic S) :
    ∃ e, T.IsBoundaryEdge e := by
  by_contra hne
  have h1 := two_mul_eulerCharacteristic_lt T
  have : IsEmpty {e : E // T.IsBoundaryEdge e} := ⟨fun e => hne ⟨e.1, e.2⟩⟩
  rw [Nat.card_of_isEmpty] at h1
  norm_num at h1
  linarith

/-- A contractible triangulated surface has at least three boundary edges, as many as the
triangle. -/
theorem three_le_card_isBoundaryEdge_of_contractibleSpace [ContractibleSpace S]
    (T : IdealTriangulation S F E) : 3 ≤ Nat.card {e : E // T.IsBoundaryEdge e} := by
  have h1 := two_mul_eulerCharacteristic_lt T
  rw [EulerCharacteristicSanity.eulerCharacteristic_contractible] at h1
  omega

/-- The edges of an ideal triangulation are closed connected subsets of the surface. -/
theorem isClosed_and_isConnected_edgeSet (T : IdealTriangulation S F E) (e : E) :
    IsClosed (T.edgeSet e) ∧ IsConnected (T.edgeSet e) :=
  ⟨T.isClosed_edgeSet e, T.isConnected_edgeSet e⟩

/-- The boundary of a triangulated surface is the union of its boundary edges.  The boundary is
taken in the topological sense: the points that some chart with values in the closed half-plane
sends to the edge of the half-plane. -/
theorem topBoundary_eq_iUnion_edgeSet (T : IdealTriangulation S F E) :
    TopManifold.boundary 2 S = ⋃ e : {e : E // T.IsBoundaryEdge e}, T.edgeSet e :=
  T.topBoundary_eq_iUnion_edgeSet

/-- The boundary edges are the connected components of the boundary of the surface: the number
of components of the boundary is the number of boundary edges. -/
theorem card_connectedComponents_boundary (T : IdealTriangulation S F E) :
    Nat.card (ConnectedComponents ↥(TopManifold.boundary 2 S)) =
      Nat.card {e : E // T.IsBoundaryEdge e} :=
  T.card_connectedComponents_boundary

/-- An ideal triangulation of a surface `S` whose boundary has `d` components has
`-3 χ(S) + 2 d` edges and `-2 χ(S) + d` faces. -/
theorem card_eq_of_boundary_components (T : IdealTriangulation S F E) :
    (Nat.card E : ℤ) = -3 * eulerCharacteristic S
        + 2 * Nat.card (ConnectedComponents ↥(TopManifold.boundary 2 S)) ∧
      (Nat.card F : ℤ) = -2 * eulerCharacteristic S
        + Nat.card (ConnectedComponents ↥(TopManifold.boundary 2 S)) := by
  rw [T.card_connectedComponents_boundary]
  exact ⟨T.card_edges_eq, T.card_faces_eq⟩

/-- The numbers of edges and of faces do not depend on the ideal triangulation: two ideal
triangulations of the same surface have equally many edges and equally many faces. -/
theorem card_eq_card {F' E' : Type*} (T : IdealTriangulation S F E)
    (T' : IdealTriangulation S F' E') : Nat.card E = Nat.card E' ∧ Nat.card F = Nat.card F' :=
  ⟨T.card_edges_eq_card_edges T', T.card_faces_eq_card_faces T'⟩

/-- A contractible triangulated surface has at least three boundary components, as many as the
triangle. -/
theorem three_le_card_connectedComponents_boundary [ContractibleSpace S]
    (T : IdealTriangulation S F E) :
    3 ≤ Nat.card (ConnectedComponents ↥(TopManifold.boundary 2 S)) := by
  rw [T.card_connectedComponents_boundary]
  exact three_le_card_isBoundaryEdge_of_contractibleSpace T

/-- A contractible surface whose boundary is the union of two connected sets has no ideal
triangulation. -/
theorem isEmpty_of_contractibleSpace_of_boundary_eq_union [ContractibleSpace S] {A₀ A₁ : Set S}
    (h₀ : IsConnected A₀) (h₁ : IsConnected A₁) (h : TopManifold.boundary 2 S = A₀ ∪ A₁) :
    IsEmpty (IdealTriangulation S F E) := by
  refine ⟨fun T => ?_⟩
  have h3 := three_le_card_connectedComponents_boundary T
  rw [h] at h3
  have hA : ∀ b : Bool, IsConnected (Subtype.val ⁻¹' (cond b A₀ A₁) : Set ↥(A₀ ∪ A₁)) := by
    intro b
    have hsub : cond b A₀ A₁ ⊆ A₀ ∪ A₁ := by
      cases b
      · exact Set.subset_union_right
      · exact Set.subset_union_left
    have hc : IsConnected (cond b A₀ A₁) := by
      cases b
      · exact h₁
      · exact h₀
    obtain ⟨x, hx⟩ := hc.nonempty
    refine ⟨⟨⟨x, hsub hx⟩, hx⟩, ?_⟩
    rw [← Topology.IsInducing.subtypeVal.isPreconnected_image, Subtype.image_preimage_coe,
      Set.inter_eq_right.2 hsub]
    exact hc.isPreconnected
  have hle := card_connectedComponents_le_of_iUnion_eq_univ hA (by
    ext x
    simp only [Set.mem_iUnion, Set.mem_preimage, Bool.exists_bool, cond_false, cond_true,
      Set.mem_univ, iff_true]
    exact x.2.symm)
  rw [Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool] at hle
  omega

/-- The closed half-plane, which is the closed disc minus a point of its circle (the monogon),
has no ideal triangulation: it is contractible and its boundary is a line. -/
theorem isEmpty_idealTriangulation_halfPlane :
    IsEmpty (IdealTriangulation (EuclideanHalfSpace 2) F E) := by
  have hconv : Convex ℝ {x : EuclideanSpace ℝ (Fin 2) | 0 ≤ x 0} := by
    intro x hx y hy a b ha hb _
    change 0 ≤ (a • x + b • y) 0
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)
  have : ContractibleSpace (EuclideanHalfSpace 2) := hconv.contractibleSpace ⟨0, by simp⟩
  have hline : IsConnected {x : EuclideanHalfSpace 2 | x.1 0 = 0} := by
    refine ⟨⟨⟨0, by simp⟩, by simp⟩, ?_⟩
    have hind : Topology.IsInducing
        (Subtype.val : EuclideanHalfSpace 2 → EuclideanSpace ℝ (Fin 2)) :=
      Topology.IsInducing.subtypeVal
    rw [← hind.isPreconnected_image]
    have h : (Subtype.val '' {x : EuclideanHalfSpace 2 | x.1 0 = 0} :
        Set (EuclideanSpace ℝ (Fin 2))) = {x | x 0 = 0} := by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact hy
      · intro hx
        exact ⟨⟨x, le_of_eq (Eq.symm hx)⟩, hx, rfl⟩
    rw [h]
    refine Convex.isPreconnected ?_
    intro x hx y hy a b _ _ _
    change (a • x + b • y) 0 = 0
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    rw [show x 0 = 0 from hx, show y 0 = 0 from hy]
    simp
  exact isEmpty_of_contractibleSpace_of_boundary_eq_union hline hline
    (by rw [TopManifold.boundary_halfSpace, Set.union_self])

/-- The closed strip `ℝ × [0, 1]`, which is the closed disc minus two points of its circle (the
bigon), has no ideal triangulation: it is contractible and its boundary consists of two lines. -/
theorem isEmpty_idealTriangulation_strip :
    IsEmpty (IdealTriangulation (ℝ × unitInterval) F E) := by
  have : ContractibleSpace unitInterval :=
    (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩
  have hline : ∀ t : unitInterval, IsConnected {p : ℝ × unitInterval | p.2 = t} := by
    intro t
    have h : {p : ℝ × unitInterval | p.2 = t} = Set.range fun x : ℝ => (x, t) := by
      ext p
      constructor
      · intro hp
        exact ⟨p.1, Prod.ext rfl (Eq.symm hp)⟩
      · rintro ⟨x, rfl⟩
        rfl
    rw [h]
    exact isConnected_range (by fun_prop)
  refine isEmpty_of_contractibleSpace_of_boundary_eq_union (hline 0) (hline 1) ?_
  ext ⟨x, t⟩
  have h := TopManifold.mem_boundary_prod_iff' (k := 1) (m := 1) (x := x) (y := t)
    ⟨((Homeomorph.funUnique (Fin 1) ℝ).symm.trans
      (EuclideanSpace.equiv (Fin 1) ℝ).symm.toHomeomorph).toOpenPartialHomeomorph,
      Set.mem_univ _⟩
    ⟨chartAt (EuclideanHalfSpace 1) t, mem_chart_source _ t⟩
  change (x, t) ∈ TopManifold.boundary 2 (ℝ × unitInterval) ↔ _ at h
  rw [h, TopManifold.boundary_unitInterval]
  rfl

/-- A non-empty surface without boundary whose Euler characteristic is not negative has no ideal
triangulation. -/
theorem isEmpty_of_boundary_eq_empty [Nonempty S] (hb : TopManifold.boundary 2 S = ∅)
    (hχ : 0 ≤ eulerCharacteristic S) : IsEmpty (IdealTriangulation S F E) := by
  refine ⟨fun T => ?_⟩
  obtain ⟨e, he⟩ := exists_isBoundaryEdge_of_eulerCharacteristic_nonneg T hχ
  obtain ⟨s, hs⟩ := T.edgeSet_nonempty e
  have h : s ∈ TopManifold.boundary 2 S := by
    rw [T.topBoundary_eq_iUnion_edgeSet]
    exact Set.mem_iUnion.2 ⟨⟨e, he⟩, hs⟩
  rw [hb] at h
  exact h

/-- The plane, which is the sphere minus one point, has no ideal triangulation. -/
theorem isEmpty_idealTriangulation_plane :
    IsEmpty (IdealTriangulation (EuclideanSpace ℝ (Fin 2)) F E) :=
  isEmpty_of_boundary_eq_empty TopManifold.boundary_euclideanSpace
    (by rw [EulerCharacteristicSanity.eulerCharacteristic_euclideanSpace]; norm_num)

/-- The open annulus `S¹ × ℝ`, which is the sphere minus two points, has Euler characteristic
`0` and no boundary, and so it has no ideal triangulation. -/
theorem isEmpty_idealTriangulation_annulus : IsEmpty (IdealTriangulation (Circle × ℝ) F E) := by
  have e : ContinuousMap.HomotopyEquiv (Circle × ℝ) Circle :=
    ((ContinuousMap.HomotopyEquiv.refl Circle).prodCongr
      (ContractibleSpace.hequiv_unit ℝ).some).trans (Homeomorph.prodPUnit Circle).toHomotopyEquiv
  refine isEmpty_of_boundary_eq_empty ?_
    (by rw [EulerCharacteristicSanity.eulerCharacteristic_homotopy_invariant e,
      EulerCharacteristicSanity.eulerCharacteristic_circle])
  exact TopManifold.boundary_eq_empty_of_forall_exists_chart fun p =>
    TopManifold.exists_chart_prod (k := 1) (m := 1) (TopManifold.exists_chart_circle p.1)
      ⟨((Homeomorph.funUnique (Fin 1) ℝ).symm.trans
        (EuclideanSpace.equiv (Fin 1) ℝ).symm.toHomeomorph).toOpenPartialHomeomorph,
        Set.mem_univ _⟩

end Euler

/-! ### Orientation of the gluing -/

/-- Orientable example: when the sides `1` and `2` of one triangle are glued, the barycentric
coordinate of their common vertex `2` is a continuous function on the glued space, so that this
vertex becomes an interior puncture. -/
theorem exists_height_folded :
    ∃ h : IdealRealization (fun _ : Unit => (![0, 1, 1] : Fin 3 → Fin 2)) → ℝ, Continuous h ∧
      ∀ x : idealTriangle,
        h (IdealRealization.mk _ () x) = (x : Fin 3 → ℝ) 2 := by
  refine ⟨Quot.lift (fun p => (p.2 : Fin 3 → ℝ) 2) ?_, ?_, fun x => rfl⟩
  · rintro p q ⟨k, l, hne, hs, hp, hq, h1, h2⟩
    fin_cases k <;> fin_cases l <;> simp_all
  · exact continuous_quot_lift _
      (continuous_sigma fun _ => (continuous_apply 2).comp continuous_subtype_val)

/-- Orientable example: two triangles glued along one side map to the plane by affine maps that
are counterclockwise on both, onto the square cut by its diagonal, and agree on the glued side. -/
theorem exists_counterclockwise_square :
    ∃ h : IdealRealization (![![1, 2, 0], ![0, 3, 4]] : Fin 2 → Fin 3 → Fin 5) → ℝ × ℝ,
      Continuous h ∧
      (∀ x : idealTriangle, h (IdealRealization.mk _ 0 x) =
        ((x : Fin 3 → ℝ) 1 + (x : Fin 3 → ℝ) 2, (x : Fin 3 → ℝ) 2)) ∧
      ∀ x : idealTriangle, h (IdealRealization.mk _ 1 x) =
        ((x : Fin 3 → ℝ) 1, (x : Fin 3 → ℝ) 1 + (x : Fin 3 → ℝ) 2) :=
  ⟨fun p => (((square.toHomeomorph p : unitInterval × unitInterval).1 : ℝ),
      ((square.toHomeomorph p : unitInterval × unitInterval).2 : ℝ)),
    ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd)).comp
        (continuous_subtype_val.comp square.toHomeomorph.continuous),
    fun x => Prod.ext (square_faceMap x).1 (square_faceMap x).2.1,
    fun x => Prod.ext (square_faceMap x).2.2.1 (square_faceMap x).2.2.2⟩

/-- Non-orientable non-example: two glued sides never correspond in a Möbius fashion, the point
at the parameter `t` of one being the point at the same parameter of the other, except at the
midpoint. -/
theorem isSidePoint_same_param_eq_half {S F E : Type*} [TopologicalSpace S]
    (T : IdealTriangulation S F E) {f f' : F} {k l : Fin 3}
    (hne : (f, k) ≠ (f', l)) (hs : T.side f k = T.side f' l) {t : ℝ} {s : S}
    (h : T.IsSidePoint f k t s) (h' : T.IsSidePoint f' l t s) : t = 1 / 2 := by
  have := ((h.opposite hne hs).param_eq h')
  linarith

end IdealTriangulationSanity

end Surface
