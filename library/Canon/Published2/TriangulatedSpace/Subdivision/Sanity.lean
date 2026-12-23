import Canon.Lemmas.PiecewiseLinear.WeakTopology
import Canon.Lemmas.Topology.SpineModels.Realisation
import Canon.Lemmas.Triangulation.CellBarycentre
import Canon.Lemmas.Triangulation.GeometricComplex
import Canon.Published2.Triangulation.Carrier.Sanity
import Canon.Published2.Triangulation.Map
import Canon.Published2.TriangulatedSpace.Subdivision
import Canon.Published2.TriangulationCells.Basic
import Canon.Topology.PiecewiseLinear.Subdivision

/-!
# Tests for linear subdivisions of a triangulated space

* a triangulation `A` is a linear subdivision of `T` exactly when the coordinates of every point
  with respect to `T` are the weighted sums of those of the vertices of `A`;
* linear subdivisions are reflexive and transitive, and keep the vertices;
* the barycentric subdivision is one; the image of a triangulation under a homeomorphism that bends
  it but fixes the vertices is none;
* they are the rectilinear subdivisions of the geometric complex of the triangulation,
  `Geometry.SimplicialComplex.Subdivision`, with the homeomorphism given by the identity;
* the carrier of a simplex of a linear subdivision is the least simplex that contains it.
-/

namespace Published2.TriangulatedSpace.SubdivisionTests

open Published2.Triangulation Published2.TriangulationCarrierTests Geometry

/-- An affine map is determined by its values on the basis vectors, on the points with sum one. -/
private theorem affineMap_apply {m n : ℕ} (f : (Fin n → ℝ) →ᵃ[ℝ] (Fin m → ℝ)) {y : Fin n → ℝ}
    (hy : ∑ w, y w = 1) : f y = ∑ w, y w • f (Pi.single w 1) := by
  have h (z : Fin n → ℝ) : f z = f.linear z + f 0 := congrFun (AffineMap.decomp f) z
  have h' : f.linear y = ∑ w, y w • f.linear (Pi.single w 1) :=
    (f.linear.pi_apply_eq_sum_univ y).trans <| Finset.sum_congr rfl fun w _ =>
      congrArg (fun z => y w • f.linear z) <| funext fun j =>
        (if_congr eq_comm rfl rfl).trans (Pi.single_apply w (1 : ℝ) j).symm
  rw [h, h', ← one_smul ℝ (f 0), ← hy, Finset.sum_smul, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun w _ => by rw [← smul_add, ← h]

variable {X : Type*} [TopologicalSpace X] {A T : TriangulationB X}

/-- The barycentric coordinates of a point of a simplex with respect to a linear subdivision `A`
give its coordinates with respect to `T`: they are the weights of the vertices of `A`. -/
theorem barycentricCoord_eq_sum (h : IsLinearSubdivision A T) (x : X) (v : Fin T.numVertices) :
    barycentricCoord T x v =
      ∑ w, barycentricCoord A x w * barycentricCoord T (A.vertex w) v := by
  obtain ⟨t, -, -, f, hf⟩ := h _ (carrier_mem A x)
  have hx := (mem_simplex_iff A x _).2 subset_rfl
  rw [hf x hx, affineMap_apply f (barycentricCoord_nonneg_sum A x).2, Finset.sum_apply]
  refine Finset.sum_congr rfl fun w _ => ?_
  by_cases hw : barycentricCoord A x w = 0
  · simp [hw]
  · have h' : A.vertex w ∈ A.simplex (Triangulation.carrier A x) := by
      rw [mem_simplex_iff, carrier_vertex]
      simpa [Triangulation.carrier] using hw
    have h'' : barycentricCoord A (A.vertex w) = Pi.single w 1 := funext fun u => by
      rw [barycentricCoord_vertex, Pi.single_apply]
    rw [hf _ h', h'']
    rfl

/-- A simplex is the carrier of its barycentre. -/
private theorem exists_carrier_eq {s : Finset (Fin A.numVertices)} (hs : s ∈ A.faces) :
    ∃ x, Triangulation.carrier A x = s := by
  refine ⟨A.barycentre s hs, Finset.ext fun w => ?_⟩
  have h : barycentricCoord A (A.barycentre s hs) w = if w ∈ s then ((s.card : ℝ))⁻¹ else 0 :=
    congrArg (fun x : A.complex.stdRealization => x.1 w) (A.toHomeomorph.symm_apply_apply _)
  rw [mem_carrier, h]
  have h' : (s.card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Finset.card_pos.2 (A.nonempty_of_mem s hs)).ne'
  split_ifs with hw <;> simp [hw, h']

/-- If the coordinates with respect to `T` are the weighted sums of those of the vertices of `A`,
then the carrier of a point is the carrier of the simplex of `A` which has it in its interior. -/
private theorem carrier_eq (h : ∀ x v, barycentricCoord T x v =
      ∑ w, barycentricCoord A x w * barycentricCoord T (A.vertex w) v) (x : X) :
    Triangulation.carrier T x = carrier A T (Triangulation.carrier A x) := by
  ext v
  rw [mem_carrier, h, carrier, Finset.mem_biUnion, ne_eq, Finset.sum_eq_zero_iff_of_nonneg
    fun w _ => mul_nonneg ((barycentricCoord_nonneg_sum A x).1 w)
      ((barycentricCoord_nonneg_sum T _).1 v)]
  simp [mem_carrier, not_or]

/-- A triangulation `A` is a linear subdivision of `T` exactly when the coordinates with respect to
`T` of every point are the sums of those of the vertices of `A`, weighted with the coordinates of
the point with respect to `A`. -/
theorem isLinearSubdivision_iff : IsLinearSubdivision A T ↔ ∀ x v, barycentricCoord T x v =
    ∑ w, barycentricCoord A x w * barycentricCoord T (A.vertex w) v := by
  refine ⟨barycentricCoord_eq_sum, fun h s hs => ?_⟩
  obtain ⟨x, rfl⟩ := exists_carrier_eq hs
  refine ⟨Triangulation.carrier T x, carrier_mem T x, fun y hy => ?_, ?_⟩
  · rw [mem_simplex_iff] at hy ⊢
    rw [carrier_eq h, carrier_eq h]
    exact Finset.biUnion_subset_biUnion_of_subset_left _ hy
  · refine ⟨(Matrix.toLin' (.of fun v w => barycentricCoord T (A.vertex w) v)).toAffineMap,
      fun y _ => funext fun v => (h y v).trans ?_⟩
    simp [Matrix.mulVec, dotProduct, mul_comm]

/-- Every triangulation is a linear subdivision of itself. -/
theorem isLinearSubdivision_refl : IsLinearSubdivision T T :=
  isLinearSubdivision_iff.2 fun x v => by simp [barycentricCoord_vertex]

/-- A linear subdivision of a linear subdivision is a linear subdivision. -/
theorem isLinearSubdivision_trans {B : TriangulationB X} (h : IsLinearSubdivision A T)
    (h' : IsLinearSubdivision B A) : IsLinearSubdivision B T :=
  isLinearSubdivision_iff.2 fun x v => by
    rw [isLinearSubdivision_iff.1 h x v]
    simp_rw [isLinearSubdivision_iff.1 h' x, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [isLinearSubdivision_iff.1 h (B.vertex b) v, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => mul_assoc _ _ _

/-- The vertices of a triangulation are vertices of each linear subdivision. -/
theorem exists_vertex_eq (h : IsLinearSubdivision A T) (v : Fin T.numVertices) :
    ∃ w, A.vertex w = T.vertex v := by
  obtain ⟨w, hw⟩ := A.nonempty_of_mem _ (carrier_mem A (T.vertex v))
  have h₁ : Triangulation.carrier T (A.vertex w) ⊆ {v} := by
    rw [← carrier_vertex, carrier_eq (isLinearSubdivision_iff.1 h) (T.vertex v)]
    exact Finset.subset_biUnion_of_mem (fun w => Triangulation.carrier T (A.vertex w)) hw
  have h₂ (u) (hu : u ≠ v) : barycentricCoord T (A.vertex w) u = 0 := by
    by_contra h₃
    exact hu (Finset.mem_singleton.1 (h₁ ((mem_carrier T _ u).2 h₃)))
  refine ⟨w, barycentricCoord_injective T (funext fun u => ?_)⟩
  rw [barycentricCoord_vertex]
  split_ifs with hu
  · rw [hu, ← (barycentricCoord_nonneg_sum T (A.vertex w)).2]
    exact (Finset.sum_eq_single v (fun u _ => h₂ u) fun h => absurd (Finset.mem_univ v) h).symm
  · exact h₂ u hu

/-- The carrier of a simplex of a linear subdivision is the least simplex that contains it. -/
theorem isLeast_carrier (h : IsLinearSubdivision A T) {s : Finset (Fin A.numVertices)}
    (hs : s ∈ A.faces) : IsLeast {t ∈ T.faces | A.simplex s ⊆ T.simplex t} (carrier A T s) := by
  obtain ⟨x, rfl⟩ := exists_carrier_eq hs
  have h' := carrier_eq (isLinearSubdivision_iff.1 h)
  rw [← h']
  refine ⟨⟨carrier_mem T x, fun y hy => ?_⟩, fun t ht => ?_⟩
  · rw [mem_simplex_iff] at hy ⊢
    rw [h', h']
    exact Finset.biUnion_subset_biUnion_of_subset_left _ hy
  · exact (mem_simplex_iff T x t).1 (ht.2 ((mem_simplex_iff A x _).2 subset_rfl))

/-- Let `h` be a homeomorphism of the space to itself which is not the identity but fixes the
vertices.  Then the image of the triangulation under `h` has the same vertices and simplices with
bent points; it is no linear subdivision. -/
theorem not_isLinearSubdivision_map (h : X ≃ₜ X) (hv : ∀ v, h (T.vertex v) = T.vertex v)
    (hx : ∃ x, h x ≠ x) : ¬ IsLinearSubdivision (map T h) T := fun h' => by
  obtain ⟨x, hx⟩ := hx
  refine hx (barycentricCoord_injective T (funext fun v => ?_))
  rw [isLinearSubdivision_iff.1 h' (h x) v]
  have h₁ (w : Fin T.numVertices) : (map T h).vertex w = T.vertex w := hv w
  have h₂ : barycentricCoord (map T h) (h x) = barycentricCoord T x :=
    congrArg (barycentricCoord T) (h.symm_apply_apply x)
  refine (Finset.sum_congr rfl fun w _ => congrArg₂ (· * ·) (congrFun h₂ w)
    (congrArg (barycentricCoord T · v) (h₁ w))).trans ?_
  exact (isLinearSubdivision_iff.1 isLinearSubdivision_refl x v).symm

/-- The barycentric subdivision is a linear subdivision. -/
theorem isLinearSubdivision_of_isBarycentricSubdivision
    (h : TriangulationCells.IsBarycentricSubdivision A T) : IsLinearSubdivision A T := by
  obtain ⟨b, -, hb⟩ := h
  refine isLinearSubdivision_iff.2 fun x v => ?_
  have h (w : Fin A.numVertices) : barycentricCoord T (A.vertex w) v =
      (b w).1.centroid ℝ (fun v => (Pi.single v 1 : Fin T.numVertices → ℝ)) v := by
    refine (congrFun (hb (A.vertex w)) v).trans ?_
    rw [Finset.sum_apply, Finset.sum_eq_single w]
    · exact (congrArg (· * _) ((barycentricCoord_vertex A w w).trans (if_pos rfl))).trans (one_mul _)
    · exact fun u _ hu => (congrArg (· * _) ((barycentricCoord_vertex A w u).trans (if_neg hu))).trans
        (zero_mul _)
    · exact fun hw => absurd (Finset.mem_univ w) hw
  refine (congrFun (hb x) v).trans ?_
  rw [Finset.sum_apply]
  exact Finset.sum_congr rfl fun w _ => by rw [h]; rfl

/-- The complex of a triangulation with its vertices at the basis vectors. -/
private noncomputable abbrev geometric (T : TriangulationB X) :
    SimplicialComplex ℝ (Fin T.numVertices → ℝ) :=
  SpineModels.realise T.complex.toPreAbstractSimplicialComplex

private theorem convexHull_corner {n : ℕ} (s : Finset (Fin n)) :
    convexHull ℝ ((s.image SpineModels.corner : Finset (Fin n → ℝ)) : Set (Fin n → ℝ)) =
      AbstractSimplicialComplex.closedFace s := by
  rw [Finset.coe_image, ← TriangulationB.linearCombination_image_closedFace]
  convert Set.image_id _
  ext x i
  simp [Fintype.linearCombination_apply, SpineModels.corner, Pi.single_apply]

private theorem geometric_space (T : TriangulationB X) :
    (geometric T).space = T.complex.stdRealization := by
  ext x
  simp only [SimplicialComplex.mem_space_iff, SpineModels.mem_faces_realise_iff]
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, hx⟩
    rw [convexHull_corner] at hx
    exact Set.mem_biUnion ha hx
  · intro hx
    obtain ⟨a, ha, hx⟩ := Set.mem_iUnion₂.1 hx
    exact ⟨_, ⟨a, ha, rfl⟩, by rwa [convexHull_corner]⟩

/-- The points of the space are the points of the geometric complex with the same coordinates. -/
private noncomputable def geometricHomeomorph (T : TriangulationB X) : (geometric T).space ≃ₜ X :=
  (Homeomorph.setCongr (geometric_space T)).trans T.toHomeomorph

/-- A triangulation `A` is a linear subdivision of `T` exactly when its geometric complex, with the
homeomorphism given by the identity of the space, is a rectilinear subdivision of that of `T`. -/
theorem isLinearSubdivision_iff_exists_subdivision : IsLinearSubdivision A T ↔
    ∃ S : (geometric T).Subdivision (Fin A.numVertices → ℝ), S.complex = geometric A ∧
      ∀ (y : S.complex.space) (x : X), (y : Fin A.numVertices → ℝ) = barycentricCoord A x →
        (S.toHomeomorph y : Fin T.numVertices → ℝ) = barycentricCoord T x := by
  have hA (x : (geometric A).space) : barycentricCoord A (geometricHomeomorph A x) = x :=
    congrArg Subtype.val (A.toHomeomorph.symm_apply_apply _)
  have hmem (B : TriangulationB X) (s : Finset (Fin B.numVertices)) (x : X) :
      x ∈ B.simplex s ↔ barycentricCoord B x ∈ AbstractSimplicialComplex.closedFace s :=
    ⟨fun ⟨y, hy, hx⟩ => by
      have h : barycentricCoord B x = y :=
        hx ▸ congrArg Subtype.val (B.toHomeomorph.symm_apply_apply y)
      rwa [h], fun hx => ⟨_, hx, B.toHomeomorph.apply_symm_apply x⟩⟩
  constructor
  · intro h
    refine ⟨⟨geometric A, SimplicialComplex.coinducedHomeomorph (SpineModels.finite_faces_realise _)
      (SpineModels.finite_faces_realise _)
      ((geometricHomeomorph A).trans (geometricHomeomorph T).symm), fun s hs => ?_⟩, rfl,
      fun y x hyx => ?_⟩
    · obtain ⟨a, ha, rfl⟩ := SpineModels.mem_faces_realise_iff.1 hs
      obtain ⟨t, ht, hst, f, hf⟩ := h a ha
      refine ⟨_, SpineModels.mem_faces_realise_iff.2 ⟨t, ht, rfl⟩, f, fun x hx => ?_⟩
      rw [convexHull_corner] at hx ⊢
      have hx' : geometricHomeomorph A x ∈ A.simplex a := (hmem A a _).2 (by rwa [hA])
      rw [SimplicialComplex.coinducedHomeomorph_apply, ← hA x, ← hf _ hx']
      exact ⟨rfl, (hmem T t _).1 (hst hx')⟩
    · rw [← hA y] at hyx
      rw [← barycentricCoord_injective A hyx]
      exact congrArg Subtype.val (SimplicialComplex.coinducedHomeomorph_apply
        (SpineModels.finite_faces_realise _) (SpineModels.finite_faces_realise _)
        ((geometricHomeomorph A).trans (geometricHomeomorph T).symm) y)
  · rintro ⟨S, hS, h⟩ s hs
    obtain ⟨t', ht', g, hg⟩ := S.exists_affineMap (s.image SpineModels.corner)
      (hS ▸ SpineModels.mem_faces_realise_iff.2 ⟨s, hs, rfl⟩)
    obtain ⟨t, ht, rfl⟩ := SpineModels.mem_faces_realise_iff.1 ht'
    have key (x : X) (hx : x ∈ A.simplex s) : barycentricCoord T x = g (barycentricCoord A x) ∧
        x ∈ T.simplex t := by
      have hx' : barycentricCoord A x ∈ S.complex.space := by
        rw [hS, geometric_space]
        exact barycentricCoord_mem A x
      have h₁ := hg ⟨_, hx'⟩ (by rw [convexHull_corner]; exact (hmem A s x).1 hx)
      rw [h ⟨_, hx'⟩ x rfl, convexHull_corner] at h₁
      exact ⟨h₁.1, (hmem T t x).2 (h₁.1 ▸ h₁.2)⟩
    exact ⟨t, ht, fun x hx => (key x hx).2, g, fun x hx => (key x hx).1⟩

/-- In a triangulation the carrier of a simplex is the simplex. -/
theorem carrier_self (s : Finset (Fin T.numVertices)) : carrier T T s = s := by
  simp [carrier, carrier_vertex]

end Published2.TriangulatedSpace.SubdivisionTests
