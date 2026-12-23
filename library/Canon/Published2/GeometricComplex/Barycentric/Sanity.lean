import Canon.Published2.GeometricComplex.Barycentric
import Canon.Lemmas.PiecewiseLinear.RealSegment
import Canon.Lemmas.SimplicialComplex.Barycentric

/-!
# Tests of the barycentric coordinates on the polyhedron of a complex

A point of the polyhedron has exactly one family of barycentric coordinates. On each simplex these
are the coefficients of the point as a convex combination of the vertices. The linear extension of
a map of the vertices is the only map of the polyhedron with the given values at the vertices that
respects convex combinations of the vertices of a simplex. It maps each simplex into a simplex of a
second complex exactly when the vertices of each simplex go to the vertices of a simplex.
-/

namespace Published2.GeometricComplex.BarycentricSanity

open Geometry Geometry.SimplicialComplex

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
  {K : SimplicialComplex ℝ E} {x : E} {t u : E →₀ ℝ} {s : Finset E} {w : E → ℝ}

/-- A point has at most one family of barycentric coordinates. -/
theorem unique (h : IsBarycentric K x t) (h' : IsBarycentric K x u) : t = u := by
  classical
  have key : ∀ {t : E →₀ ℝ}, IsBarycentric K x t →
      t ∈ (onFinsupp (𝕜 := ℝ) K.toPreAbstractSimplicialComplex).space ∧ weightedSum E t = x := by
    intro t h
    refine ⟨(mem_space_onFinsupp_iff_support _ t).2 ⟨h.nonneg, ?_, h.support_mem⟩, ?_⟩
    · rw [coordSum_eq_sum fun v hv => Finsupp.notMem_support_iff.1 hv, h.sum_eq_one]
    · rw [weightedSum_eq_sum fun v hv => Finsupp.notMem_support_iff.1 hv, h.sum_smul_eq]
  exact injOn_weightedSum K (key h).1 (key h').1 ((key h).2.trans (key h').2.symm)

/-- The barycentric coordinates of a convex combination of the vertices of a simplex are the
coefficients on the simplex, and zero elsewhere. -/
theorem isBarycentric_indicator (hs : s ∈ K.faces) (hw : ∀ v ∈ s, 0 ≤ w v)
    (hw1 : ∑ v ∈ s, w v = 1) :
    IsBarycentric K (∑ v ∈ s, w v • v) (Finsupp.indicator s fun v _ => w v) := by
  classical
  set t := Finsupp.indicator s fun v _ => w v
  have hts : t.support ⊆ s := Finsupp.support_indicator_subset s _
  have htw : ∀ v ∈ s, t v = w v := fun v hv => Finsupp.indicator_of_mem hv _
  have hsum : ∑ v ∈ t.support, t v = 1 := by
    rw [← hw1, Finset.sum_subset hts fun v _ hv => Finsupp.notMem_support_iff.1 hv]
    exact Finset.sum_congr rfl htw
  refine ⟨K.down_closed hs hts (Finset.nonempty_iff_ne_empty.2 ?_), fun v => ?_, hsum, ?_⟩
  · intro h
    rw [h, Finset.sum_empty] at hsum
    exact zero_ne_one hsum
  · by_cases hv : v ∈ s
    · exact (htw v hv).symm ▸ hw v hv
    · exact (Finsupp.indicator_of_notMem hv _).ge
  · rw [Finset.sum_subset hts fun v _ hv => by rw [Finsupp.notMem_support_iff.1 hv, zero_smul]]
    exact Finset.sum_congr rfl fun v hv => by rw [htw v hv]

/-- The points with a family of barycentric coordinates are those of the polyhedron. -/
theorem exists_isBarycentric_iff : (∃ t, IsBarycentric K x t) ↔ x ∈ K.space := by
  constructor
  · rintro ⟨t, h⟩
    rw [← h.sum_smul_eq]
    exact convexHull_subset_space h.support_mem
      (Finset.mem_convexHull'.2 ⟨t, fun v _ => h.nonneg v, h.sum_eq_one, rfl⟩)
  · intro hx
    obtain ⟨s, hs, hxs⟩ := mem_space_iff.1 hx
    obtain ⟨w, hw, hw1, rfl⟩ := Finset.mem_convexHull'.1 hxs
    exact ⟨_, isBarycentric_indicator hs hw hw1⟩

/-- The barycentric coordinate is a member of the family of barycentric coordinates. -/
theorem barycentricCoord_eq (hx : x ∈ K.space) (h : IsBarycentric K x t) (v : K.vertices) :
    barycentricCoord K v ⟨x, hx⟩ = t v := by
  have h' : ∃ t, IsBarycentric K x t := ⟨t, h⟩
  rw [barycentricCoord, dif_pos h', unique h'.choose_spec h]

/-- A convex combination of the vertices of a simplex lies in the polyhedron. -/
theorem combination_mem (hs : s ∈ K.faces) (hw : ∀ v ∈ s, 0 ≤ w v) (hw1 : ∑ v ∈ s, w v = 1) :
    ∑ v ∈ s, w v • v ∈ K.space :=
  convexHull_subset_space hs (Finset.mem_convexHull'.2 ⟨w, hw, hw1, rfl⟩)

/-- The barycentric coordinates of a convex combination of the vertices of a simplex: the
coefficients at the vertices of the simplex, and zero at the others. -/
theorem barycentricCoord_combination (hs : s ∈ K.faces) (hw : ∀ v ∈ s, 0 ≤ w v)
    (hw1 : ∑ v ∈ s, w v = 1) (v : K.vertices) [Decidable ((v : E) ∈ s)] :
    barycentricCoord K v ⟨∑ v ∈ s, w v • v, combination_mem hs hw hw1⟩ =
      if (v : E) ∈ s then w v else 0 := by
  rw [barycentricCoord_eq _ (isBarycentric_indicator hs hw hw1)]
  split_ifs with hv
  · exact Finsupp.indicator_of_mem hv _
  · exact Finsupp.indicator_of_notMem hv _

/-- The coordinate of a vertex with respect to itself is one, with respect to another vertex it is
zero. -/
theorem barycentricCoord_vertex (v u : K.vertices) [Decidable (v = u)] :
    barycentricCoord K v ⟨u, vertices_subset_space u.2⟩ = if v = u then 1 else 0 := by
  classical
  have h := barycentricCoord_combination (K := K) (s := {(u : E)}) (w := fun _ => 1) u.2
    (fun _ _ => zero_le_one) (by simp) v
  simpa [Subtype.ext_iff] using h

/-- The linear extension respects convex combinations of the vertices of a simplex. -/
theorem linearExtension_combination (f : E → F) (hs : s ∈ K.faces) (hw : ∀ v ∈ s, 0 ≤ w v)
    (hw1 : ∑ v ∈ s, w v = 1) :
    linearExtension K (fun v => f v) ⟨∑ v ∈ s, w v • v, combination_mem hs hw hw1⟩ =
      ∑ v ∈ s, w v • f v := by
  classical
  have hv : ∀ v ∈ s, v ∈ K.vertices := fun v hv =>
    K.down_closed hs (Finset.singleton_subset_iff.2 hv) (Finset.singleton_nonempty v)
  rw [linearExtension, finsum_eq_sum_of_support_subset (s := s.subtype (· ∈ K.vertices))]
  · rw [← Finset.sum_subtype_of_mem (fun v => w v • f v) hv]
    refine Finset.sum_congr rfl fun v hv => ?_
    rw [barycentricCoord_combination hs hw hw1, if_pos (Finset.mem_subtype.1 hv)]
  · intro v hv
    by_contra h
    refine hv ?_
    change barycentricCoord K v _ • f v = 0
    rw [barycentricCoord_combination hs hw hw1,
      if_neg fun h' => h (Finset.mem_coe.2 (Finset.mem_subtype.2 h')), zero_smul]

/-- Every point of the polyhedron is the combination of the vertices with its barycentric
coordinates: the linear extension of the inclusion of the vertices is the inclusion. -/
theorem linearExtension_inclusion (x : K.space) : linearExtension K (fun v => (v : E)) x = x := by
  obtain ⟨x, hx⟩ := x
  obtain ⟨s, hs, hxs⟩ := mem_space_iff.1 hx
  obtain ⟨w, hw, hw1, rfl⟩ := Finset.mem_convexHull'.1 hxs
  exact linearExtension_combination id hs hw hw1

/-- The barycentric coordinates of a point have sum one: the linear extension of a constant map is
constant. -/
theorem linearExtension_const (a : F) (x : K.space) : linearExtension K (fun _ => a) x = a := by
  obtain ⟨x, hx⟩ := x
  obtain ⟨s, hs, hxs⟩ := mem_space_iff.1 hx
  obtain ⟨w, hw, hw1, rfl⟩ := Finset.mem_convexHull'.1 hxs
  rw [linearExtension_combination (fun _ => a) hs hw hw1, ← Finset.sum_smul, hw1, one_smul]

/-- The linear extension has the given values at the vertices. -/
theorem linearExtension_vertex (f : K.vertices → F) (v : K.vertices) :
    linearExtension K f ⟨v, vertices_subset_space v.2⟩ = f v := by
  classical
  rw [linearExtension, finsum_eq_single _ v fun u hu => by
    rw [barycentricCoord_vertex, if_neg hu, zero_smul], barycentricCoord_vertex, if_pos rfl, one_smul]

/-- The linear extension is the only map of the polyhedron with the given values at the vertices
that respects convex combinations of the vertices of a simplex. -/
theorem eq_linearExtension (f : E → F) (g : K.space → F)
    (hg : ∀ s (hs : s ∈ K.faces) (w : E → ℝ) (hw : ∀ v ∈ s, 0 ≤ w v) (hw1 : ∑ v ∈ s, w v = 1),
      g ⟨∑ v ∈ s, w v • v, combination_mem hs hw hw1⟩ = ∑ v ∈ s, w v • f v) :
    g = linearExtension K fun v => f v := by
  ext ⟨x, hx⟩
  obtain ⟨s, hs, hxs⟩ := mem_space_iff.1 hx
  obtain ⟨w, hw, hw1, rfl⟩ := Finset.mem_convexHull'.1 hxs
  rw [hg s hs w hw hw1, linearExtension_combination f hs hw hw1]

/-- A map `f` of the vertices of `K` to vertices of `L` extends to a map of the polyhedra that is
linear on each simplex and carries it into a simplex exactly when the vertices of each simplex of
`K` go to the vertices of a simplex of `L`. -/
theorem forall_exists_mem_convexHull_iff [DecidableEq F] {L : SimplicialComplex ℝ F} (f : E → F)
    (hf : ∀ v ∈ K.vertices, f v ∈ L.vertices) :
    (∀ s ∈ K.faces, ∃ r ∈ L.faces, ∀ x : K.space, (x : E) ∈ convexHull ℝ (s : Set E) →
      linearExtension K (fun v => f v) x ∈ convexHull ℝ (r : Set F)) ↔
      ∀ s ∈ K.faces, s.image f ∈ L.faces := by
  refine forall₂_congr fun s hs => ⟨?_, fun h => ⟨_, h, ?_⟩⟩
  · rintro ⟨r, hr, h⟩
    refine L.down_closed hr (fun y hy => ?_) ((K.nonempty_of_mem_faces hs).image f)
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hy
    have hvK : v ∈ K.vertices :=
      K.down_closed hs (Finset.singleton_subset_iff.2 hv) (Finset.singleton_nonempty v)
    have := h ⟨v, vertices_subset_space hvK⟩ (subset_convexHull ℝ _ hv)
    rw [linearExtension_vertex (fun v : K.vertices => f v) ⟨v, hvK⟩] at this
    exact (vertex_mem_convexHull_iff (hf v hvK) hr).1 this
  · rintro ⟨x, hx⟩ hxs
    obtain ⟨w, hw, hw1, rfl⟩ := Finset.mem_convexHull'.1 hxs
    rw [linearExtension_combination f hs hw hw1]
    exact (convex_convexHull ℝ _).sum_mem hw hw1 fun v hv =>
      subset_convexHull ℝ _ (Finset.mem_coe.2 (Finset.mem_image_of_mem f hv))

/-- The barycentric coordinate with respect to a vertex is the linear extension of the function on
the vertices with the value one at this vertex and zero at the others. -/
theorem linearExtension_single [DecidableEq K.vertices] (v : K.vertices) (x : K.space) :
    linearExtension K (Pi.single v (1 : ℝ)) x = barycentricCoord K v x := by
  rw [linearExtension, finsum_eq_single _ v fun u hu => by rw [Pi.single_eq_of_ne hu, smul_zero],
    Pi.single_eq_same, smul_eq_mul, mul_one]

/-- In the standard realisation of an abstract complex the barycentric coordinates of a point are
its coordinates in the basis. -/
theorem barycentricCoord_onFinsupp {V : Type*} [DecidableEq V] (P : PreAbstractSimplicialComplex V)
    (x : (onFinsupp (𝕜 := ℝ) P).space) (i : V)
    (hi : Finsupp.single i (1 : ℝ) ∈ (onFinsupp (𝕜 := ℝ) P).vertices) :
    barycentricCoord (onFinsupp P) ⟨Finsupp.single i 1, hi⟩ x = (x : V →₀ ℝ) i := by
  have h := eq_linearExtension (K := onFinsupp (𝕜 := ℝ) P) (fun v => v i)
    (fun x => (x : V →₀ ℝ) i) fun s hs w hw hw1 => by simp [Finsupp.finsetSum_apply]
  classical
  rw [congrFun h x, ← linearExtension_single]
  congr 1
  ext ⟨v, hv⟩
  obtain ⟨s, hs, hsv⟩ := exists_image_single_eq_of_mem_faces_onFinsupp hv
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 (hsv.ge (Finset.mem_singleton_self v))
  rw [Pi.single_apply, Finsupp.single_apply]
  refine if_congr ?_ rfl rfl
  rw [Subtype.mk.injEq, Finsupp.single_left_inj one_ne_zero]

/-- On the segment from `-1` to `1` broken at `0` the absolute value is the linear extension of its
values at the three vertices, although it is no affine map. -/
theorem linearExtension_abs
    (x : (realBrokenSegment (-1) 0 1 neg_one_lt_zero zero_lt_one).space) :
    linearExtension _ (fun v => |(v : ℝ)|) x = |(x : ℝ)| := by
  refine (congrFun (eq_linearExtension (fun v => |v|) (fun x => |(x : ℝ)|) ?_) x).symm
  intro s hs w hw _
  change |∑ v ∈ s, w v * v| = ∑ v ∈ s, w v * |v|
  rcases (mem_faces_realBrokenSegment.1 hs).2 with hs | hs
  · have h : ∀ v ∈ s, v ≤ 0 := fun v hv => by
      rcases Finset.mem_insert.1 (hs hv) with rfl | h
      · norm_num
      · exact (Finset.mem_singleton.1 h).le
    rw [abs_of_nonpos (Finset.sum_nonpos fun v hv =>
      mul_nonpos_of_nonneg_of_nonpos (hw v hv) (h v hv)), ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun v hv => by rw [abs_of_nonpos (h v hv), mul_neg]
  · have h : ∀ v ∈ s, 0 ≤ v := fun v hv => by
      rcases Finset.mem_insert.1 (hs hv) with rfl | h
      · exact le_rfl
      · exact zero_le_one.trans (Finset.mem_singleton.1 h).ge
    rw [abs_of_nonneg (Finset.sum_nonneg fun v hv => mul_nonneg (hw v hv) (h v hv))]
    exact Finset.sum_congr rfl fun v hv => by rw [abs_of_nonneg (h v hv)]

/-- On the segment from `0` to `1` the square is not the linear extension of its values at the two
vertices: the two agree at the ends alone. -/
theorem linearExtension_sq_eq_iff (x : (realSegment 0 1 zero_lt_one).space) :
    linearExtension _ (fun v => (v : ℝ) ^ 2) x = (x : ℝ) ^ 2 ↔ (x : ℝ) = 0 ∨ (x : ℝ) = 1 := by
  have h : ∀ v : (realSegment 0 1 zero_lt_one).vertices, (v : ℝ) ^ 2 = v := fun v => by
    have hv := (mem_faces_realSegment (hab := zero_lt_one).1 v.2).2 (Finset.mem_singleton_self _)
    rcases Finset.mem_insert.1 hv with h | h
    · simp [h]
    · simp [Finset.mem_singleton.1 h]
  simp_rw [h]
  rw [linearExtension_inclusion]
  constructor
  · intro h'
    have : (x : ℝ) * (x - 1) = 0 := by linarith
    exact (mul_eq_zero.1 this).imp_right sub_eq_zero.1
  · rintro (h' | h') <;> simp [h']

end Published2.GeometricComplex.BarycentricSanity
