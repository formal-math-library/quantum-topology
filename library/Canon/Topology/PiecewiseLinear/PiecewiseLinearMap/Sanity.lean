import Canon.Topology.PiecewiseLinear.PiecewiseLinearMap
import Canon.Topology.PiecewiseLinear.Subdivision
import Canon.Topology.PiecewiseLinear.Subdivision.Sanity
import Canon.Topology.PiecewiseLinear.CombinatorialManifold.Basic
import Canon.Lemmas.PiecewiseLinear.SegmentMaps
import Canon.Lemmas.SimplicialComplex.Barycentric
import Canon.Lemmas.SimplicialComplex.PLComposition
import Mathlib.Analysis.Convex.Topology
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Tests for simplexwise linear and piecewise linear maps

Simplexwise linear maps. The identity is one, they compose, and a simplexwise linear map is
determined by its values at the vertices. The hat map `x ↦ 1 - |2 * x - 1|`, with the value `1`
at the vertex `1/2` and `0` at the vertices `0` and `1`, is simplexwise linear from the unit
interval broken at its midpoint to the unit interval; from the unbroken unit interval it is not,
having no single affine formula on the edge. The identity from the unit interval to the broken
unit interval is not simplexwise linear: the edge lies in no simplex of the target. The
homeomorphism of a subdivision is simplexwise linear.

Piecewise linear maps. Simplexwise linear maps are piecewise linear; so are the identity from the
unit interval to the broken one and the hat map of the unit interval, which are not simplexwise
linear, and the map that agrees with the squaring map at `0`, `1/2`, `1` and is linear in
between. The squaring map of the unit interval is not piecewise linear, and neither is the
identity from the unit interval to the complex of its points. A piecewise linear map
followed by a simplexwise linear one is piecewise linear, and piecewise linear maps between
complexes with finitely many faces compose. For a finite complex a piecewise linear
map is piecewise linear as a map to the ambient space, the two notions agree for maps between
complexes that have a greatest simplex, and in finite dimension the map is continuous. For all
complexes, finite or not, a piecewise linear map is continuous for the geometric realisations,
and a map is piecewise linear exactly when it is simplexwise linear on a subdivision with the
identity as its homeomorphism.
-/

namespace Geometry.SimplicialComplex.PiecewiseLinearMapSanity

open Set

section simplexwise

variable {E F G : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
  [AddCommGroup G] [Module ℝ G]

/-- The identity of a complex is simplexwise linear. -/
theorem isSimplexwiseLinear_id (K : SimplicialComplex ℝ E) : K.IsSimplexwiseLinear K id :=
  fun s hs => ⟨s, hs, AffineMap.id ℝ E, fun _ hx => ⟨rfl, hx⟩⟩

/-- Simplexwise linear maps compose. -/
theorem isSimplexwiseLinear_comp {K : SimplicialComplex ℝ E} {L : SimplicialComplex ℝ F}
    {M : SimplicialComplex ℝ G} {g : K.space → L.space} {g' : L.space → M.space}
    (hg : K.IsSimplexwiseLinear L g) (hg' : L.IsSimplexwiseLinear M g') :
    K.IsSimplexwiseLinear M (g' ∘ g) := by
  intro s hs
  obtain ⟨t, ht, a, ha⟩ := hg s hs
  obtain ⟨u, hu, a', ha'⟩ := hg' t ht
  refine ⟨u, hu, a'.comp a, fun x hx => ?_⟩
  have h1 := ha x hx
  have h2 := ha' (g x) (h1.1 ▸ h1.2)
  rw [h1.1] at h2
  exact h2

/-- A simplexwise linear map carries every simplex into a simplex of the target. -/
theorem exists_image_subset_of_isSimplexwiseLinear {K : SimplicialComplex ℝ E}
    {L : SimplicialComplex ℝ F} {g : K.space → L.space} (hg : K.IsSimplexwiseLinear L g)
    {s : Finset E} (hs : s ∈ K.faces) :
    ∃ t ∈ L.faces, ∀ x : K.space, (x : E) ∈ convexHull ℝ (s : Set E) →
      (g x : F) ∈ convexHull ℝ (t : Set F) := by
  obtain ⟨t, ht, a, ha⟩ := hg s hs
  exact ⟨t, ht, fun x hx => (ha x hx).1 ▸ (ha x hx).2⟩

/-- A simplexwise linear map preserves midpoints on every simplex. -/
theorem map_midpoint_of_isSimplexwiseLinear {K : SimplicialComplex ℝ E}
    {L : SimplicialComplex ℝ F} {g : K.space → L.space} (hg : K.IsSimplexwiseLinear L g)
    {s : Finset E} (hs : s ∈ K.faces) (x y z : K.space)
    (hx : (x : E) ∈ convexHull ℝ (s : Set E)) (hy : (y : E) ∈ convexHull ℝ (s : Set E))
    (hz : (z : E) = midpoint ℝ (x : E) (y : E)) :
    (g z : F) = midpoint ℝ (g x : F) (g y : F) := by
  obtain ⟨t, -, a, ha⟩ := hg s hs
  have hzs : (z : E) ∈ convexHull ℝ (s : Set E) :=
    hz ▸ (convex_convexHull ℝ _).midpoint_mem hx hy
  rw [(ha z hzs).1, (ha x hx).1, (ha y hy).1, hz, AffineMap.map_midpoint]

/-- A simplexwise linear map is determined by its values at the vertices. -/
theorem eq_of_isSimplexwiseLinear_of_eq_on_vertices {K : SimplicialComplex ℝ E}
    {L : SimplicialComplex ℝ F} {g g' : K.space → L.space} (hg : K.IsSimplexwiseLinear L g)
    (hg' : K.IsSimplexwiseLinear L g')
    (h : ∀ x : K.space, (x : E) ∈ K.vertices → g x = g' x) : g = g' := by
  funext x
  obtain ⟨s, hs, hxs⟩ := mem_space_iff.1 x.2
  obtain ⟨t, -, a, ha⟩ := hg s hs
  obtain ⟨t', -, a', ha'⟩ := hg' s hs
  have hconv : Convex ℝ {y : E | a y = a' y} := by
    have h0 : {y : E | a y = a' y} = (a - a') ⁻¹' {0} := by
      ext y
      simp [sub_eq_zero]
    rw [h0]
    exact (convex_singleton (0 : F)).affine_preimage _
  have hsub : (s : Set E) ⊆ {y : E | a y = a' y} := fun v hv => by
    have hvs : v ∈ convexHull ℝ (s : Set E) := subset_convexHull ℝ _ hv
    have hv' : v ∈ K.vertices :=
      K.down_closed hs (Finset.singleton_subset_iff.2 hv) (Finset.singleton_nonempty v)
    have h1 := h ⟨v, convexHull_subset_space hs hvs⟩ hv'
    have h2 := (ha ⟨v, convexHull_subset_space hs hvs⟩ hvs).1
    have h3 := (ha' ⟨v, convexHull_subset_space hs hvs⟩ hvs).1
    rw [h1] at h2
    exact h2.symm.trans h3
  have key : a x = a' x := convexHull_min hsub hconv hxs
  exact Subtype.ext (((ha x hxs).1.trans key).trans (ha' x hxs).1.symm)

/-- The homeomorphism of a subdivision is simplexwise linear from the subdividing complex. -/
theorem isSimplexwiseLinear_subdivision {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] {K : SimplicialComplex ℝ E}
    (S : K.Subdivision E') : S.complex.IsSimplexwiseLinear K S.toHomeomorph :=
  S.exists_affineMap

/-- The hat map `x ↦ 1 - |2 * x - 1|` is simplexwise linear from the unit interval broken at its
midpoint to the unit interval: it is the map with the value `1` at the vertex `1/2` and `0` at
the vertices `0` and `1`, equal to `2 * x` on the first edge and to `2 - 2 * x` on the second. -/
theorem isSimplexwiseLinear_hat :
    (realBrokenSegment 0 (1 / 2) 1 one_half_pos one_half_lt_one).IsSimplexwiseLinear
      (realSegment 0 1 zero_lt_one) (mapsTo_hat_realBrokenSegment.restrict _ _ _) := by
  rintro s ⟨-, hs | hs⟩
  · refine ⟨{0, 1}, pair_mem_faces_realSegment zero_lt_one, AffineMap.lineMap 0 2,
      fun x hx => ?_⟩
    have hx' := convexHull_subset_Icc_of_subset_pair one_half_pos.le hs hx
    have h1 : (1 : ℝ) - |2 * (x : ℝ) - 1| = AffineMap.lineMap (0 : ℝ) 2 (x : ℝ) := by
      rw [abs_of_nonpos (by linarith [hx'.2]), AffineMap.lineMap_apply]
      simp only [vsub_eq_sub, vadd_eq_add, smul_eq_mul]
      ring
    refine ⟨h1, (convexHull_coe_pair zero_le_one).ge ?_⟩
    rw [AffineMap.lineMap_apply]
    simp only [vsub_eq_sub, vadd_eq_add, smul_eq_mul]
    constructor <;> linarith [hx'.1, hx'.2]
  · refine ⟨{0, 1}, pair_mem_faces_realSegment zero_lt_one, AffineMap.lineMap 2 0,
      fun x hx => ?_⟩
    have hx' := convexHull_subset_Icc_of_subset_pair one_half_lt_one.le hs hx
    have h1 : (1 : ℝ) - |2 * (x : ℝ) - 1| = AffineMap.lineMap (2 : ℝ) 0 (x : ℝ) := by
      rw [abs_of_nonneg (by linarith [hx'.1]), AffineMap.lineMap_apply]
      simp only [vsub_eq_sub, vadd_eq_add, smul_eq_mul]
      ring
    refine ⟨h1, (convexHull_coe_pair zero_le_one).ge ?_⟩
    rw [AffineMap.lineMap_apply]
    simp only [vsub_eq_sub, vadd_eq_add, smul_eq_mul]
    constructor <;> linarith [hx'.1, hx'.2]

/-- The hat map is not simplexwise linear from the unbroken unit interval to itself: on the edge
it has the values `0`, `1`, `0` at `0`, `1/2`, `1`, which no affine map has. -/
theorem not_isSimplexwiseLinear_hat
    (g : (realSegment 0 1 zero_lt_one).space → (realSegment 0 1 zero_lt_one).space)
    (hg : ∀ x, (g x : ℝ) = 1 - |2 * (x : ℝ) - 1|) :
    ¬ (realSegment 0 1 zero_lt_one).IsSimplexwiseLinear (realSegment 0 1 zero_lt_one) g := by
  intro h
  obtain ⟨t, -, a, ha⟩ := h {0, 1} (pair_mem_faces_realSegment zero_lt_one)
  have key : ∀ x : ℝ, x ∈ Icc (0 : ℝ) 1 → a x = 1 - |2 * x - 1| := fun x hx => by
    have h1 := (ha ⟨x, (space_realSegment zero_lt_one).ge hx⟩
      ((convexHull_coe_pair zero_le_one).ge hx)).1
    rw [hg] at h1
    exact h1.symm
  have h0 := key 0 ⟨le_rfl, zero_le_one⟩
  have h1 := key 1 ⟨zero_le_one, le_rfl⟩
  have h2 := key (midpoint ℝ 0 1) (by rw [midpoint_eq_smul_add]; norm_num)
  rw [AffineMap.map_midpoint, h0, h1] at h2
  simp only [midpoint_eq_smul_add, smul_eq_mul] at h2
  norm_num at h2

/-- The identity from the unit interval to the unit interval broken at its midpoint is not
simplexwise linear: the edge `[0, 1]` lies in neither `[0, 1/2]` nor `[1/2, 1]`. -/
theorem not_isSimplexwiseLinear_id_broken
    (g : (realSegment 0 1 zero_lt_one).space →
      (realBrokenSegment 0 (1 / 2) 1 one_half_pos one_half_lt_one).space)
    (hg : ∀ x, (g x : ℝ) = x) :
    ¬ (realSegment 0 1 zero_lt_one).IsSimplexwiseLinear
      (realBrokenSegment 0 (1 / 2) 1 one_half_pos one_half_lt_one) g := by
  intro h
  obtain ⟨t, ht, a, ha⟩ := h {0, 1} (pair_mem_faces_realSegment zero_lt_one)
  have key : ∀ x : ℝ, x ∈ Icc (0 : ℝ) 1 → x ∈ convexHull ℝ (t : Set ℝ) := fun x hx => by
    have h1 := ha ⟨x, (space_realSegment zero_lt_one).ge hx⟩
      ((convexHull_coe_pair zero_le_one).ge hx)
    rw [← h1.1, hg] at h1
    exact h1.2
  rcases ht.2 with h' | h'
  · have h1 := convexHull_subset_Icc_of_subset_pair one_half_pos.le h'
      (key 1 ⟨zero_le_one, le_rfl⟩)
    norm_num at h1
  · have h0 := convexHull_subset_Icc_of_subset_pair one_half_lt_one.le h'
      (key 0 ⟨le_rfl, zero_le_one⟩)
    norm_num at h0

end simplexwise

section piecewise

variable {E F G : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
  [AddCommGroup G] [Module ℝ G]

/-- The identity of the common polyhedron of two complexes `T` and `K` is simplexwise linear from
`T` to `K` exactly when every simplex of `T` lies in a simplex of `K`. -/
theorem isSimplexwiseLinear_setCongr_iff {T K : SimplicialComplex ℝ E} (h : T.space = K.space) :
    T.IsSimplexwiseLinear K (Equiv.setCongr h) ↔ ∀ s ∈ T.faces, ∃ t ∈ K.faces,
      convexHull ℝ (s : Set E) ⊆ convexHull ℝ (t : Set E) := by
  refine ⟨fun hT s hs => ?_, fun hT s hs => ?_⟩
  · obtain ⟨t, ht, a, ha⟩ := hT s hs
    refine ⟨t, ht, fun x hx => ?_⟩
    have h1 := ha ⟨x, convexHull_subset_space hs hx⟩ hx
    rw [← h1.1] at h1
    exact h1.2
  · obtain ⟨t, ht, hst⟩ := hT s hs
    exact ⟨t, ht, AffineMap.id ℝ E, fun x hx => ⟨rfl, hst hx⟩⟩

/-- In a complex, a simplex contains only finitely many simplices. -/
theorem finite_setOf_convexHull_subset (K : SimplicialComplex ℝ E) {t : Finset E}
    (ht : t ∈ K.faces) :
    {s ∈ K.faces | convexHull ℝ (s : Set E) ⊆ convexHull ℝ (t : Set E)}.Finite := by
  refine (Finset.finite_toSet t.powerset).subset fun s hs => ?_
  refine Finset.mem_coe.2 (Finset.mem_powerset.2 fun v hv => ?_)
  have hv1 : ({v} : Finset E) ∈ K.faces :=
    K.down_closed hs.1 (Finset.singleton_subset_iff.2 hv) (Finset.singleton_nonempty v)
  have hv2 : v ∈ convexHull ℝ ((({v} : Finset E) : Set E) ∩ (t : Set E)) :=
    K.inter_subset_convexHull hv1 ht
      ⟨subset_convexHull ℝ _ (Finset.mem_coe.2 (Finset.mem_singleton_self v)),
        hs.2 (subset_convexHull ℝ _ hv)⟩
  by_contra hvt
  have h0 : ((({v} : Finset E) : Set E) ∩ (t : Set E)) = ∅ := by
    ext w
    simp only [Finset.coe_singleton, mem_inter_iff, mem_singleton_iff, Finset.mem_coe,
      mem_empty_iff_false, iff_false, not_and]
    rintro rfl
    exact hvt
  rw [h0, convexHull_empty] at hv2
  exact hv2

/-- If two complexes have one polyhedron and every simplex of `T` lies in a simplex of `K`, then
every point of a simplex of `K` lies in a simplex of `T` inside that simplex: the simplex of `T`
that has the point in its interior. -/
theorem exists_face_subset_of_mem {T K : SimplicialComplex ℝ E} (h : T.space = K.space)
    (h1 : ∀ s ∈ T.faces, ∃ t ∈ K.faces,
      convexHull ℝ (s : Set E) ⊆ convexHull ℝ (t : Set E))
    {t : Finset E} (ht : t ∈ K.faces) {x : E} (hx : x ∈ convexHull ℝ (t : Set E)) :
    ∃ s ∈ T.faces, x ∈ convexHull ℝ (s : Set E) ∧
      convexHull ℝ (s : Set E) ⊆ convexHull ℝ (t : Set E) := by
  classical
  obtain ⟨r, hr, hxr⟩ := mem_space_iff.1 (h.ge (convexHull_subset_space ht hx))
  obtain ⟨w, hw0, hw1, hwx⟩ := Finset.mem_convexHull'.1 hxr
  set s := r.filter fun i => w i ≠ 0 with hsdef
  have hs1 : ∑ i ∈ s, w i = 1 := by rw [hsdef, Finset.sum_filter_ne_zero, hw1]
  have hsx : ∑ i ∈ s, w i • i = x := by
    rw [hsdef, Finset.sum_filter_of_ne (p := fun i => w i ≠ 0)
      fun i _ hi h0 => hi (by rw [h0, zero_smul]), hwx]
  have hs0 : ∀ i ∈ s, 0 < w i := fun i hi =>
    lt_of_le_of_ne (hw0 i (Finset.mem_filter.1 hi).1) (Finset.mem_filter.1 hi).2.symm
  have hs : s ∈ T.faces := T.down_closed hr (Finset.filter_subset _ _)
    (Finset.nonempty_of_sum_ne_zero (f := w) (hs1 ▸ one_ne_zero))
  refine ⟨s, hs, Finset.mem_convexHull'.2 ⟨w, fun i hi => (hs0 i hi).le, hs1, hsx⟩, ?_⟩
  obtain ⟨t', ht', hst'⟩ := h1 s hs
  have hxt' : x ∈ convexHull ℝ (t' : Set E) :=
    hst' (Finset.mem_convexHull'.2 ⟨w, fun i hi => (hs0 i hi).le, hs1, hsx⟩)
  have hxi := K.inter_subset_convexHull ht' ht ⟨hxt', hx⟩
  rw [← Finset.coe_inter, Finset.mem_convexHull'] at hxi
  obtain ⟨u, -, hu1, hux⟩ := hxi
  have hv : ∀ i : s, (i : E) ∈ convexHull ℝ (t' : Set E) := fun i =>
    hst' (subset_convexHull ℝ _ i.2)
  choose μ hμ0 hμ1 hμx using fun i => Finset.mem_convexHull'.1 (hv i)
  -- The weights of `x` in `t'` are those of the vertices of `s`, averaged by `w`.
  have key := eq_of_sum_smul_eq (K.indep ht') (w := fun v => ∑ i : s, w i * μ i v)
    (w' := fun v => if v ∈ t' ∩ t then u v else 0)
    (by
      rw [Finset.sum_comm, Finset.sum_ite_mem, Finset.inter_eq_right.2 Finset.inter_subset_left,
        hu1]
      simp only [← Finset.mul_sum, hμ1, mul_one]
      rw [Finset.sum_coe_sort s w, hs1])
    (by
      simp only [ite_smul, zero_smul, Finset.sum_smul]
      rw [Finset.sum_comm, Finset.sum_ite_mem, Finset.inter_eq_right.2 Finset.inter_subset_left,
        hux]
      simp only [mul_smul, ← Finset.smul_sum, hμx]
      rw [Finset.sum_coe_sort s fun i => w i • i, hsx])
  refine convexHull_min (fun i hi => ?_) (convex_convexHull ℝ _)
  have hzero : ∀ v ∈ t', v ∉ t' ∩ t → μ ⟨i, hi⟩ v = 0 := fun v hv' hvt => by
    have h0 : ∑ j : s, w j * μ j v = if v ∈ t' ∩ t then u v else 0 := key v hv'
    rw [if_neg hvt] at h0
    have hnn : ∀ j ∈ (Finset.univ : Finset s), (0 : ℝ) ≤ w j * μ j v := fun j _ =>
      mul_nonneg (hs0 j j.2).le (hμ0 j v hv')
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 h0 ⟨i, hi⟩ (Finset.mem_univ _)
    exact (mul_eq_zero.1 h2).resolve_left (hs0 i hi).ne'
  refine convexHull_mono (Finset.coe_subset.2 (Finset.inter_subset_right (s₁ := t')))
    (Finset.mem_convexHull'.2
      ⟨μ ⟨i, hi⟩, fun v hv' => hμ0 _ v (Finset.mem_inter.1 hv').1, ?_, ?_⟩)
  · rw [Finset.sum_subset Finset.inter_subset_left hzero, hμ1]
  · rw [Finset.sum_subset Finset.inter_subset_left fun v hv' hvt => by
      rw [hzero v hv' hvt, zero_smul], hμx]

/-- A simplexwise linear map is piecewise linear: the complex is a subdivision of itself. -/
theorem isPiecewiseLinear_of_isSimplexwiseLinear {K : SimplicialComplex ℝ E}
    {L : SimplicialComplex ℝ F} {g : K.space → L.space} (hg : K.IsSimplexwiseLinear L g) :
    K.IsPiecewiseLinear L g :=
  ⟨K, rfl, isSimplexwiseLinear_id K, fun _ ht => finite_setOf_convexHull_subset K ht, hg⟩

/-- The identity of a complex is piecewise linear. -/
theorem isPiecewiseLinear_id (K : SimplicialComplex ℝ E) : K.IsPiecewiseLinear K id :=
  isPiecewiseLinear_of_isSimplexwiseLinear (isSimplexwiseLinear_id K)

/-- A piecewise linear map followed by a simplexwise linear map is piecewise linear. -/
theorem isPiecewiseLinear_comp_of_isSimplexwiseLinear {K : SimplicialComplex ℝ E}
    {L : SimplicialComplex ℝ F} {M : SimplicialComplex ℝ G} {f : K.space → L.space}
    {g : L.space → M.space} (hf : K.IsPiecewiseLinear L f) (hg : L.IsSimplexwiseLinear M g) :
    K.IsPiecewiseLinear M (g ∘ f) := by
  obtain ⟨T, h, h1, h2, h3⟩ := hf
  have h4 : T.IsSimplexwiseLinear M (g ∘ (f ∘ Equiv.setCongr h)) := isSimplexwiseLinear_comp h3 hg
  exact ⟨T, h, h1, h2, h4⟩

/-- Piecewise linear maps between complexes with finitely many faces compose: the subdivision for
the first map has a subdivision each of whose simplices the first map carries into a simplex of
the subdivision for the second map. -/
theorem isPiecewiseLinear_comp {K : SimplicialComplex ℝ E} {L : SimplicialComplex ℝ F}
    {M : SimplicialComplex ℝ G} (hK : K.faces.Finite) (hL : L.faces.Finite)
    {f : K.space → L.space} {g : L.space → M.space} (hf : K.IsPiecewiseLinear L f)
    (hg : L.IsPiecewiseLinear M g) : K.IsPiecewiseLinear M (g ∘ f) := by
  obtain ⟨T, hTK, hTid, hTfin, hTf⟩ := hf
  obtain ⟨S, hSL, hSid, hSfin, hSg⟩ := hg
  have hTid' := (isSimplexwiseLinear_setCongr_iff hTK).1 hTid
  have hSid' := (isSimplexwiseLinear_setCongr_iff hSL).1 hSid
  have hT : T.faces.Finite := by
    refine (hK.biUnion fun t ht => hTfin t ht).subset fun s hs => ?_
    obtain ⟨t, ht, hst⟩ := hTid' s hs
    exact mem_biUnion ht ⟨hs, hst⟩
  have hS : S.faces.Finite := by
    refine (hL.biUnion fun t ht => hSfin t ht).subset fun s hs => ?_
    obtain ⟨t, ht, hst⟩ := hSid' s hs
    exact mem_biUnion ht ⟨hs, hst⟩
  choose! t ht a ha using hTf
  have haS : ∀ s ∈ T.faces, a s '' convexHull ℝ (s : Set E) ⊆ S.space := by
    rintro s hs _ ⟨x, hx, rfl⟩
    rw [hSL]
    exact L.convexHull_subset_space (ht s hs)
      (ha s hs ⟨x, T.convexHull_subset_space hs hx⟩ hx).2
  obtain ⟨T', hT', hsp, href, himage⟩ := exists_subdivision_image_subset T hT S hS a haS
  refine ⟨T', hsp.trans hTK, (isSimplexwiseLinear_setCongr_iff (hsp.trans hTK)).2 fun σ hσ => ?_,
    fun _ _ => hT'.subset fun s hs => hs.1, fun σ hσ => ?_⟩
  · obtain ⟨s, hs, hσs⟩ := href σ hσ
    obtain ⟨t', ht', hst'⟩ := hTid' s hs
    exact ⟨t', ht', hσs.trans hst'⟩
  · obtain ⟨s, hs, hσs⟩ := href σ hσ
    obtain ⟨u, hu, hDu⟩ := himage σ hσ s hs hσs
    obtain ⟨m, hm, b, hb⟩ := hSg u hu
    refine ⟨m, hm, b.comp (a s), fun x hx => ?_⟩
    have hxT : (x : E) ∈ T.space := hsp ▸ x.2
    have h1 := (ha s hs ⟨x, hxT⟩ (hσs hx)).1
    have hu' : a s x ∈ convexHull ℝ (u : Set F) := hDu (mem_image_of_mem _ hx)
    have h2 := hb ⟨a s x, S.convexHull_subset_space hu hu'⟩ hu'
    have hfx : f (Equiv.setCongr (hsp.trans hTK) x) =
        Equiv.setCongr hSL ⟨a s x, S.convexHull_subset_space hu hu'⟩ := Subtype.ext h1
    show ((g (f (Equiv.setCongr (hsp.trans hTK) x)) : M.space) : G) = b (a s x) ∧
      b (a s x) ∈ convexHull ℝ (m : Set G)
    rw [hfx]
    exact h2

/-- The identity from the unit interval to the unit interval broken at its midpoint is piecewise
linear and not simplexwise linear: the broken interval subdivides the unit interval, and the edge
`[0, 1]` lies in no simplex of the broken interval. -/
theorem isPiecewiseLinear_id_broken :
    (realSegment 0 1 zero_lt_one).IsPiecewiseLinear
        (realBrokenSegment 0 (1 / 2) 1 one_half_pos one_half_lt_one)
        (mapsTo_id_realSegment_realBrokenSegment.restrict _ _ _) ∧
      ¬ (realSegment 0 1 zero_lt_one).IsSimplexwiseLinear
        (realBrokenSegment 0 (1 / 2) 1 one_half_pos one_half_lt_one)
        (mapsTo_id_realSegment_realBrokenSegment.restrict _ _ _) := by
  refine ⟨⟨realBrokenSegment 0 (1 / 2) 1 one_half_pos one_half_lt_one,
    (space_realBrokenSegment _ _).trans (space_realSegment _).symm, ?_, fun t _ => ?_, ?_⟩,
    not_isSimplexwiseLinear_id_broken _ fun _ => rfl⟩
  · refine (isSimplexwiseLinear_setCongr_iff _).2 fun s hs =>
      ⟨{0, 1}, pair_mem_faces_realSegment zero_lt_one, fun x hx => ?_⟩
    exact (convexHull_coe_pair zero_le_one).ge
      (space_realBrokenSegment one_half_pos one_half_lt_one ▸ convexHull_subset_space hs hx)
  · exact (finite_faces_realBrokenSegment one_half_pos one_half_lt_one).subset fun s hs => hs.1
  · exact fun s hs => ⟨s, hs, AffineMap.id ℝ ℝ, fun x hx => ⟨rfl, hx⟩⟩

/-- The hat map `x ↦ 1 - |2 * x - 1|` of the unit interval is piecewise linear and not
simplexwise linear: it is simplexwise linear on the interval broken at its midpoint, and on the
edge `[0, 1]` it has the values `0`, `1`, `0` at `0`, `1/2`, `1`, which no affine map has. -/
theorem isPiecewiseLinear_hat :
    (realSegment 0 1 zero_lt_one).IsPiecewiseLinear (realSegment 0 1 zero_lt_one)
        (mapsTo_hat_realSegment.restrict _ _ _) ∧
      ¬ (realSegment 0 1 zero_lt_one).IsSimplexwiseLinear (realSegment 0 1 zero_lt_one)
        (mapsTo_hat_realSegment.restrict _ _ _) := by
  refine ⟨⟨realBrokenSegment 0 (1 / 2) 1 one_half_pos one_half_lt_one,
    (space_realBrokenSegment _ _).trans (space_realSegment _).symm, ?_, fun t _ => ?_,
    isSimplexwiseLinear_hat⟩, not_isSimplexwiseLinear_hat _ fun _ => rfl⟩
  · refine (isSimplexwiseLinear_setCongr_iff _).2 fun s hs =>
      ⟨{0, 1}, pair_mem_faces_realSegment zero_lt_one, fun x hx => ?_⟩
    exact (convexHull_coe_pair zero_le_one).ge
      (space_realBrokenSegment one_half_pos one_half_lt_one ▸ convexHull_subset_space hs hx)
  · exact (finite_faces_realBrokenSegment one_half_pos one_half_lt_one).subset fun s hs => hs.1

/-- The map that agrees with the squaring map at the vertices `0`, `1/2`, `1` of the broken unit
interval and is linear on its two edges, `x ↦ max (x / 2) (3 * x / 2 - 1 / 2)`, is a piecewise
linear map of the unit interval. -/
theorem isPiecewiseLinear_secant :
    (realSegment 0 1 zero_lt_one).IsPiecewiseLinear (realSegment 0 1 zero_lt_one)
        (mapsTo_secant_realSegment.restrict _ _ _) ∧
      ∀ x : (realSegment 0 1 zero_lt_one).space, (x : ℝ) ∈ ({0, 1 / 2, 1} : Set ℝ) →
        (mapsTo_secant_realSegment.restrict _ _ _ x : ℝ) = (x : ℝ) ^ 2 := by
  refine ⟨⟨realBrokenSegment 0 (1 / 2) 1 one_half_pos one_half_lt_one,
    (space_realBrokenSegment _ _).trans (space_realSegment _).symm, ?_, fun t _ => ?_, ?_⟩, ?_⟩
  · refine (isSimplexwiseLinear_setCongr_iff _).2 fun s hs =>
      ⟨{0, 1}, pair_mem_faces_realSegment zero_lt_one, fun x hx => ?_⟩
    exact (convexHull_coe_pair zero_le_one).ge
      (space_realBrokenSegment one_half_pos one_half_lt_one ▸ convexHull_subset_space hs hx)
  · exact (finite_faces_realBrokenSegment one_half_pos one_half_lt_one).subset fun s hs => hs.1
  · rintro s ⟨-, hs | hs⟩
    · refine ⟨{0, 1}, pair_mem_faces_realSegment zero_lt_one, AffineMap.lineMap 0 (1 / 2),
        fun x hx => ?_⟩
      have hx' := convexHull_subset_Icc_of_subset_pair one_half_pos.le hs hx
      have h1 : max ((x : ℝ) / 2) (3 * (x : ℝ) / 2 - 1 / 2)
          = AffineMap.lineMap (0 : ℝ) (1 / 2) (x : ℝ) := by
        rw [max_eq_left (by linarith [hx'.2]), AffineMap.lineMap_apply]
        simp only [vsub_eq_sub, vadd_eq_add, smul_eq_mul]
        ring
      refine ⟨h1, (convexHull_coe_pair zero_le_one).ge ?_⟩
      rw [AffineMap.lineMap_apply]
      simp only [vsub_eq_sub, vadd_eq_add, smul_eq_mul]
      constructor <;> linarith [hx'.1, hx'.2]
    · refine ⟨{0, 1}, pair_mem_faces_realSegment zero_lt_one, AffineMap.lineMap (-1 / 2) 1,
        fun x hx => ?_⟩
      have hx' := convexHull_subset_Icc_of_subset_pair one_half_lt_one.le hs hx
      have h1 : max ((x : ℝ) / 2) (3 * (x : ℝ) / 2 - 1 / 2)
          = AffineMap.lineMap (-1 / 2 : ℝ) 1 (x : ℝ) := by
        rw [max_eq_right (by linarith [hx'.1]), AffineMap.lineMap_apply]
        simp only [vsub_eq_sub, vadd_eq_add, smul_eq_mul]
        ring
      refine ⟨h1, (convexHull_coe_pair zero_le_one).ge ?_⟩
      rw [AffineMap.lineMap_apply]
      simp only [vsub_eq_sub, vadd_eq_add, smul_eq_mul]
      constructor <;> linarith [hx'.1, hx'.2]
  · intro x hx
    change max ((x : ℝ) / 2) (3 * (x : ℝ) / 2 - 1 / 2) = (x : ℝ) ^ 2
    rcases hx with h | h | h <;> rw [h] <;> norm_num

/-- A complex with the polyhedron of the unit interval that puts only finitely many of its
simplices into the edge `[0, 1]` has a simplex with two distinct vertices: finitely many points
do not fill the interval. -/
theorem exists_ne_of_space_eq_Icc {T : SimplicialComplex ℝ ℝ} (hsp : T.space = Icc (0 : ℝ) 1)
    (h2 : {s ∈ T.faces | convexHull ℝ (s : Set ℝ) ⊆
      convexHull ℝ ((({0, 1} : Finset ℝ) : Set ℝ))}.Finite) :
    ∃ s ∈ T.faces, ∃ p ∈ s, ∃ q ∈ s, p ≠ q := by
  have hfin : T.faces.Finite := by
    refine h2.subset fun s hs => ⟨hs, ?_⟩
    exact (convexHull_subset_space hs).trans
      (hsp.le.trans (convexHull_coe_pair zero_le_one).ge)
  have hex : ∃ s ∈ T.faces, 1 < s.card := by
    by_contra hno
    have hsub : T.space ⊆ ⋃ s ∈ T.faces, (s : Set ℝ) := fun x hx => by
      obtain ⟨s, hs, hxs⟩ := mem_space_iff.1 hx
      have hc : s.card = 1 := le_antisymm (not_lt.1 fun hlt => hno ⟨s, hs, hlt⟩)
        (Finset.card_pos.2 (T.nonempty_of_mem_faces hs))
      obtain ⟨v, rfl⟩ := Finset.card_eq_one.1 hc
      rw [Finset.coe_singleton, convexHull_singleton] at hxs
      exact mem_biUnion hs (by rw [Finset.coe_singleton]; exact hxs)
    have hfin' : (⋃ s ∈ T.faces, (s : Set ℝ)).Finite :=
      hfin.biUnion fun s _ => Finset.finite_toSet s
    exact (hsp ▸ Icc_infinite (zero_lt_one' ℝ)) (hfin'.subset hsub)
  obtain ⟨s, hs, hcard⟩ := hex
  exact ⟨s, hs, Finset.one_lt_card.1 hcard⟩

/-- The target complex is part of the notion. The identity of the unit interval, read as a map
to the complex whose simplices are the points of the unit interval, is not piecewise linear: a
subdivision has an edge, and the identity takes no edge into a point. -/
theorem not_isPiecewiseLinear_id_points
    (g : (realSegment 0 1 zero_lt_one).space → (ofPoints (Icc (0 : ℝ) 1)).space)
    (hg : ∀ x, (g x : ℝ) = x) :
    ¬ (realSegment 0 1 zero_lt_one).IsPiecewiseLinear (ofPoints (Icc (0 : ℝ) 1)) g := by
  rintro ⟨T, h, h1, h2, h3⟩
  obtain ⟨s, hs, p, hp, q, hq, hpq⟩ := exists_ne_of_space_eq_Icc
    (h.trans (space_realSegment zero_lt_one)) (h2 {0, 1} (pair_mem_faces_realSegment zero_lt_one))
  obtain ⟨t, ⟨y, -, rfl⟩, a, ha⟩ := h3 s hs
  have key : ∀ x : ℝ, x ∈ convexHull ℝ (s : Set ℝ) → x = y := fun x hx => by
    have h4 := ha ⟨x, convexHull_subset_space hs hx⟩ hx
    rw [← h4.1, Function.comp_apply, hg, Finset.coe_singleton, convexHull_singleton,
      mem_singleton_iff] at h4
    exact h4.2
  exact hpq ((key p (subset_convexHull ℝ _ hp)).trans (key q (subset_convexHull ℝ _ hq)).symm)

/-- The squaring map of the unit interval is not piecewise linear: a subdivision has only
finitely many simplices, so one of them is an edge, and the squaring map is affine on no edge. -/
theorem not_isPiecewiseLinear_sq
    (g : (realSegment 0 1 zero_lt_one).space → (realSegment 0 1 zero_lt_one).space)
    (hg : ∀ x, (g x : ℝ) = (x : ℝ) ^ 2) :
    ¬ (realSegment 0 1 zero_lt_one).IsPiecewiseLinear (realSegment 0 1 zero_lt_one) g := by
  rintro ⟨T, h, h1, h2, h3⟩
  obtain ⟨s, hs, p, hp, q, hq, hpq⟩ := exists_ne_of_space_eq_Icc
    (h.trans (space_realSegment zero_lt_one)) (h2 {0, 1} (pair_mem_faces_realSegment zero_lt_one))
  obtain ⟨t, -, a, ha⟩ := h3 s hs
  have hps : p ∈ convexHull ℝ (s : Set ℝ) := subset_convexHull ℝ _ hp
  have hqs : q ∈ convexHull ℝ (s : Set ℝ) := subset_convexHull ℝ _ hq
  have hms : midpoint ℝ p q ∈ convexHull ℝ (s : Set ℝ) :=
    (convex_convexHull ℝ _).midpoint_mem hps hqs
  have key : ∀ x : ℝ, x ∈ convexHull ℝ (s : Set ℝ) → a x = x ^ 2 := fun x hx => by
    have h4 := (ha ⟨x, convexHull_subset_space hs hx⟩ hx).1
    rw [Function.comp_apply, hg] at h4
    exact h4.symm
  have hm := key _ hms
  rw [AffineMap.map_midpoint, key p hps, key q hqs] at hm
  simp only [midpoint_eq_smul_add, smul_eq_mul, invOf_eq_inv] at hm
  have hzero : (p - q) ^ 2 = 0 := by
    have e : (p - q) ^ 2 = 4 * (2⁻¹ * (p ^ 2 + q ^ 2) - (2⁻¹ * (p + q)) ^ 2) := by ring
    rw [e, hm]
    ring
  exact hpq (sub_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 hzero))

/-- For a finite complex, a piecewise linear map to a complex is piecewise linear as a map to
the ambient space of the target (`Geometry.SimplicialComplex.IsPLMap`). -/
theorem isPLMap_of_isPiecewiseLinear {K : SimplicialComplex ℝ E} {L : SimplicialComplex ℝ F}
    {f : K.space → L.space} (hK : K.faces.Finite) (hf : K.IsPiecewiseLinear L f) :
    K.IsPLMap fun x => (f x : F) := by
  obtain ⟨T, h, h1, h2, h3⟩ := hf
  have hT : T.faces.Finite := by
    refine (hK.biUnion fun t ht => h2 t ht).subset fun s hs => ?_
    obtain ⟨t, ht, hst⟩ := (isSimplexwiseLinear_setCongr_iff h).1 h1 s hs
    exact mem_biUnion ht ⟨hs, hst⟩
  refine ⟨hK, T, hT, h, fun s hs => ?_⟩
  obtain ⟨t, -, a, ha⟩ := h3 s hs
  exact ⟨a, fun x hx => (ha ((Equiv.setCongr h).symm x) hx).1⟩

/-- For complexes that have a greatest simplex, such as the standard simplices, a map is
piecewise linear exactly when it is piecewise linear as a map to the ambient space of the
target. -/
theorem isPiecewiseLinear_iff_isPLMap_of_top {K : SimplicialComplex ℝ E}
    {L : SimplicialComplex ℝ F} {f : K.space → L.space} {t₀ : Finset E} (ht₀ : t₀ ∈ K.faces)
    (hK : K.space ⊆ convexHull ℝ (t₀ : Set E)) {u₀ : Finset F} (hu₀ : u₀ ∈ L.faces)
    (hL : L.space ⊆ convexHull ℝ (u₀ : Set F)) :
    K.IsPiecewiseLinear L f ↔ K.IsPLMap fun x => (f x : F) := by
  have hfin : K.faces.Finite := (finite_setOf_convexHull_subset K ht₀).subset fun s hs =>
    ⟨hs, (convexHull_subset_space hs).trans hK⟩
  refine ⟨isPLMap_of_isPiecewiseLinear hfin, ?_⟩
  rintro ⟨-, T, hT, h, hT'⟩
  refine ⟨T, h, (isSimplexwiseLinear_setCongr_iff h).2 fun s hs =>
    ⟨t₀, ht₀, (convexHull_subset_space hs).trans (h.le.trans hK)⟩,
    fun t _ => hT.subset fun s hs => hs.1, fun s hs => ?_⟩
  obtain ⟨a, ha⟩ := hT' s hs
  refine ⟨u₀, hu₀, a, fun x hx => ?_⟩
  have h1 : ((f ∘ Equiv.setCongr h) x : F) = a x := ha (Equiv.setCongr h x) hx
  exact ⟨h1, h1 ▸ hL ((f ∘ Equiv.setCongr h) x).2⟩

end piecewise

section normed

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- An affine map between normed spaces is continuous on the convex hull of a finite set, also
when the spaces have infinite dimension. -/
theorem continuous_affineMap_convexHull [NormedAddCommGroup F] [NormedSpace ℝ F]
    (a : E →ᵃ[ℝ] F) (s : Finset E) :
    Continuous fun x : convexHull ℝ (s : Set E) => a x := by
  have hW : ∀ x : convexHull ℝ (s : Set E), (x : E) ∈ Submodule.span ℝ (s : Set E) :=
    fun x => convexHull_min Submodule.subset_span (Submodule.convex _) x.2
  have : FiniteDimensional ℝ (Submodule.span ℝ (s : Set E)) :=
    FiniteDimensional.span_of_finite ℝ s.finite_toSet
  have hlin : Continuous fun x : convexHull ℝ (s : Set E) =>
      (a.linear.comp (Submodule.span ℝ (s : Set E)).subtype) ⟨x, hW x⟩ :=
    (LinearMap.continuous_of_finiteDimensional _).comp (continuous_subtype_val.subtype_mk hW)
  refine (hlin.add (continuous_const (y := a 0))).congr fun x => ?_
  exact (congrFun a.decomp x).symm

/-- If the simplices of `T` lie in those of `K`, finitely many in each, and the two polyhedra
agree, then a map that is continuous on every simplex of `T` is continuous on the geometric
realisation of `K`. -/
theorem continuous_weakTopology_of_subdivision {X : Type*} {tX : TopologicalSpace X}
    {T K : SimplicialComplex ℝ E} (h : T.space = K.space)
    (h1 : T.IsSimplexwiseLinear K (Equiv.setCongr h))
    (h2 : ∀ t ∈ K.faces,
      {s ∈ T.faces | convexHull ℝ (s : Set E) ⊆ convexHull ℝ (t : Set E)}.Finite)
    (g : K.space → X) (hg : ∀ s (hs : s ∈ T.faces), Continuous
      fun x : convexHull ℝ (s : Set E) => g ⟨x, h.le (convexHull_subset_space hs x.2)⟩) :
    @Continuous _ _ K.weakTopology tX g := by
  refine continuous_iSup_dom.2 fun t => continuous_coinduced_dom.2 ?_
  have hfin : Finite {s ∈ T.faces | convexHull ℝ (s : Set E) ⊆ convexHull ℝ (t.1 : Set E)} :=
    (h2 t.1 t.2).to_subtype
  refine LocallyFinite.continuous
    (f := fun s : {s ∈ T.faces | convexHull ℝ (s : Set E) ⊆ convexHull ℝ (t.1 : Set E)} =>
      {x : convexHull ℝ (t.1 : Set E) | (x : E) ∈ convexHull ℝ ((s : Finset E) : Set E)})
    (locallyFinite_of_finite _) ?_ (fun s => ?_) fun s => ?_
  · refine eq_univ_of_forall fun x => ?_
    obtain ⟨s, hs, hxs, hst⟩ := exists_face_subset_of_mem h
      ((isSimplexwiseLinear_setCongr_iff h).1 h1) t.2 x.2
    exact mem_iUnion.2 ⟨⟨s, hs, hst⟩, hxs⟩
  · exact ((s : Finset E).finite_toSet.isClosed_convexHull ℝ).preimage continuous_subtype_val
  · refine continuousOn_iff_continuous_domRestrict.2 ?_
    exact (hg s s.2.1).comp
      ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk fun x => x.2)

/-- **Continuity.** A piecewise linear map is a continuous map of the underlying spaces, the
geometric realisations of the two complexes, whether they are finite or not. -/
theorem continuous_weakTopology_of_isPiecewiseLinear [NormedAddCommGroup F] [NormedSpace ℝ F]
    {K : SimplicialComplex ℝ E} {L : SimplicialComplex ℝ F} {f : K.space → L.space}
    (hf : K.IsPiecewiseLinear L f) : @Continuous _ _ K.weakTopology L.weakTopology f := by
  obtain ⟨T, h, h1, h2, h3⟩ := hf
  refine continuous_weakTopology_of_subdivision h h1 h2 f fun s hs => ?_
  obtain ⟨u, hu, a, ha⟩ := h3 s hs
  have hmem : ∀ x : convexHull ℝ (s : Set E), a x ∈ convexHull ℝ (u : Set F) :=
    fun x => (ha ⟨x, convexHull_subset_space hs x.2⟩ x.2).2
  have hc := @Continuous.comp _ _ _ _ _ L.weakTopology _ _
    (Subdivision.Sanity.continuous_simplex L u hu)
    ((continuous_affineMap_convexHull a s).subtype_mk hmem)
  exact @Continuous.congr _ _ _ L.weakTopology _ _ hc fun x =>
    Subtype.ext (ha ⟨x, convexHull_subset_space hs x.2⟩ x.2).1.symm

/-- The barycentre of a simplex lies in no simplex of the complex that does not contain it. -/
theorem subset_of_barycentre_mem {T : SimplicialComplex ℝ E} {s s' : Finset E} (hs : s ∈ T.faces)
    (hs' : s' ∈ T.faces)
    (hb : ∑ i ∈ s, (s.card : ℝ)⁻¹ • i ∈ convexHull ℝ (s' : Set E)) : s ⊆ s' := by
  classical
  have hcard : (s.card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.2 (Finset.card_pos.2 (T.nonempty_of_mem_faces hs)).ne'
  have h1 : ∑ _i ∈ s, (s.card : ℝ)⁻¹ = 1 := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hcard]
  have hbs : ∑ i ∈ s, (s.card : ℝ)⁻¹ • i ∈ convexHull ℝ (s : Set E) :=
    Finset.mem_convexHull'.2
      ⟨fun _ => (s.card : ℝ)⁻¹, fun _ _ => inv_nonneg.2 (Nat.cast_nonneg _), h1, rfl⟩
  have hint := T.inter_subset_convexHull hs hs' ⟨hbs, hb⟩
  rw [← Finset.coe_inter, Finset.mem_convexHull'] at hint
  obtain ⟨w, -, hw1, hwx⟩ := hint
  have key := eq_of_sum_smul_eq (T.indep hs) (w := fun _ => (s.card : ℝ)⁻¹)
    (w' := fun i => if i ∈ s ∩ s' then w i else 0)
    (by rw [h1, Finset.sum_ite_mem, Finset.inter_eq_right.2 Finset.inter_subset_left, hw1])
    (by
      simp only [ite_smul, zero_smul]
      rw [Finset.sum_ite_mem, Finset.inter_eq_right.2 Finset.inter_subset_left, hwx])
  intro i hi
  by_contra hi'
  have := key i hi
  rw [if_neg fun h => hi' (Finset.mem_inter.1 h).2] at this
  exact inv_ne_zero hcard this

/-- A subdivision with the identity as its homeomorphism puts only finitely many simplices into
each simplex: their barycentres form a closed discrete subset of a compact simplex. -/
theorem finite_setOf_subset_of_subdivision {K : SimplicialComplex ℝ E} (S : K.Subdivision E)
    (hS : ∀ x, (S.toHomeomorph x : E) = x) {t : Finset E} (ht : t ∈ K.faces) :
    {s ∈ S.complex.faces | convexHull ℝ (s : Set E) ⊆ convexHull ℝ (t : Set E)}.Finite := by
  let _ : TopologicalSpace S.complex.space := S.complex.weakTopology
  let _ : TopologicalSpace K.space := K.weakTopology
  set J := {s ∈ S.complex.faces | convexHull ℝ (s : Set E) ⊆ convexHull ℝ (t : Set E)}
  have hmem : ∀ s : J, ∑ i ∈ s.1, (s.1.card : ℝ)⁻¹ • i ∈ convexHull ℝ (s.1 : Set E) := fun s =>
    Finset.mem_convexHull'.2 ⟨fun _ => (s.1.card : ℝ)⁻¹,
      fun _ _ => inv_nonneg.2 (Nat.cast_nonneg _),
      by rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀
        (Nat.cast_ne_zero.2 (Finset.card_pos.2 (S.complex.nonempty_of_mem_faces s.2.1)).ne')],
      rfl⟩
  let b : J → S.complex.space := fun s => ⟨_, convexHull_subset_space s.2.1 (hmem s)⟩
  have hinj : Function.Injective b := fun s s' h => Subtype.ext (Finset.Subset.antisymm
    (subset_of_barycentre_mem s.2.1 s'.2.1 (by
      have e : (b s : E) = b s' := congrArg Subtype.val h
      have h' : (b s' : E) ∈ convexHull ℝ (s'.1 : Set E) := hmem s'
      rw [← e] at h'
      exact h'))
    (subset_of_barycentre_mem s'.2.1 s.2.1 (by
      have e : (b s : E) = b s' := congrArg Subtype.val h
      have h' : (b s : E) ∈ convexHull ℝ (s.1 : Set E) := hmem s
      rw [e] at h'
      exact h')))
  have hclosed : ∀ B ⊆ range b, IsClosed B := fun B hB => by
    refine isClosed_iSup_iff.2 fun s' => isClosed_coinduced.2 (Finite.isClosed ?_)
    refine Finite.of_finite_image ?_ Subtype.val_injective.injOn
    refine (s'.1.powerset.finite_toSet.image
      fun u : Finset E => ∑ i ∈ u, (u.card : ℝ)⁻¹ • i).subset ?_
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨s, hs⟩ := hB hx
    have hsx : ∑ i ∈ s.1, (s.1.card : ℝ)⁻¹ • i = (x : E) := congrArg Subtype.val hs
    exact ⟨s.1, Finset.mem_coe.2 (Finset.mem_powerset.2
      (subset_of_barycentre_mem s.2.1 s'.2 (hsx ▸ x.2))), hsx⟩
  have : CompactSpace (convexHull ℝ (t : Set E)) :=
    isCompact_iff_compactSpace.1 (t.finite_toSet.isCompact_convexHull ℝ)
  have hC := isCompact_range (S.toHomeomorph.symm.continuous.comp
    (Subdivision.Sanity.continuous_simplex K t ht))
  have hsub : range b ⊆ range (S.toHomeomorph.symm ∘ fun x : convexHull ℝ (t : Set E) =>
      (⟨x.1, convexHull_subset_space ht x.2⟩ : K.space)) := by
    rintro _ ⟨s, rfl⟩
    refine ⟨⟨b s, s.2.2 (hmem s)⟩, (Homeomorph.symm_apply_eq _).2 ?_⟩
    exact Subtype.ext (hS (b s)).symm
  have hfin : (range b).Finite :=
    (hC.of_isClosed_subset (hclosed _ subset_rfl) hsub).finite
      (isDiscrete_iff_forall_mem_exists_isClosed.2 fun B hB =>
        ⟨B, hclosed B hB, inter_eq_left.2 hB⟩)
  have : Finite (range b) := hfin.to_subtype
  exact finite_coe_iff.1 (Finite.of_injective (rangeFactorization b)
    fun s s' h => hinj (congrArg Subtype.val h))

/-- A map is piecewise linear exactly when it is simplexwise linear on a subdivision of the
source (`Geometry.SimplicialComplex.Subdivision`), a homeomorphism of the geometric realisations,
whose homeomorphism is the identity. No finiteness of the complexes is needed. -/
theorem isPiecewiseLinear_iff_exists_subdivision [AddCommGroup F] [Module ℝ F]
    {K : SimplicialComplex ℝ E} {L : SimplicialComplex ℝ F} {f : K.space → L.space} :
    K.IsPiecewiseLinear L f ↔ ∃ S : K.Subdivision E, (∀ x, (S.toHomeomorph x : E) = x) ∧
      S.complex.IsSimplexwiseLinear L fun x => f (S.toHomeomorph x) := by
  constructor
  · rintro ⟨T, h, h1, h2, h3⟩
    refine ⟨⟨T, @Homeomorph.mk _ _ T.weakTopology K.weakTopology (Equiv.setCongr h) ?_ ?_, h1⟩,
      fun _ => rfl, h3⟩
    · refine continuous_iSup_dom.2 fun s => continuous_coinduced_dom.2 ?_
      obtain ⟨t, ht, hst⟩ := (isSimplexwiseLinear_setCongr_iff h).1 h1 s.1 s.2
      have hc := @Continuous.comp _ _ _ _ _ K.weakTopology _ _
        (Subdivision.Sanity.continuous_simplex K t ht) (continuous_inclusion hst)
      exact hc
    · exact continuous_weakTopology_of_subdivision h h1 h2 _ fun s hs =>
        Subdivision.Sanity.continuous_simplex T s hs
  · rintro ⟨S, hS, h3⟩
    obtain ⟨h, -⟩ := Subdivision.Sanity.space_eq_of_coe_eq S hS
    have he : ∀ x : S.complex.space, S.toHomeomorph x = Equiv.setCongr h x :=
      fun x => Subtype.ext (hS x)
    refine ⟨S.complex, h, fun s hs => ?_, fun t ht => finite_setOf_subset_of_subdivision S hS ht,
      fun s hs => ?_⟩
    · obtain ⟨t, ht, g, hg⟩ := S.exists_affineMap s hs
      exact ⟨t, ht, g, fun x hx => by rw [← he]; exact hg x hx⟩
    · obtain ⟨t, ht, g, hg⟩ := h3 s hs
      refine ⟨t, ht, g, fun x hx => ?_⟩
      show (f (Equiv.setCongr h x) : F) = g x ∧ _
      rw [← he]
      exact hg x hx

/-- A piecewise linear map of a finite complex in a finite-dimensional space is continuous. -/
theorem continuous_of_isPiecewiseLinear [FiniteDimensional ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {K : SimplicialComplex ℝ E} {L : SimplicialComplex ℝ F}
    {f : K.space → L.space} (hK : K.faces.Finite) (hf : K.IsPiecewiseLinear L f) :
    Continuous f := by
  obtain ⟨T, h, h1, h2, h3⟩ := hf
  have hT : T.faces.Finite := by
    refine (hK.biUnion fun t ht => h2 t ht).subset fun s hs => ?_
    obtain ⟨t, ht, hst⟩ := (isSimplexwiseLinear_setCongr_iff h).1 h1 s hs
    exact mem_biUnion ht ⟨hs, hst⟩
  have : Finite T.faces := hT.to_subtype
  rw [Topology.IsInducing.subtypeVal.continuous_iff]
  refine LocallyFinite.continuous
    (f := fun s : T.faces => {x : K.space | (x : E) ∈ convexHull ℝ ((s : Finset E) : Set E)})
    (locallyFinite_of_finite _) ?_ (fun s => ?_) fun s => ?_
  · refine eq_univ_of_forall fun x => ?_
    obtain ⟨s, hs, hxs⟩ := mem_space_iff.1 (h.ge x.2)
    exact mem_iUnion.2 ⟨⟨s, hs⟩, hxs⟩
  · exact ((s : Finset E).finite_toSet.isClosed_convexHull ℝ).preimage continuous_subtype_val
  · obtain ⟨t, -, a, ha⟩ := h3 s s.2
    refine ((a.continuous_of_finiteDimensional).comp continuous_subtype_val).continuousOn.congr
      fun x hx => ?_
    exact (ha ((Equiv.setCongr h).symm x) hx).1

end normed

end Geometry.SimplicialComplex.PiecewiseLinearMapSanity
