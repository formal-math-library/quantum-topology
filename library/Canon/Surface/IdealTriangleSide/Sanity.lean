/-
Tests for `Surface.idealTriangleSide`.
-/
import Canon.Surface.IdealTriangleSide
import Canon.Lemmas.Surface.IdealTriangulation
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Order.IntermediateValue

/-!
# Tests for the sides of the ideal triangle

Each side is the image of the open unit interval under an injective affine parametrisation, so it
is an open interval, and it is connected.  The midpoint of the vertices `k` and `k + 1` lies on
the side `k`; the vertices and the barycentre lie on no side.  The sides are pairwise disjoint
and there are three of them.  Their union is the set of points of the ideal triangle with a
vanishing coordinate, the complement of the open triangle.  Each side is open in the union, and
the connected component of the union at a point of a side is that side.  The edges of an ideal
triangulation are the images of the sides of its faces.
-/

namespace Surface

namespace IdealTriangleSideSanity

/-- A side is the image of the open unit interval under the affine map that sends `t` to the
point with coordinates `1 - t` at the vertex `k` and `t` at the vertex `k + 1`: it is an open
segment. -/
theorem idealTriangleSide_eq_image (k : Fin 3) :
    idealTriangleSide k = sideAt k '' Set.Ioo 0 1 := by
  ext x
  constructor
  · rintro ⟨hx, h0⟩
    have hpos := idealTriangle_pos_of_side hx h0
    exact ⟨x (k + 1), ⟨hpos.2, idealTriangle_lt_one hx _⟩, (eq_sideAt hx h0).symm⟩
  · rintro ⟨t, ⟨h0, h1⟩, rfl⟩
    exact ⟨sideAt_mem k h0 h1, sideAt_add_two k t⟩

/-- The parametrisation of a side is injective. -/
theorem sideAt_injective (k : Fin 3) : Function.Injective (sideAt k) := by
  intro s t h
  have h1 := congrFun h (k + 1)
  rwa [sideAt_add_one, sideAt_add_one] at h1

/-- The parametrisation of a side is continuous. -/
theorem continuous_sideAt (k : Fin 3) : Continuous (sideAt k) := by
  refine continuous_pi fun i => ?_
  unfold sideAt
  split_ifs
  · exact continuous_const
  · exact continuous_id
  · exact continuous_const.sub continuous_id

/-- The numbering of the sides: the midpoint of the vertices `0` and `1` is on the side `0`, that
of the vertices `1` and `2` on the side `1`, and that of the vertices `2` and `0` on the side
`2`. -/
theorem midpoint_mem :
    (![1 / 2, 1 / 2, 0] : Fin 3 → ℝ) ∈ idealTriangleSide 0 ∧
      (![0, 1 / 2, 1 / 2] : Fin 3 → ℝ) ∈ idealTriangleSide 1 ∧
      (![1 / 2, 0, 1 / 2] : Fin 3 → ℝ) ∈ idealTriangleSide 2 := by
  refine ⟨⟨?_, rfl⟩, ⟨?_, rfl⟩, ⟨?_, rfl⟩⟩ <;>
  · rw [mem_idealTriangle_iff]
    refine ⟨fun i => ?_, by norm_num [Matrix.cons_val_two], fun i => ?_⟩ <;> fin_cases i <;>
      norm_num [Matrix.cons_val_two]

/-- The midpoint of the vertices `0` and `1` is not on the sides `1` and `2`. -/
theorem midpoint_notMem :
    (![1 / 2, 1 / 2, 0] : Fin 3 → ℝ) ∉ idealTriangleSide 1 ∧
      (![1 / 2, 1 / 2, 0] : Fin 3 → ℝ) ∉ idealTriangleSide 2 := by
  constructor
  · rintro ⟨-, h⟩
    have h' : (![1 / 2, 1 / 2, 0] : Fin 3 → ℝ) 0 = 0 := h
    norm_num at h'
  · rintro ⟨-, h⟩
    have h' : (![1 / 2, 1 / 2, 0] : Fin 3 → ℝ) 1 = 0 := h
    norm_num at h'

/-- The three vertices of the triangle, which are deleted, lie on no side. -/
theorem vertex_notMem (i k : Fin 3) : (Pi.single i 1 : Fin 3 → ℝ) ∉ idealTriangleSide k := by
  rintro ⟨h, -⟩
  exact h.2 i (by simp)

/-- The barycentre of the triangle lies on no side. -/
theorem barycentre_notMem (k : Fin 3) : (fun _ => 1 / 3 : Fin 3 → ℝ) ∉ idealTriangleSide k := by
  rintro ⟨-, h⟩
  norm_num at h

/-- A point of the side `k` has positive coordinates at the vertices `k` and `k + 1`. -/
theorem pos_of_mem {k : Fin 3} {x : Fin 3 → ℝ} (hx : x ∈ idealTriangleSide k) :
    0 < x k ∧ 0 < x (k + 1) :=
  idealTriangle_pos_of_side hx.1 hx.2

/-- Two different sides are disjoint. -/
theorem disjoint_idealTriangleSide {k l : Fin 3} (h : k ≠ l) :
    Disjoint (idealTriangleSide k) (idealTriangleSide l) := by
  rw [Set.disjoint_left]
  intro x hk hl
  have h1 := pos_of_mem hk
  have h2 := pos_of_mem hl
  have h3 := hk.2
  have h4 := hl.2
  fin_cases k <;> fin_cases l <;> simp at h h1 h2 h3 h4 <;> linarith

/-- There are three sides: different indices give different sides. -/
theorem idealTriangleSide_injective : Function.Injective idealTriangleSide := by
  intro k l h
  by_contra hne
  have hmem : sideAt k (1 / 2) ∈ idealTriangleSide k :=
    ⟨sideAt_mem k (by norm_num) (by norm_num), sideAt_add_two k _⟩
  exact Set.disjoint_left.1 (disjoint_idealTriangleSide hne) hmem (h ▸ hmem)

/-- The sides make up the boundary of the ideal triangle: their union is the set of its points
with a vanishing barycentric coordinate. -/
theorem iUnion_idealTriangleSide :
    ⋃ k, idealTriangleSide k = {x | x ∈ idealTriangle ∧ ∃ i, x i = 0} := by
  ext x
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨k, hx, h⟩
    exact ⟨hx, k + 2, h⟩
  · rintro ⟨hx, i, h⟩
    refine ⟨i + 1, hx, ?_⟩
    have : i + 1 + 2 = i := by fin_cases i <;> rfl
    rwa [this]

/-- The union of the sides is the complement in the ideal triangle of the open triangle, where
all coordinates are positive. -/
theorem iUnion_idealTriangleSide_eq_diff :
    ⋃ k, idealTriangleSide k = idealTriangle \ {x | ∀ i, 0 < x i} := by
  rw [iUnion_idealTriangleSide]
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_sdiff, not_forall, not_lt]
  constructor
  · rintro ⟨hx, i, h⟩
    exact ⟨hx, i, h.le⟩
  · rintro ⟨hx, i, h⟩
    exact ⟨hx, i, le_antisymm h (idealTriangle_nonneg hx i)⟩

/-- Every side is connected. -/
theorem isConnected_idealTriangleSide (k : Fin 3) : IsConnected (idealTriangleSide k) := by
  rw [idealTriangleSide_eq_image]
  exact (isConnected_Ioo (by norm_num : (0 : ℝ) < 1)).image _ (continuous_sideAt k).continuousOn

/-- Every side is open in the union of the sides: it is the part of the union where the
coordinates at its two ends are positive. -/
theorem inter_iUnion_eq (k : Fin 3) :
    {x : Fin 3 → ℝ | 0 < x k ∧ 0 < x (k + 1)} ∩ ⋃ l, idealTriangleSide l =
      idealTriangleSide k := by
  ext x
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iUnion]
  constructor
  · rintro ⟨⟨h1, h2⟩, l, hl⟩
    have h3 := hl.2
    have : l = k := by
      fin_cases k <;> fin_cases l <;> simp at h1 h2 h3 ⊢ <;> linarith
    exact this ▸ hl
  · intro hx
    exact ⟨pos_of_mem hx, k, hx⟩

/-- The set of points whose coordinates at the two ends of the side `k` are positive is open. -/
theorem isOpen_setOf_pos (k : Fin 3) : IsOpen {x : Fin 3 → ℝ | 0 < x k ∧ 0 < x (k + 1)} :=
  (isOpen_lt continuous_const (continuous_apply k)).inter
    (isOpen_lt continuous_const (continuous_apply (k + 1)))

/-- The sides are the connected components of the boundary of the ideal triangle: the connected
component of the union of the sides at a point of the side `k` is the side `k`. -/
theorem connectedComponentIn_iUnion_eq {k : Fin 3} {x : Fin 3 → ℝ}
    (hx : x ∈ idealTriangleSide k) :
    connectedComponentIn (⋃ l, idealTriangleSide l) x = idealTriangleSide k := by
  have hsub : idealTriangleSide k ⊆ ⋃ l, idealTriangleSide l := Set.subset_iUnion _ k
  refine Set.Subset.antisymm ?_
    ((isConnected_idealTriangleSide k).isPreconnected.subset_connectedComponentIn hx hsub)
  intro y hy
  have hpre : IsPreconnected (connectedComponentIn (⋃ l, idealTriangleSide l) x) :=
    isPreconnected_connectedComponentIn
  have hC : connectedComponentIn (⋃ l, idealTriangleSide l) x ⊆ ⋃ l, idealTriangleSide l :=
    connectedComponentIn_subset _ _
  have hxC : x ∈ connectedComponentIn (⋃ l, idealTriangleSide l) x :=
    mem_connectedComponentIn (hsub hx)
  by_contra hyk
  obtain ⟨l, hyl⟩ := Set.mem_iUnion.1 (hC hy)
  have hlk : l ≠ k := fun h => hyk (h ▸ hyl)
  have hcover : connectedComponentIn (⋃ l, idealTriangleSide l) x ⊆
      {x : Fin 3 → ℝ | 0 < x k ∧ 0 < x (k + 1)} ∪
        ⋃ m ∈ ({k}ᶜ : Set (Fin 3)), {x : Fin 3 → ℝ | 0 < x m ∧ 0 < x (m + 1)} := by
    intro z hz
    obtain ⟨m, hzm⟩ := Set.mem_iUnion.1 (hC hz)
    by_cases hmk : m = k
    · exact Or.inl (hmk ▸ pos_of_mem hzm)
    · exact Or.inr (Set.mem_biUnion (show m ∈ ({k}ᶜ : Set (Fin 3)) from hmk) (pos_of_mem hzm))
  obtain ⟨z, hz, hzk, hzm⟩ := hpre _ _ (isOpen_setOf_pos k)
    (isOpen_biUnion fun m _ => isOpen_setOf_pos m) hcover
    ⟨x, hxC, pos_of_mem hx⟩
    ⟨y, hy, Set.mem_biUnion (show l ∈ ({k}ᶜ : Set (Fin 3)) from hlk) (pos_of_mem hyl)⟩
  obtain ⟨m, hmk, hzm'⟩ := Set.mem_iUnion₂.1 hzm
  have h1 : z ∈ idealTriangleSide k := (inter_iUnion_eq k) ▸ ⟨hzk, hC hz⟩
  have h2 : z ∈ idealTriangleSide m := (inter_iUnion_eq m) ▸ ⟨hzm', hC hz⟩
  exact Set.disjoint_left.1 (disjoint_idealTriangleSide (Ne.symm hmk)) h1 h2

/-- The edges of an ideal triangulation are made of the sides of its faces: the edge `e` is the
union of the images, under the characteristic maps, of the sides that lie on it. -/
theorem edgeSet_eq {S : Type*} [TopologicalSpace S] {F E : Type*} (T : IdealTriangulation S F E)
    (e : E) :
    T.edgeSet e = {s | ∃ (f : F) (k : Fin 3) (x : idealTriangle),
      T.side f k = e ∧ (x : Fin 3 → ℝ) ∈ idealTriangleSide k ∧ T.faceMap f x = s} := by
  ext s
  constructor
  · rintro ⟨f, k, x, h1, h2, h3⟩
    exact ⟨f, k, x, h1, ⟨x.2, h2⟩, h3⟩
  · rintro ⟨f, k, x, h1, h2, h3⟩
    exact ⟨f, k, x, h1, h2.2, h3⟩

end IdealTriangleSideSanity

end Surface
