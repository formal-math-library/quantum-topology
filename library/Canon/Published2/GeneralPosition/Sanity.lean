import Canon.Published2.GeneralPosition
import Mathlib.Analysis.Convex.SimplicialComplex.AffineIndependentUnion
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
# Tests for general position

Simplices whose dimensions add up to less than the dimension of the space are in general position
exactly when they are disjoint, and a simplex of full dimension is in general position with all
others. A simplex of lower dimension is not in general position with itself.
-/

namespace Published2.GeneralPosition.Sanity

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] {s t : Finset E}

/-- General position is symmetric. -/
theorem ofSimplices_comm : OfSimplices s t ↔ OfSimplices t s := by
  rw [OfSimplices, OfSimplices, Set.inter_comm, add_comm s.card]

/-- Simplices of small dimensions have to be disjoint. -/
theorem ofSimplices_iff_disjoint (h : s.card + t.card < Module.finrank ℝ E + 2) :
    OfSimplices s t ↔ Disjoint (convexHull ℝ (s : Set E)) (convexHull ℝ (t : Set E)) := by
  rw [Set.disjoint_iff_inter_eq_empty, ← Set.not_nonempty_iff_eq_empty]
  exact forall_congr' fun _ => iff_false_intro (by omega)

omit [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] in
theorem range_coe (s : Finset E) : Set.range ((↑) : s → E) = s := by
  ext
  simp

/-- A simplex that spans the space is in general position with every simplex. -/
theorem ofSimplices_of_card (hs : s.card = Module.finrank ℝ E + 1) (t : Finset E) :
    OfSimplices s t := by
  intro h
  have ht : t.Nonempty := by
    rw [← Finset.coe_nonempty, ← convexHull_nonempty_iff (𝕜 := ℝ)]
    exact h.mono Set.inter_subset_right
  have h1 : vectorSpan ℝ (convexHull ℝ (s : Set E) ∩ convexHull ℝ (t : Set E)) ≤
      vectorSpan ℝ (t : Set E) := by
    rw [← direction_affineSpan ℝ (t : Set E), ← affineSpan_convexHull, direction_affineSpan]
    exact vectorSpan_mono ℝ Set.inter_subset_right
  have h2 := Submodule.finrank_mono h1
  have h3 : Module.finrank ℝ (vectorSpan ℝ (t : Set E)) + 1 ≤ t.card := by
    have : Nonempty t := ht.to_subtype
    rw [← range_coe, ← Fintype.card_coe]
    exact finrank_vectorSpan_range_add_one_le ℝ ((↑) : t → E)
  omega

/-- A simplex of lower dimension than the space is not in general position with itself. -/
theorem not_ofSimplices_self (hs : s.Nonempty) (h : AffineIndependent ℝ ((↑) : s → E))
    (hn : s.card ≤ Module.finrank ℝ E) : ¬OfSimplices s s := by
  intro hss
  have hss := hss (by rw [Set.inter_self]; exact (Finset.coe_nonempty.2 hs).convexHull)
  have h3 : Module.finrank ℝ (vectorSpan ℝ (s : Set E)) + 1 = s.card := by
    have : Nonempty s := hs.to_subtype
    rw [← range_coe, ← Fintype.card_coe]
    exact h.finrank_vectorSpan_add_one
  rw [Set.inter_self, ← direction_affineSpan, affineSpan_convexHull, direction_affineSpan] at hss
  omega

/-- In a space of dimension three, complexes in general position are such that no vertex of the one
lies on an edge or a triangle of the other, and their edges do not meet. -/
theorem disjoint_of_ofComplexes {K L : Geometry.SimplicialComplex ℝ E} (h : OfComplexes K L)
    (hE : Module.finrank ℝ E = 3) {s t : Finset E} (hs : s ∈ K.faces) (ht : t ∈ L.faces)
    (hst : s.card + t.card ≤ 4) :
    Disjoint (convexHull ℝ (s : Set E)) (convexHull ℝ (t : Set E)) :=
  (ofSimplices_iff_disjoint (by omega)).1 (h s hs t ht)

/-- A nonempty complex is not in general position with itself, unless the space is a point. -/
theorem not_ofComplexes_self {K : Geometry.SimplicialComplex ℝ E} (hK : K.faces.Nonempty)
    (hE : 0 < Module.finrank ℝ E) : ¬OfComplexes K K := by
  intro h
  obtain ⟨s, hs⟩ := hK
  obtain ⟨v, hv⟩ := K.nonempty_of_mem_faces hs
  have hv : {v} ∈ K.faces := K.down_closed hs (by simpa using hv) (by simp)
  have := (ofSimplices_iff_disjoint (by simp; omega)).1 (h _ hv _ hv)
  simp at this

/-- Two segments that cross in the plane are in general position. -/
theorem ofSimplices_cross : OfSimplices (E := ℝ × ℝ) {(-1, 0), (1, 0)} {(0, -1), (0, 1)} := by
  rintro -
  have h1 : convexHull ℝ (({(-1, 0), (1, 0)} : Finset (ℝ × ℝ)) : Set (ℝ × ℝ)) ⊆ {x | x.2 = 0} :=
    convexHull_min (by simp [Set.insert_subset_iff])
      (convex_hyperplane (LinearMap.snd ℝ ℝ ℝ).isLinear 0)
  have h2 : convexHull ℝ (({(0, -1), (0, 1)} : Finset (ℝ × ℝ)) : Set (ℝ × ℝ)) ⊆ {x | x.1 = 0} :=
    convexHull_min (by simp [Set.insert_subset_iff])
      (convex_hyperplane (LinearMap.fst ℝ ℝ ℝ).isLinear 0)
  have h3 := vectorSpan_mono ℝ (Set.inter_subset_inter h1 h2)
  have h4 : ({x | x.2 = 0} ∩ {x | x.1 = 0} : Set (ℝ × ℝ)) = {0} := by
    ext x
    simp [Prod.ext_iff, and_comm]
  rw [h4, vectorSpan_singleton, le_bot_iff] at h3
  rw [h3, Finset.card_pair (by norm_num), Finset.card_pair (by norm_num)]
  simp

/-- Two segments on one line that overlap are not in general position in the plane. -/
theorem not_ofSimplices_overlap :
    ¬OfSimplices (E := ℝ × ℝ) {(0, 0), (2, 0)} {(1, 0), (3, 0)} := by
  have h1 : ((1, 0) : ℝ × ℝ) ∈ convexHull ℝ (({(0, 0), (2, 0)} : Finset (ℝ × ℝ)) : Set (ℝ × ℝ)) ∩
      convexHull ℝ (({(1, 0), (3, 0)} : Finset (ℝ × ℝ)) : Set (ℝ × ℝ)) := by
    refine ⟨?_, subset_convexHull ℝ _ (by simp)⟩
    rw [Finset.coe_pair, convexHull_pair]
    exact ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
  have h2 : ((2, 0) : ℝ × ℝ) ∈ convexHull ℝ (({(0, 0), (2, 0)} : Finset (ℝ × ℝ)) : Set (ℝ × ℝ)) ∩
      convexHull ℝ (({(1, 0), (3, 0)} : Finset (ℝ × ℝ)) : Set (ℝ × ℝ)) := by
    refine ⟨subset_convexHull ℝ _ (by simp), ?_⟩
    rw [Finset.coe_pair, convexHull_pair]
    exact ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
  intro h
  have h := h ⟨_, h1⟩
  have h3 := Submodule.one_le_finrank_iff.2
    ((Submodule.ne_bot_iff _).2 ⟨_, vsub_mem_vectorSpan ℝ h2 h1, by norm_num⟩)
  have h4 : Module.finrank ℝ (ℝ × ℝ) = 2 := by simp
  have h5 := Finset.card_le_two (a := ((0, 0) : ℝ × ℝ)) (b := (2, 0))
  have h6 := Finset.card_le_two (a := ((1, 0) : ℝ × ℝ)) (b := (3, 0))
  omega

/-- Example. Two segments that cross in the plane, with their end points, are complexes in general
position. -/
theorem exists_ofComplexes_cross : ∃ K L : Geometry.SimplicialComplex ℝ (ℝ × ℝ),
    {(-1, 0), (1, 0)} ∈ K.faces ∧ {(0, -1), (0, 1)} ∈ L.faces ∧ OfComplexes K L := by
  have hedge (a b : ℝ × ℝ) (hab : a ≠ b) : ∃ K : Geometry.SimplicialComplex ℝ (ℝ × ℝ),
      K.faces = {s | s.Nonempty ∧ s ⊆ {a, b}} := by
    refine ⟨Geometry.SimplicialComplex.ofAffineIndependent
      { faces := {s | s.Nonempty ∧ s ⊆ {a, b}}
        isRelLowerSet_faces := fun _ hs => ⟨hs.1, fun _ hts ht => ⟨ht, hts.trans hs.2⟩⟩ }
      ((affineIndependent_of_ne ℝ hab).range.mono fun x hx => ?_), rfl⟩
    simp only [Set.mem_iUnion, Finset.mem_coe] at hx
    obtain ⟨s, hs, hxs⟩ := hx
    have := hs.2 hxs
    rw [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
  have hfull {a b x : ℝ × ℝ} {s : Finset (ℝ × ℝ)} (hs : s ⊆ {a, b})
      (hx : x ∈ convexHull ℝ (s : Set (ℝ × ℝ))) (ha : x ≠ a) (hb : x ≠ b) : s = {a, b} := by
    refine hs.antisymm fun y hy => by_contra fun hys => ?_
    obtain ⟨c, hc, hsc⟩ : ∃ c, x ≠ c ∧ s ⊆ {c} := by
      rcases Finset.mem_insert.1 hy with rfl | hy
      · exact ⟨b, hb, (Finset.subset_insert_iff_of_notMem hys).1 hs⟩
      · rw [Finset.pair_comm] at hs
        exact ⟨a, ha, (Finset.subset_insert_iff_of_notMem (Finset.mem_singleton.1 hy ▸ hys)).1 hs⟩
    have := convexHull_mono (𝕜 := ℝ) (Finset.coe_subset.2 hsc) hx
    rw [Finset.coe_singleton, convexHull_singleton] at this
    exact hc this
  obtain ⟨K, hK⟩ := hedge (-1, 0) (1, 0) (by norm_num)
  obtain ⟨L, hL⟩ := hedge (0, -1) (0, 1) (by norm_num)
  refine ⟨K, L, hK ▸ ⟨by simp, subset_rfl⟩, hL ▸ ⟨by simp, subset_rfl⟩, fun s hs t ht hst => ?_⟩
  rw [hK] at hs
  rw [hL] at ht
  obtain ⟨x, hxs, hxt⟩ := hst
  have h1 : x.2 = 0 := convexHull_min (fun y hy => by
    rcases Finset.mem_insert.1 (hs.2 hy) with h | h <;> simp_all)
      (convex_hyperplane (LinearMap.snd ℝ ℝ ℝ).isLinear 0) hxs
  have h2 : x.1 = 0 := convexHull_min (fun y hy => by
    rcases Finset.mem_insert.1 (ht.2 hy) with h | h <;> simp_all)
      (convex_hyperplane (LinearMap.fst ℝ ℝ ℝ).isLinear 0) hxt
  obtain rfl : x = 0 := Prod.ext h2 h1
  obtain rfl := hfull hs.2 hxs (by norm_num [Prod.ext_iff]) (by norm_num [Prod.ext_iff])
  obtain rfl := hfull ht.2 hxt (by norm_num [Prod.ext_iff]) (by norm_num [Prod.ext_iff])
  exact ofSimplices_cross ⟨0, hxs, hxt⟩

end Published2.GeneralPosition.Sanity
