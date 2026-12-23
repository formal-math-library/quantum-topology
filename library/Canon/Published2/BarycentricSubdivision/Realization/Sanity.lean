/-
Tests of the polyhedron of the barycentric subdivision.
-/
import Canon.Published2.BarycentricSubdivision.Coordinate.Sanity
import Canon.Published2.BarycentricSubdivision.Realization

/-!
# Tests of the polyhedron of the barycentric subdivision

The maps between the polyhedra of a complex and of its subdivision are inverse to each other, and
the simplices of the subdivision cover the polyhedron.  In a tetrahedron the points with decreasing
coordinates form one of these simplices.
-/

namespace Published2.BarycentricSubdivision.RealizationSanity

open CoordinateSanity DefectTQFT Geometry.SimplicialComplex

variable {V : Type*} [DecidableEq V] {K : PreAbstractSimplicialComplex V} {x : V →₀ ℝ}
  {c : Finset V →₀ ℝ}

/-- Link. A face, as a vertex of the subdivision, goes to the centroid of its vertices. -/
theorem ofSubdivision_single {s : Finset V} (hs : s.Nonempty) :
    ofSubdivision (Finsupp.single s 1) = s.centroid ℝ fun v => Finsupp.single v (1 : ℝ) := by
  classical
  ext v
  rw [ofSubdivision, Finsupp.linearCombination_single, one_smul, Finsupp.indicator_apply,
    centroid_single_apply hs]
  rfl

/-- Coordinates with respect to the subdivision are sent to the point that they describe. -/
theorem ofSubdivision_eq (h : IsCoordinates K x c) : ofSubdivision c = x := by
  rw [← h.sum_smul_centroid, ofSubdivision, Finsupp.linearCombination_apply, Finsupp.sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [← ofSubdivision_single (K.isRelLowerSet_faces (h.support_mem.2.1 s hs)).1, ofSubdivision,
    Finsupp.linearCombination_single, one_smul]

omit [DecidableEq V] in
/-- The point of the subdivision that belongs to a point of the complex has its coordinates. -/
theorem toSubdivision_eq (h : IsCoordinates K x c) : toSubdivision K x = c :=
  Finsupp.ext fun s => coordinate_eq h s

/-- The coordinates with respect to the subdivision are the points of its polyhedron. -/
theorem isCoordinates_ofSubdivision (hc : c ∈ (barycentricSubdivision K).realization.space) :
    IsCoordinates K (ofSubdivision c) c := by
  classical
  rw [mem_space_onFinsupp_iff_support] at hc
  refine ⟨hc.2.2, hc.1, ?_, ?_⟩
  · rw [← hc.2.1, coordSum_eq_sum fun s hs => Finsupp.notMem_support_iff.1 hs]
  · rw [ofSubdivision, Finsupp.linearCombination_apply, Finsupp.sum]
    refine Finset.sum_congr rfl fun s hs => ?_
    rw [← ofSubdivision_single (K.isRelLowerSet_faces (hc.2.2.2.1 s hs)).1, ofSubdivision,
      Finsupp.linearCombination_single, one_smul]

/-- Property. From the subdivision to the complex and back. -/
theorem toSubdivision_ofSubdivision (hc : c ∈ (barycentricSubdivision K).realization.space) :
    toSubdivision K (ofSubdivision c) = c :=
  toSubdivision_eq (isCoordinates_ofSubdivision hc)

/-- Property. From the complex to the subdivision and back. -/
theorem ofSubdivision_toSubdivision (hx : x ∈ K.realization.space) :
    toSubdivision K x ∈ (barycentricSubdivision K).realization.space ∧
      ofSubdivision (toSubdivision K x) = x := by
  obtain ⟨c, h⟩ := exists_isCoordinates_iff.2 hx
  rw [toSubdivision_eq h, mem_space_onFinsupp_iff_support,
    coordSum_eq_sum fun s hs => Finsupp.notMem_support_iff.1 hs]
  exact ⟨⟨h.nonneg, h.sum_eq_one, h.support_mem⟩, ofSubdivision_eq h⟩

/-- Property. A point lies in a simplex of the subdivision if and only if it is a combination of
the barycentres of the faces in its chain. -/
theorem mem_simplex_iff {C : Finset (Finset V)} (hC : C ∈ (barycentricSubdivision K).faces) :
    x ∈ simplex C ↔ ∃ c, IsCoordinates K x c ∧ c.support ⊆ C := by
  have h : simplex C = ofSubdivision '' convexHull ℝ
      (C.image fun s => Finsupp.single s (1 : ℝ) : Finset (Finset V →₀ ℝ)) := by
    rw [ofSubdivision.image_convexHull, Finset.coe_image, Set.image_image]
    rfl
  rw [h]
  constructor
  · rintro ⟨c, hc, rfl⟩
    obtain ⟨h0, h1, hz⟩ := (mem_convexHull_image_single _ c).1 hc
    refine ⟨c, isCoordinates_ofSubdivision ?_, fun s hs => ?_⟩
    · exact (mem_space_onFinsupp _ c).2 ⟨C, hC, h0, h1, hz⟩
    · by_contra hs'
      exact Finsupp.mem_support_iff.1 hs (hz s hs')
  · rintro ⟨c, hc, hs⟩
    refine ⟨c, (mem_convexHull_image_single _ c).2 ⟨hc.nonneg, ?_, fun s hs' => ?_⟩,
      ofSubdivision_eq hc⟩
    · rw [← hc.sum_eq_one]
      exact (Finset.sum_subset hs fun s _ hs' => Finsupp.notMem_support_iff.1 hs').symm
    · exact Finsupp.notMem_support_iff.1 fun h => hs' (hs h)

/-- Value. An edge, as a vertex of the subdivision, goes to its midpoint. -/
theorem ofSubdivision_pair {a b : V} (hab : a ≠ b) :
    ofSubdivision (Finsupp.single {a, b} 1) =
      Finsupp.single a (1 / 2) + Finsupp.single b (1 / 2) := by
  ext v
  rw [ofSubdivision, Finsupp.linearCombination_single, one_smul, Finsupp.indicator_apply,
    Finset.card_pair hab, Finsupp.add_apply, Finsupp.single_apply, Finsupp.single_apply]
  by_cases ha : v = a
  · simp [ha, hab.symm]
  · by_cases hb : v = b
    · simp [hb, hab]
    · simp [ha, hb, Ne.symm ha, Ne.symm hb]

omit [DecidableEq V] in
/-- Value. The barycentre of a face corresponds to the face as a vertex of the subdivision. -/
theorem toSubdivision_centroid {s : Finset V} (hs : s ∈ K.faces) :
    toSubdivision K (s.centroid ℝ fun v => Finsupp.single v (1 : ℝ)) = Finsupp.single s 1 :=
  toSubdivision_eq (isCoordinates_centroid hs)

/-- The half of an edge next to the end `a` is an edge of the subdivision. -/
theorem edge_mem {a b : V} (hK : {a, b} ∈ K.faces) :
    ({{a}, {a, b}} : Finset (Finset V)) ∈ (barycentricSubdivision K).faces := by
  refine ⟨by simp, fun s hs => ?_, ?_⟩
  · rcases Finset.mem_insert.1 hs with rfl | hs
    · exact (K.isRelLowerSet_faces hK).2 (by simp) (by simp)
    · rwa [Finset.mem_singleton.1 hs]
  · rw [Finset.coe_pair]
    exact IsChain.pair (by simp)

/-- Non-example. The half of an edge next to the end `a` does not contain the end `b`. -/
theorem single_notMem_simplex {a b : V} (hab : a ≠ b) :
    Finsupp.single b (1 : ℝ) ∉ simplex {{a}, {a, b}} := by
  rw [mem_simplex_iff (edge_mem (K := ⊤) (Finset.insert_nonempty _ _))]
  rintro ⟨c, hc, hs⟩
  have h := isCoordinates_centroid (K := ⊤) (Finset.singleton_nonempty b)
  rw [Finset.centroid_singleton] at h
  obtain rfl := unique hc h
  rw [Finsupp.support_single _ one_ne_zero, Finset.singleton_subset_iff, Finset.mem_insert,
    Finset.mem_singleton] at hs
  rcases hs with h | h
  · exact hab (Finset.singleton_injective h).symm
  · exact hab (Finset.mem_singleton.1 (h ▸ (by simp : a ∈ ({a, b} : Finset V))))

section Tetrahedron

/-- The chain of the faces `{0}`, `{0, 1}`, `{0, 1, 2}` and `{0, 1, 2, 3}` of a tetrahedron. -/
def flag : Finset (Finset (Fin 4)) := {{0}, {0, 1}, {0, 1, 2}, Finset.univ}

theorem flag_mem :
    flag ∈ (barycentricSubdivision (⊤ : PreAbstractSimplicialComplex (Fin 4))).faces := by
  refine ⟨by decide, fun s hs => ?_, fun s hs t ht _ => ?_⟩
  · exact (by decide : ∀ s ∈ flag, s.Nonempty) s hs
  · exact (by decide : ∀ s ∈ flag, ∀ t ∈ flag, s ⊆ t ∨ t ⊆ s) s hs t ht

/-- Weights on these four faces. -/
noncomputable def flagWeights (x : Fin 4 →₀ ℝ) : Finset (Fin 4) →₀ ℝ :=
  Finsupp.single {0} (x 0 - x 1) + Finsupp.single {0, 1} (2 * (x 1 - x 2)) +
    Finsupp.single {0, 1, 2} (3 * (x 2 - x 3)) + Finsupp.single Finset.univ (4 * x 3)

theorem flagWeights_of_notMem (x : Fin 4 →₀ ℝ) {s : Finset (Fin 4)} (hs : s ∉ flag) :
    flagWeights x s = 0 := by
  simp only [flag, Finset.mem_insert, Finset.mem_singleton, not_or] at hs
  simp [flagWeights, Ne.symm hs.1, Ne.symm hs.2.1, Ne.symm hs.2.2.1, Ne.symm hs.2.2.2]

/-- Value. These are the coordinates with respect to the subdivision when the coordinates of the
point in the tetrahedron decrease. -/
theorem toSubdivision_of_antitone {x : Fin 4 →₀ ℝ} (h0 : 0 ≤ x 3) (h1 : ∑ i, x i = 1)
    (h : Antitone x) : IsCoordinates ⊤ x (flagWeights x) ∧ toSubdivision ⊤ x = flagWeights x := by
  have h01 : x 1 ≤ x 0 := h (by decide)
  have h12 : x 2 ≤ x 1 := h (by decide)
  have h23 : x 3 ≤ x 2 := h (by decide)
  rw [Fin.sum_univ_four] at h1
  have hx : ofSubdivision (flagWeights x) = x := by
    simp only [ofSubdivision, flagWeights, map_add, Finsupp.linearCombination_single]
    ext i
    have e2 : ({0, 1} : Finset (Fin 4)).card = 2 := rfl
    have e3 : ({0, 1, 2} : Finset (Fin 4)).card = 3 := rfl
    fin_cases i <;> simp [Finsupp.indicator_apply, e2, e3] <;> ring
  have hc : IsCoordinates ⊤ (ofSubdivision (flagWeights x)) (flagWeights x) := by
    refine isCoordinates_ofSubdivision ((mem_space_onFinsupp _ _).2 ⟨flag, flag_mem, fun s => ?_,
      ?_, fun s hs => flagWeights_of_notMem x hs⟩)
    · simp only [flagWeights, Finsupp.add_apply, Finsupp.single_apply]
      split_ifs <;> linarith
    · rw [← coordSum_eq_sum fun s hs => flagWeights_of_notMem x hs, flagWeights]
      simp only [map_add, coordSum_single]
      linarith
  rw [hx] at hc
  exact ⟨hc, toSubdivision_eq hc⟩

/-- Property. The points of a tetrahedron whose barycentric coordinates decrease form the simplex
of the subdivision that belongs to the chain `{0}`, `{0, 1}`, `{0, 1, 2}`, `{0, 1, 2, 3}`. -/
theorem mem_simplex_flag_iff (x : Fin 4 →₀ ℝ) :
    x ∈ simplex flag ↔ 0 ≤ x 3 ∧ ∑ i, x i = 1 ∧ Antitone x := by
  rw [mem_simplex_iff flag_mem]
  constructor
  · rintro ⟨c, hc, hs⟩
    refine ⟨apply_nonneg hc 3, ?_, fun i j hij => ?_⟩
    · have h := exists_isCoordinates_iff.1 ⟨c, hc⟩
      rw [mem_space_onFinsupp_iff_support, coordSum_eq_sum (s := Finset.univ) (by simp)] at h
      exact h.2.1
    · rw [apply_eq hc, apply_eq hc]
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun s h => ?_) fun s _ _ =>
        div_nonneg (hc.nonneg s) (Nat.cast_nonneg _)
      rw [Finset.mem_filter] at h ⊢
      exact ⟨h.1, (by decide : ∀ s ∈ flag, ∀ i j : Fin 4, i ≤ j → j ∈ s → i ∈ s) s (hs h.1) i j hij
        h.2⟩
  · rintro ⟨h0, h1, h⟩
    refine ⟨_, (toSubdivision_of_antitone h0 h1 h).1, fun s hs => ?_⟩
    by_contra hn
    exact Finsupp.mem_support_iff.1 hs (flagWeights_of_notMem x hn)

end Tetrahedron

/-- Property. The coordinates with respect to the second subdivision are the weights with which a
point is combined from the corners of one of its simplices. -/
theorem exists_secondCoordinate (hx : x ∈ K.realization.space) :
    ∃ d ∈ (barycentricSubdivision (barycentricSubdivision K)).realization.space,
      (∀ c, secondCoordinate K x c = d c) ∧ ofSubdivision (ofSubdivision d) = x := by
  obtain ⟨h, hx'⟩ := ofSubdivision_toSubdivision hx
  obtain ⟨hd, hd'⟩ := ofSubdivision_toSubdivision h
  exact ⟨_, hd, fun c => rfl, by rw [hd', hx']⟩

/-- Example. The point that divides an edge in the ratio one to three is a vertex of the second
subdivision, the midpoint between the end `a` and the barycentre of the edge. -/
theorem secondCoordinate_edge {a b : V} (hab : a ≠ b) (hK : {a, b} ∈ K.faces)
    (c : Finset (Finset V)) :
    secondCoordinate K (Finsupp.single a (3 / 4) + Finsupp.single b (1 / 4)) c =
      if c = {{a}, {a, b}} then 1 else 0 := by
  have hne : ({a} : Finset V) ≠ {a, b} := fun h =>
    hab (Finset.mem_singleton.1 (h ▸ (by simp : b ∈ ({a, b} : Finset V)))).symm
  have h := isCoordinates_edge hab hK
  have hm : (({{a}, {a, b}} : Finset (Finset V)).centroid ℝ fun s => Finsupp.single s (1 : ℝ)) =
      Finsupp.single {a} (1 / 2) + Finsupp.single {a, b} (1 / 2) := by
    ext s
    rw [centroid_single_apply (by simp), Finset.card_pair hne, Finsupp.add_apply, Finsupp.single_apply,
      Finsupp.single_apply]
    by_cases h1 : s = {a}
    · simp [h1, hne.symm]
    · by_cases h2 : s = {a, b}
      · simp [h2, hne]
      · simp [h1, h2, Ne.symm h1, Ne.symm h2]
  rw [secondCoordinate, toSubdivision_eq h, ← hm,
    coordinate_eq (isCoordinates_centroid (edge_mem hK)), Finsupp.single_apply]
  simp only [eq_comm]

end Published2.BarycentricSubdivision.RealizationSanity
