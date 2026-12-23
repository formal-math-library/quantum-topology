import Canon.Published2.VectorConfiguration.Triangulation
import Canon.Lemmas.Links2.VectorConfiguration.Points
import Canon.Lemmas.Links2.VectorConfiguration.Triangulation
import Mathlib.Analysis.Convex.SimplicialComplex.Basic
import Mathlib.Analysis.Convex.Combination
import Mathlib.Tactic

/-!
# Tests for triangulations of vector configurations
-/

namespace Published2.VectorConfiguration.Triangulation.Sanity

open PointedCone

section General

variable {𝕜 J V : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
  [AddCommGroup V] [Module 𝕜 V] {v : J → V} {A : Set J} {T : Set (Finset J)}

/-- The condition on the cones over two cells says that the relative interiors of different cells,
made of the combinations with positive coefficients, are disjoint. -/
theorem isTriangulation_iff : IsTriangulation 𝕜 v A T ↔
    T.Finite ∧ (∀ C ∈ T, (C : Set J) ⊆ A ∧ LinearIndepOn 𝕜 v (C : Set J) ∧ ∀ D ⊆ C, D ∈ T) ∧
      (hull 𝕜 (v '' A) : Set V) ⊆ ⋃ C ∈ T, hull 𝕜 (v '' C) ∧
      T.PairwiseDisjoint fun C ↦
        {x | ∃ c : J → 𝕜, (∀ j ∈ C, 0 < c j) ∧ ∑ j ∈ C, c j • v j = x} := by
  refine ⟨fun h ↦ ⟨h.finite, fun C hC ↦ ⟨h.subset C hC, h.linearIndepOn C hC,
    h.mem_of_subset C hC⟩, fun x hx ↦ by simpa using h.cover x hx, fun C hC D hD hCD ↦ ?_⟩,
    fun ⟨h₁, h₂, h₃, h₄⟩ ↦ ⟨h₁, fun C hC ↦ (h₂ C hC).1, fun C hC ↦ (h₂ C hC).2.1,
      fun C hC ↦ (h₂ C hC).2.2, fun x hx ↦ by simpa using h₃ hx, fun C hC D hD x ⟨hxC, hxD⟩ ↦ ?_⟩⟩
  · refine Set.disjoint_left.2 fun x hxC hxD ↦ hCD ?_
    obtain ⟨c, hc, rfl⟩ := hxC
    exact (h.existsUnique_cell (sum_mem fun j hj ↦ smul_mem _ (hc j hj).le
      (subset_hull ⟨j, h.subset C hC hj, rfl⟩))).unique ⟨hC, c, hc, rfl⟩ ⟨hD, hxD⟩
  · obtain ⟨C', hC', c, hc, rfl⟩ := exists_subset_pos hxC
    obtain ⟨D', hD', hd⟩ := exists_subset_pos hxD
    obtain rfl : C' = D' := h₄.elim_set ((h₂ C hC).2.2 C' (by exact_mod_cast hC'))
      ((h₂ D hD).2.2 D' (by exact_mod_cast hD')) _ ⟨c, hc, rfl⟩ hd
    exact sum_mem fun j hj ↦ smul_mem _ (hc j hj).le (subset_hull ⟨j, ⟨hC' hj, hD' hj⟩, rfl⟩)

/-- A triangulation induces a triangulation of the vectors in a face, which span the face. -/
theorem isTriangulation_faceTrace (h : IsTriangulation 𝕜 v A T) {F : PointedCone 𝕜 V}
    (hF : F.IsFaceOf (hull 𝕜 (v '' A))) :
    hull 𝕜 (v '' {j ∈ A | v j ∈ F}) = F ∧
      IsTriangulation 𝕜 v {j ∈ A | v j ∈ F} (faceTrace v T F) :=
  ⟨hull_face hF, h.faceTrace hF⟩

/-- **Point configurations.** Points `p j` give vectors `(1, p j)`, and the cells of a triangulation
of these, the empty one left out, are the simplices of a simplicial complex in the sense of Mathlib
that fills the convex hull of the points. -/
theorem exists_simplicialComplex [DecidableEq V] (p : J → V)
    (h : IsTriangulation 𝕜 (fun j ↦ ((1 : 𝕜), p j)) A T) :
    ∃ K : Geometry.SimplicialComplex 𝕜 V, K.faces = {s | ∃ C ∈ T, C.Nonempty ∧ C.image p = s} ∧
      K.space = convexHull 𝕜 (p '' A) := by
  refine ⟨{ faces := {s | ∃ C ∈ T, C.Nonempty ∧ C.image p = s}, isRelLowerSet_faces := ?_,
            indep := ?_, inter_subset_convexHull := ?_ }, rfl, Set.ext fun x ↦ ?_⟩
  · rintro _ ⟨C, hC, hC', rfl⟩
    refine ⟨hC'.image p, fun t ht ht' ↦ ?_⟩
    obtain ⟨D, hD, rfl⟩ := Finset.subset_image_iff.1 ht
    exact ⟨D, h.mem_of_subset C hC D (by exact_mod_cast hD), by simpa using ht', rfl⟩
  · rintro _ ⟨C, hC, -, rfl⟩
    have : AffineIndependent 𝕜 fun j : C ↦ p j := affineIndependent_iff.2 fun s w hw hw' ↦
      linearIndependent_iff'.1 (h.linearIndepOn C hC) s w
        (by simp [Prod.ext_iff, Prod.fst_sum, Prod.snd_sum, hw, hw'])
    have h' := this.range
    rwa [show Set.range (fun j : C ↦ p j) = (C.image p : Finset V) by ext; simp] at h'
  · rintro _ _ ⟨C, hC, -, rfl⟩ ⟨D, hD, -, rfl⟩ x hx
    simp only [Finset.coe_image, Set.mem_inter_iff, mem_convexHull_image_iff] at hx ⊢
    exact convexHull_mono (Set.image_inter_subset p C D)
      (mem_convexHull_image_iff.2 (h.inter C hC D hD hx))
  · simp only [Geometry.SimplicialComplex.mem_space_iff, mem_convexHull_image_iff]
    constructor
    · rintro ⟨_, ⟨C, hC, -, rfl⟩, hx⟩
      rw [Finset.coe_image, mem_convexHull_image_iff] at hx
      exact Submodule.span_mono (Set.image_mono (h.subset C hC)) hx
    · intro hx
      obtain ⟨C, hC, hx⟩ := h.cover _ hx
      rw [← mem_convexHull_image_iff, ← Finset.coe_image] at hx
      refine ⟨_, ⟨C, hC, ?_, rfl⟩, hx⟩
      simpa using convexHull_nonempty_iff.1 ⟨x, hx⟩

end General

/-- **The triangulations of a point configuration**, given by their simplices of full dimension, are
those of the vectors `(1, p j)`, given by all cells. -/
theorem isTriangulation_points_iff {J E : Type*} [AddCommGroup E] [Module ℝ E] {p : J → E}
    {A : Set J} {T : Set (Set J)} (hA : A.Finite) (hA' : A.Nonempty)
    (hT : ∀ s ∈ T, affineSpan ℝ (p '' s) = affineSpan ℝ (p '' A)) :
    IsTriangulation ℝ (fun j ↦ ((1 : ℝ), p j)) A {C | ∃ s ∈ T, (C : Set J) ⊆ s} ↔
      Published3.PointConfiguration.IsTriangulation p A T :=
  VectorConfiguration.isTriangulation_points_iff hA hA' hT

private theorem eq_of_threeCoeff_eq {C D : Finset (Fin 3)} {c d : Fin 3 → ℚ} (hc : ∀ j ∈ C, 0 < c j)
    (hd : ∀ j ∈ D, 0 < d j) (h : ∀ j, threeCoeff C c j = threeCoeff D d j) : C = D := by
  ext j
  have := h j
  have := hc j
  have := hd j
  by_cases hC : j ∈ C <;> by_cases hD : j ∈ D <;> simp_all [threeCoeff]

private theorem threeCoeff_nonneg {C : Finset (Fin 3)} {c : Fin 3 → ℚ} (hc : ∀ j ∈ C, 0 < c j)
    (j : Fin 3) : 0 ≤ threeCoeff C c j := by
  unfold threeCoeff
  split_ifs with h
  exacts [(hc j h).le, le_rfl]

/-- The middle vector cuts the quadrant into two simplicial cones. -/
theorem isTriangulation_three :
    IsTriangulation ℚ three Set.univ {C | C ⊆ {0, 1} ∨ C ⊆ {1, 2}} := by
  refine isTriangulation_iff.2 ⟨Set.toFinite _, fun C hC ↦ ⟨Set.subset_univ _, ?_, ?_⟩, ?_, ?_⟩
  · rcases hC with hC | hC
    · exact linearIndepOn_three (i := 2) fun h ↦ by simpa using hC h
    · exact linearIndepOn_three (i := 0) fun h ↦ by simpa using hC h
  · exact fun D hD ↦ hC.imp hD.trans hD.trans
  · intro x hx
    obtain ⟨h₁, h₂⟩ := (mem_hull_three x).1 hx
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, SetLike.mem_coe, exists_prop]
    rcases le_total x.1 x.2 with h | h
    · refine ⟨{1, 2}, .inr subset_rfl, mem_hull_image_iff.2 ⟨![0, x.1, x.2 - x.1], ?_, ?_⟩⟩
      · simp [h₁, h]
      · simp [three]
    · refine ⟨{0, 1}, .inl subset_rfl, mem_hull_image_iff.2 ⟨![x.1 - x.2, x.2, 0], ?_, ?_⟩⟩
      · simp [h₂, h]
      · simp [three]
  · intro C hC D hD hCD
    refine Set.disjoint_left.2 fun x ⟨c, hc, h⟩ ⟨d, hd, h'⟩ ↦ hCD (eq_of_threeCoeff_eq hc hd ?_)
    rw [← h', sum_three, sum_three, Prod.mk.injEq] at h
    have hc := threeCoeff_nonneg hc
    have hd := threeCoeff_nonneg hd
    have hc' : threeCoeff C c 2 = 0 ∨ threeCoeff C c 0 = 0 := hC.imp
      (fun hC ↦ if_neg fun h ↦ by simpa using hC h) fun hC ↦ if_neg fun h ↦ by simpa using hC h
    have hd' : threeCoeff D d 2 = 0 ∨ threeCoeff D d 0 = 0 := hD.imp
      (fun hD ↦ if_neg fun h ↦ by simpa using hD h) fun hD ↦ if_neg fun h ↦ by simpa using hD h
    have h₀ := hc 0
    have h₁ := hc 1
    have h₂ := hc 2
    have k₀ := hd 0
    have k₁ := hd 1
    have k₂ := hd 2
    intro j
    rcases hc' with hc' | hc' <;> rcases hd' with hd' | hd' <;> fin_cases j <;> grind

/-- The quadrant is a simplicial cone itself, so the middle vector need not be used. -/
theorem isTriangulation_three_coarse : IsTriangulation ℚ three Set.univ {C | C ⊆ {0, 2}} := by
  refine isTriangulation_subsets (linearIndepOn_three (i := 1) (by simp)) (Set.subset_univ _)
    fun j _ ↦ ?_
  refine mem_hull_image_iff.2 ⟨![(three j).1, 0, (three j).2], ?_, ?_⟩
  · fin_cases j <;> simp [three]
  · fin_cases j <;> simp [three]

/-- Half of the quadrant does not cover it. -/
theorem not_isTriangulation_half : ¬ IsTriangulation ℚ three Set.univ {C | C ⊆ {0, 1}} := by
  intro h
  obtain ⟨C, hC, hx⟩ := h.cover (0, 1) ((mem_hull_three _).2 (by simp))
  obtain ⟨D, hD, c, hc, h⟩ := exists_subset_pos hx
  have := threeCoeff_nonneg hc 0
  rw [sum_three, Prod.mk.injEq] at h
  have : threeCoeff D c 2 = 0 := if_neg fun h ↦ by simpa using hC (hD h)
  have := threeCoeff_nonneg hc 1
  linarith

/-- The quadrant and its half overlap. -/
theorem not_isTriangulation_overlap :
    ¬ IsTriangulation ℚ three Set.univ {C | C ⊆ {0, 1} ∨ C ⊆ {0, 2}} := by
  intro h
  have := h.inter {1} (.inl (by simp)) {0, 2} (.inr subset_rfl)
    (show three 1 ∈ _ from ⟨subset_hull (by simp),
      mem_hull_image_iff.2 ⟨fun _ ↦ 1, by simp, by simp [three]⟩⟩)
  simp [three] at this

/-- Only the vectors of the configuration may be used. -/
theorem not_isTriangulation_empty : ¬ IsTriangulation ℚ three ∅ {C | C ⊆ {0}} := fun h ↦
  h.subset {0} (Finset.Subset.refl _) (by simp : (0 : Fin 3) ∈ _)

/-- The cone over a basis of a space of infinite dimension is not triangulated by its faces, as
there are infinitely many. -/
theorem not_isTriangulation_infinite :
    ¬ IsTriangulation ℚ (fun n : ℕ ↦ Finsupp.single n (1 : ℚ)) Set.univ Set.univ := fun h ↦
  Set.infinite_univ h.finite

/-- A line is the cone over two opposite vectors, which cut it into two half-lines. -/
theorem isTriangulation_line :
    IsTriangulation ℚ (![1, -1] : Fin 2 → ℚ) Set.univ {C | C ⊆ {0} ∨ C ⊆ {1}} := by
  have hi (i : Fin 2) : LinearIndepOn ℚ (![1, -1] : Fin 2 → ℚ) {i} :=
    LinearIndepOn.singleton (by fin_cases i <;> simp)
  have h₀ {C : Finset (Fin 2)} (hC : C ⊆ {0}) {x : ℚ}
      (hx : x ∈ hull ℚ ((![1, -1] : Fin 2 → ℚ) '' C)) : 0 ≤ x := by
    obtain ⟨c, hc, rfl⟩ := mem_hull_image_iff.1 hx
    refine Finset.sum_nonneg fun j hj ↦ ?_
    obtain rfl := Finset.mem_singleton.1 (hC hj)
    simpa using hc 0 hj
  have h₁ {C : Finset (Fin 2)} (hC : C ⊆ {1}) {x : ℚ}
      (hx : x ∈ hull ℚ ((![1, -1] : Fin 2 → ℚ) '' C)) : x ≤ 0 := by
    obtain ⟨c, hc, rfl⟩ := mem_hull_image_iff.1 hx
    refine Finset.sum_nonpos fun j hj ↦ ?_
    obtain rfl := Finset.mem_singleton.1 (hC hj)
    simpa using hc 1 hj
  refine ⟨Set.toFinite _, fun _ _ ↦ Set.subset_univ _, fun C hC ↦ ?_,
    fun C hC D hD ↦ hC.imp hD.trans hD.trans, fun x _ ↦ ?_, fun C hC D hD x hx ↦ ?_⟩
  · exact hC.elim (fun h ↦ (hi 0).mono (by exact_mod_cast h)) fun h ↦ (hi 1).mono
      (by exact_mod_cast h)
  · rcases le_total 0 x with h | h
    · exact ⟨{0}, .inl subset_rfl, mem_hull_image_iff.2 ⟨fun _ ↦ x, by simpa, by simp⟩⟩
    · exact ⟨{1}, .inr subset_rfl, mem_hull_image_iff.2 ⟨fun _ ↦ -x, by simpa, by simp⟩⟩
  · rcases hC with hC | hC <;> rcases hD with hD | hD
    · exact hull_inf_hull_le (hi 0) (by exact_mod_cast hC) (by exact_mod_cast hD) hx
    · exact (le_antisymm (h₁ hD hx.2) (h₀ hC hx.1)).symm ▸ zero_mem (hull ℚ _)
    · exact (le_antisymm (h₁ hC hx.1) (h₀ hD hx.2)).symm ▸ zero_mem (hull ℚ _)
    · exact hull_inf_hull_le (hi 1) (by exact_mod_cast hC) (by exact_mod_cast hD) hx

/-- A line is no cell. -/
theorem not_isTriangulation_line :
    ¬ IsTriangulation ℚ (![1, -1] : Fin 2 → ℚ) Set.univ Set.univ := fun h ↦ by
  simpa using linearIndepOn_finset_iff.1 (h.linearIndepOn Finset.univ (Set.mem_univ _))
    (fun _ ↦ 1) (by simp) 0

/-- The triangulation into two cones induces on the face through `(1, 0)` the one with this vector
and the apex. -/
theorem faceTrace_three :
    faceTrace three {C | C ⊆ {0, 1} ∨ C ⊆ {1, 2}} (hull ℚ {((1 : ℚ), (0 : ℚ))}) =
      {C | C ⊆ {0}} := by
  have h (j : Fin 3) : three j ∈ hull ℚ {((1 : ℚ), (0 : ℚ))} ↔ j = 0 := by
    refine ⟨fun h ↦ ?_, fun h ↦ h ▸ subset_hull (by simp [three])⟩
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 h
    fin_cases j <;> simp_all [three, Prod.ext_iff]
  ext C
  simp only [faceTrace, h, Set.mem_ofPred_eq, Finset.subset_singleton_iff']
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨.inl fun j hj ↦ by simp [h j hj], h⟩⟩

end Published2.VectorConfiguration.Triangulation.Sanity
