/-
Tests for free faces of simplicial complexes.
-/
import Canon.Published3.SimplicialComplex.FreeFace
import Canon.Published3.SimplicialComplex.Generated
import Canon.Published3.SimplicialComplex.StellarExchange
import Canon.Topology.PiecewiseLinear.Collapse

/-!
# Tests for `Published3.IsFreeFace`

* Properties: the simplex has one vertex more than its free face, and it is a proper face of no
  simplex.  The elementary collapses are the steps that remove a simplex and a free face of it.
* Examples: the sides of a triangle, and in a complex of tetrahedra the triangles that lie in
  exactly one tetrahedron.
* Non-examples: a corner of a triangle; the boundary of a simplex has no free face.
-/

namespace Published3.FreeFaceSanity

variable {V : Type*} {K : PreAbstractSimplicialComplex V} {τ σ : Finset V}

/-- Property. The simplex has one vertex more than its free face. -/
theorem card_eq (h : IsFreeFace K τ σ) : σ.card = τ.card + 1 := by
  classical
  have hσ : σ ∈ {ρ ∈ K.faces | τ ⊂ ρ} := h.2 ▸ rfl
  obtain ⟨v, hv, hvτ⟩ := Finset.exists_of_ssubset hσ.2
  have hsub : insert v τ ⊆ σ := Finset.insert_subset hv hσ.2.1
  have hmem : insert v τ ∈ {ρ ∈ K.faces | τ ⊂ ρ} :=
    ⟨(K.isRelLowerSet_faces hσ.1).2 hsub (Finset.insert_nonempty v τ), Finset.ssubset_insert hvτ⟩
  rw [h.2] at hmem
  rw [← Set.mem_singleton_iff.1 hmem, Finset.card_insert_of_notMem hvτ]

/-- Property. A simplex with a free face is principal: it is a proper face of no simplex. -/
theorem not_ssubset (h : IsFreeFace K τ σ) {ρ : Finset V} (hρ : ρ ∈ K.faces) : ¬ σ ⊂ ρ := by
  intro hσρ
  have hσ : σ ∈ {ρ ∈ K.faces | τ ⊂ ρ} := h.2 ▸ rfl
  have hmem : ρ ∈ {ρ ∈ K.faces | τ ⊂ ρ} := ⟨hρ, hσ.2.trans hσρ⟩
  rw [h.2] at hmem
  exact hσρ.ne hmem.symm

/-- Property. An elementary simplicial collapse removes a simplex and a free face of it. -/
theorem isElementaryCollapse_iff {E : Type*} [AddCommGroup E] [Module ℝ E]
    (K L : Geometry.SimplicialComplex ℝ E) : K.IsElementaryCollapse L ↔
      ∃ τ σ, IsFreeFace K.toPreAbstractSimplicialComplex τ σ ∧ L.faces = K.faces \ {σ, τ} := by
  constructor
  · rintro ⟨σ, τ, hσ, hτ, hτσ, hcard, h, hL⟩
    refine ⟨τ, σ, ⟨hτ, Set.eq_singleton_iff_unique_mem.2 ⟨⟨hσ, hτσ.ssubset_of_ne ?_⟩, ?_⟩⟩, hL⟩
    · rintro rfl
      omega
    · exact fun ρ hρ => (h ρ hρ.1 hρ.2.1).resolve_left hρ.2.ne'
  · rintro ⟨τ, σ, h, hL⟩
    have hσ : σ ∈ {ρ ∈ K.faces | τ ⊂ ρ} := h.2 ▸ rfl
    refine ⟨σ, τ, hσ.1, h.1, hσ.2.1, card_eq h, fun ρ hρ hτρ => ?_, hL⟩
    rcases hτρ.eq_or_ssubset with h1 | h1
    · exact .inl h1.symm
    · exact .inr (h.2.subset ⟨hρ, h1⟩)

/-- Example. In a complex that is given by its simplices with `n + 1` vertices, for instance by its
tetrahedra, the free faces with `n` vertices are the faces of exactly one of them. -/
theorem generatedComplex_iff {T : Set (Finset V)} {n : ℕ} (hT : ∀ t ∈ T, t.card = n + 1)
    (hτ : τ.card = n) (hn : 0 < n) :
    IsFreeFace (generatedComplex T).toPreAbstractSimplicialComplex τ σ ↔ {t ∈ T | τ ⊆ t} = {σ} := by
  have h1 : {ρ ∈ (generatedComplex T).faces | τ ⊂ ρ} = {t ∈ T | τ ⊆ t} := by
    ext ρ
    constructor
    · rintro ⟨⟨-, t, ht, hρ⟩ | ⟨v, rfl⟩, h⟩
      · have h2 := Finset.card_lt_card h
        obtain rfl := Finset.eq_of_subset_of_card_le hρ (by rw [hT t ht]; omega)
        exact ⟨ht, h.1⟩
      · have h2 := Finset.card_lt_card h
        rw [Finset.card_singleton] at h2
        omega
    · rintro ⟨hρ, h⟩
      refine ⟨.inl ⟨Finset.card_pos.1 (by rw [hT ρ hρ]; omega), ρ, hρ, subset_rfl⟩,
        h.ssubset_of_ne ?_⟩
      rintro rfl
      have := hT τ hρ
      omega
  refine ⟨fun h => h1 ▸ h.2, fun h => ⟨?_, h1.trans h⟩⟩
  have hσ : σ ∈ {t ∈ T | τ ⊆ t} := h ▸ rfl
  exact .inl ⟨Finset.card_pos.1 (hτ ▸ hn), σ, hσ.1, hσ.2⟩

/-- Example. A side of a triangle is a free face. -/
theorem side : IsFreeFace (generatedComplex {{0, 1, 2}} : AbstractSimplicialComplex
    (Fin 3)).toPreAbstractSimplicialComplex {0, 1} {0, 1, 2} :=
  (generatedComplex_iff (n := 2) (by simp) rfl two_pos).2 (by
    ext t
    simp only [Set.mem_singleton_iff, Set.mem_ofPred_eq, and_iff_left_iff_imp]
    rintro rfl
    decide)

/-- Non-example. A corner of a triangle is not a free face of the triangle. -/
theorem not_corner : ¬ IsFreeFace (generatedComplex {{0, 1, 2}} : AbstractSimplicialComplex
    (Fin 3)).toPreAbstractSimplicialComplex {0} {0, 1, 2} := fun h =>
  absurd (card_eq h) (by decide)

/-- Non-example. The boundary of a simplex has no free face. -/
theorem not_simplexBoundary (A : Finset V) : ¬ IsFreeFace (simplexBoundary A) τ σ := fun h => by
  classical
  have hσ : σ ∈ {ρ ∈ (simplexBoundary A).faces | τ ⊂ ρ} := h.2 ▸ rfl
  obtain ⟨v, hv, hvσ⟩ := Finset.exists_of_ssubset hσ.1.2
  obtain ⟨w, hw, hwτ⟩ := Finset.exists_of_ssubset hσ.2
  have hmem : insert v τ ∈ {ρ ∈ (simplexBoundary A).faces | τ ⊂ ρ} := by
    refine ⟨⟨Finset.insert_nonempty v τ, (Finset.insert_subset hv (hσ.2.1.trans
      hσ.1.2.1)).ssubset_of_ne ?_⟩, Finset.ssubset_insert fun h1 => hvσ (hσ.2.1 h1)⟩
    intro h1
    rcases Finset.mem_insert.1 (h1 ▸ hσ.1.2.1 hw) with rfl | h2
    exacts [hvσ hw, hwτ h2]
  rw [h.2] at hmem
  exact hvσ (Set.mem_singleton_iff.1 hmem ▸ Finset.mem_insert_self v τ)

end Published3.FreeFaceSanity
