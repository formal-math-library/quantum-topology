import Canon.Published2.PureComplex
import Canon.Lemmas.Export.Knot.PatternComplexes
import Canon.Lemmas.SimplicialComplex.Examples
import Mathlib.Analysis.Convex.SimplicialComplex.Basic
import Mathlib.Data.Set.Card

/-!
# Tests for pure simplicial complexes

A pure complex of dimension `d` is determined by its facets, which may be any family of sets with
`d + 1` elements. The facets are the maximal faces, as in Mathlib, and the ridges arise from them by
leaving out one vertex. The boundary of the 4-simplex is pure of dimension three, with five facets
and ten ridges; a triangle with an edge attached to one of its vertices is not pure.
-/

namespace Published2.PureComplexTests

open PureComplex PreAbstractSimplicialComplex Export.ArcPatternTest

variable {V : Type*} {K : PreAbstractSimplicialComplex V} {d : ℕ}

/-- In a pure complex of dimension `d` no face has more than `d + 1` vertices. -/
theorem card_le (h : IsPure K d) {s : Finset V} (hs : s ∈ K.faces) : s.card ≤ d + 1 := by
  obtain ⟨t, ht, hst⟩ := h s hs
  exact ht.2 ▸ Finset.card_le_card hst

/-- In a pure complex the facets are the maximal faces. -/
theorem mem_facets_iff_maximal (h : IsPure K d) {s : Finset V} :
    s ∈ facets K d ↔ Maximal (· ∈ K.faces) s := by
  refine ⟨fun hs => ⟨hs.1, fun t ht hst => ?_⟩, fun hs => ?_⟩
  · exact (Finset.eq_of_subset_of_card_le hst (hs.2 ▸ card_le h ht)).ge
  · obtain ⟨t, ht, hst⟩ := h s hs.1
    exact (hs.eq_of_le ht.1 hst) ▸ ht

/-- For geometric complexes Mathlib calls the maximal faces facets. If the complex is pure, these
are the same. -/
theorem facets_eq_geometric_facets {𝕜 E : Type*} [Ring 𝕜] [PartialOrder 𝕜] [AddCommGroup E]
    [Module 𝕜 E] (K : Geometry.SimplicialComplex 𝕜 E)
    (h : IsPure K.toPreAbstractSimplicialComplex d) :
    facets K.toPreAbstractSimplicialComplex d = K.facets := by
  ext s
  rw [mem_facets_iff_maximal h, Geometry.SimplicialComplex.mem_facets]
  exact ⟨fun hs => ⟨hs.1, fun t ht hst => hs.eq_of_le ht hst⟩,
    fun hs => ⟨hs.1, fun t ht hst => (hs.2 t ht hst).ge⟩⟩

/-- A complex with a face is pure of at most one dimension. -/
theorem dim_unique {e : ℕ} (hK : K.faces.Nonempty) (h : IsPure K d) (h' : IsPure K e) : d = e := by
  obtain ⟨s, hs⟩ := hK
  obtain ⟨t, ht, -⟩ := h s hs
  obtain ⟨u, hu, -⟩ := h' s hs
  have h₁ := card_le h' ht.1
  have h₂ := card_le h hu.1
  rw [ht.2] at h₁
  rw [hu.2] at h₂
  omega

/-- Every family of sets with `d + 1` elements is the set of facets of exactly one pure complex of
dimension `d`. -/
theorem existsUnique_isPure (T : Set (Finset V)) (hT : ∀ t ∈ T, t.card = d + 1) :
    ∃! K : PreAbstractSimplicialComplex V, IsPure K d ∧ facets K d = T := by
  have hfac : facets (complexOf T) d = T := by
    ext s
    refine ⟨fun ⟨⟨_, t, ht, hst⟩, hs⟩ => ?_, fun hs => ⟨⟨?_, s, hs, Finset.Subset.refl s⟩, hT s hs⟩⟩
    · exact Finset.eq_of_subset_of_card_le hst (by rw [hT t ht, hs]) ▸ ht
    · exact Finset.card_pos.1 (by rw [hT s hs]; omega)
  refine ⟨complexOf T, ⟨fun s ⟨_, t, ht, hst⟩ => ⟨t, hfac.ge ht, hst⟩, hfac⟩, fun L ⟨hL, hLT⟩ => ?_⟩
  refine PreAbstractSimplicialComplex.ext (Set.ext fun s =>
    ⟨fun hs => ?_, fun ⟨hs, t, ht, hst⟩ => ?_⟩)
  · obtain ⟨t, ht, hst⟩ := hL s hs
    exact ⟨(L.isRelLowerSet_faces hs).1, t, hLT ▸ ht, hst⟩
  · exact (L.isRelLowerSet_faces (hLT ▸ ht : t ∈ facets L d).1).2 hst hs

/-- The ridges arise from the facets by leaving out one vertex. -/
theorem mem_ridges_iff_erase [DecidableEq V] {r : Finset V} :
    r ∈ ridges K d ↔ ∃ s ∈ facets K d, ∃ v ∈ s, r = s.erase v := by
  constructor
  · rintro ⟨⟨s, hs, hrs⟩, hcard⟩
    obtain ⟨v, hv, hvr⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (show r.card < s.card by rw [hcard, hs.2]; omega)
    refine ⟨s, hs, v, hv, Finset.eq_of_subset_of_card_le (fun w hw => ?_) ?_⟩
    · exact Finset.mem_erase.2 ⟨fun e => hvr (e ▸ hw), hrs hw⟩
    · rw [Finset.card_erase_of_mem hv, hs.2, hcard]; omega
  · rintro ⟨s, hs, v, hv, rfl⟩
    exact ⟨⟨s, hs, Finset.erase_subset v s⟩, by rw [Finset.card_erase_of_mem hv, hs.2]; rfl⟩

/-- In a pure complex of positive dimension `d` the ridges are the faces with `d` vertices. -/
theorem mem_ridges_iff (h : IsPure K d) (hd : 0 < d) {r : Finset V} :
    r ∈ ridges K d ↔ r ∈ K.faces ∧ r.card = d := by
  refine and_congr_left fun hr => ⟨fun ⟨s, hs, hrs⟩ => ?_, fun hrK => h r hrK⟩
  exact (K.isRelLowerSet_faces hs.1).2 hrs (Finset.card_pos.1 (hr ▸ hd))

/-- The boundary of the 4-simplex is pure of dimension three. -/
theorem isPure_boundary : IsPure (skeleton (Fin 5) 3) 3 := by
  intro s hs
  obtain ⟨t, hst, ht⟩ := Finset.exists_superset_card_eq hs.2 (by simp)
  exact ⟨t, ⟨⟨Finset.card_pos.1 (by omega), ht.le⟩, ht⟩, hst⟩

/-- A tetrahedron of the boundary of the 4-simplex is a facet. -/
theorem tetrahedron_mem_facets :
    ({0, 1, 2, 3} : Finset (Fin 5)) ∈ facets (skeleton (Fin 5) 3) 3 :=
  ⟨⟨by decide, by decide⟩, by decide⟩

/-- The boundary of the 4-simplex has five tetrahedra. -/
theorem ncard_facets_boundary : (facets (skeleton (Fin 5) 3) 3).ncard = 5 := by
  have h : facets (skeleton (Fin 5) 3) 3 =
      ((Finset.univ.powersetCard 4 : Finset (Finset (Fin 5))) : Set (Finset (Fin 5))) := by
    ext s
    simp only [Finset.mem_coe, Finset.mem_powersetCard, Finset.subset_univ, true_and]
    exact ⟨fun h => h.2, fun h => ⟨⟨Finset.card_pos.1 (by omega), h.le⟩, h⟩⟩
  rw [h, Set.ncard_coe_finset]
  rfl

/-- The boundary of the 4-simplex has ten triangles. -/
theorem ncard_ridges_boundary : (ridges (skeleton (Fin 5) 3) 3).ncard = 10 := by
  have h : ridges (skeleton (Fin 5) 3) 3 =
      ((Finset.univ.powersetCard 3 : Finset (Finset (Fin 5))) : Set (Finset (Fin 5))) := by
    ext s
    rw [mem_ridges_iff isPure_boundary (by decide)]
    simp only [Finset.mem_coe, Finset.mem_powersetCard, Finset.subset_univ, true_and]
    exact ⟨fun h => h.2, fun h => ⟨⟨Finset.card_pos.1 (by omega), by omega⟩, h⟩⟩
  rw [h, Set.ncard_coe_finset]
  rfl

/-- A triangle with an edge attached to one of its vertices is pure of no dimension. -/
theorem not_isPure_triangle_with_edge (d : ℕ) :
    ¬ IsPure (complexOf ({{0, 1, 2}, {2, 3}} : Set (Finset (Fin 4)))) d := by
  intro h
  have h₁ : ({0, 1, 2} : Finset (Fin 4)) ∈ facets (complexOf {{0, 1, 2}, {2, 3}}) d := by
    refine (mem_facets_iff_maximal h).2 ⟨⟨by decide, _, Or.inl rfl, by decide⟩, ?_⟩
    rintro t ⟨-, u, rfl | rfl, htu⟩ hst
    · exact htu
    · exact absurd (hst.trans htu) (by decide)
  have h₂ : ({2, 3} : Finset (Fin 4)) ∈ facets (complexOf {{0, 1, 2}, {2, 3}}) d := by
    refine (mem_facets_iff_maximal h).2 ⟨⟨by decide, _, Or.inr rfl, by decide⟩, ?_⟩
    rintro t ⟨-, u, rfl | rfl, htu⟩ hst
    · exact absurd (hst.trans htu) (by decide)
    · exact htu
  have := h₁.2.trans h₂.2.symm
  exact absurd this (by decide)

/-- A complex of points has one ridge, the empty set. -/
theorem ridges_points (n : ℕ) : ridges (skeleton (Fin (n + 1)) 0) 0 = {∅} := by
  ext r
  refine ⟨fun h => Finset.card_eq_zero.1 h.2, ?_⟩
  rintro rfl
  exact ⟨⟨{0}, ⟨⟨Finset.singleton_nonempty 0, by simp⟩, rfl⟩, Finset.empty_subset _⟩, rfl⟩

end Published2.PureComplexTests
