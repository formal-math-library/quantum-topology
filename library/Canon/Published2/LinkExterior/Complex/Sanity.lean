import Canon.Lemmas.Links2.FullSubcomplex
import Canon.Published2.ArcPresentation
import Canon.Published2.LinkExterior.Complex
import Canon.Published2.SimplicialNeighbourhood

/-!
# Tests for the triangulated exterior of a link

* The exterior and the closed neighbourhood of the link make up the second subdivision, and they
  meet in the frontier of the neighbourhood.
* The exterior has the homotopy type of the complement of the link.
-/

namespace Published2.LinkExterior.Sanity

open DefectTQFT Links.FullSubcomplex SimplicialNeighbourhood

variable {V : Type*} {T L : PreAbstractSimplicialComplex V}

/-- A vertex of the second subdivision lies on the link or in the exterior. -/
theorem singleton_mem_complex {v : Finset (Finset V)} :
    {v} ∈ complex T L ↔ v ∈ barycentricSubdivision T ∧ v ∉ barycentricSubdivision L := by
  refine and_congr ⟨fun h => h.2.1 v (Finset.mem_singleton_self v), fun h => ⟨by simp, ?_, ?_⟩⟩
    (by simp)
  · exact fun w hw => (Finset.mem_singleton.mp hw) ▸ h
  · simp

/-- The exterior of an end of an edge begins at the quarter point, the barycentre of the end and the
midpoint. -/
theorem edge : ({{{0}, {0, 1}}} : Finset (Finset (Finset (Fin 2)))) ∈
      complex ⊤ (SimplicialComplex.generatedBy {{0}}) ∧
    ({{{0}}} : Finset (Finset (Finset (Fin 2)))) ∉
      complex ⊤ (SimplicialComplex.generatedBy {{0}}) := by
  have h0 : ({0} : Finset (Fin 2)) ⊆ {0, 1} := by decide
  refine ⟨singleton_mem_complex.mpr ⟨⟨by simp, fun t ht => ?_, ?_⟩, fun h => ?_⟩,
    fun h => (singleton_mem_complex.mp h).2 ⟨by simp, fun t ht => ?_, by simp⟩⟩
  · rcases Finset.mem_insert.mp ht with rfl | ht
    · exact Finset.singleton_nonempty 0
    · exact Finset.mem_singleton.mp ht ▸ Finset.insert_nonempty 0 {1}
  · rw [Finset.coe_insert, Finset.coe_singleton]
    exact IsChain.pair h0
  · obtain ⟨-, t, rfl, ht⟩ := h.2.1 {0, 1} (by simp)
    exact absurd ht (by decide)
  · obtain rfl := Finset.mem_singleton.mp ht
    exact ⟨Finset.singleton_nonempty 0, _, rfl, subset_rfl⟩

/-- **The exterior of the link of a grid diagram** in Dynnikov's triangulation of the three-sphere.
All vertices of the triangulation lie on the link, but no triangle does. -/
theorem arcPresentation {n : ℕ} (G : Grid.Diagram n) :
    (∀ v, {{{v}}} ∉ complex (ArcPresentation.triangulation n) (ArcPresentation.link G)) ∧
      ∀ t ∈ ArcPresentation.triangulation n, 3 ≤ t.card →
        {{t}} ∈ complex (ArcPresentation.triangulation n) (ArcPresentation.link G) := by
  have hsd {K : PreAbstractSimplicialComplex (Fin n ⊕ Fin n)} {t} :
      {t} ∈ barycentricSubdivision K ↔ t ∈ K :=
    ⟨fun h => h.2.1 t (Finset.mem_singleton_self t),
      fun h => ⟨by simp, fun u hu => Finset.mem_singleton.mp hu ▸ h, by simp⟩⟩
  refine ⟨fun v h => (singleton_mem_complex.mp h).2 (hsd.mpr ?_), fun t ht h3 =>
    singleton_mem_complex.mpr ⟨hsd.mpr ht, fun h => ?_⟩⟩
  · rcases v with i | j
    · exact ⟨by simp, _, ⟨i, .inl rfl⟩, by simp⟩
    · exact ⟨by simp, _, ⟨G.O.symm j, .inl rfl⟩, by simp⟩
  · obtain ⟨-, u, ⟨i, rfl | rfl⟩, hu⟩ := hsd.mp h
    · exact absurd (h3.trans ((Finset.card_le_card hu).trans Finset.card_le_two)) (by decide)
    · exact absurd (h3.trans ((Finset.card_le_card hu).trans Finset.card_le_two)) (by decide)

/-- The simplices of the second subdivision of the link are the simplices of the second subdivision
of the sphere with all vertices on the link. -/
theorem subdivision_eq (h : L ≤ T) : barycentricSubdivision (barycentricSubdivision L) =
    inducedSubcomplex (barycentricSubdivision (barycentricSubdivision T))
      {v | v ∈ barycentricSubdivision L} := by
  ext s
  constructor
  · refine fun hs => ⟨⟨hs.1, fun v hv => ?_, hs.2.2⟩, hs.2.1⟩
    exact ⟨(hs.2.1 v hv).1, fun t ht => h ((hs.2.1 v hv).2.1 t ht), (hs.2.1 v hv).2.2⟩
  · exact fun hs => ⟨hs.1.1, hs.2, hs.1.2.2⟩

/-- **The exterior has the homotopy type of the complement of the link** in the polyhedron. -/
theorem nonempty_homotopyEquiv [Fintype V] (h : L ≤ T) :
    Nonempty (ContinuousMap.HomotopyEquiv (polyhedron (complex T L))
      ↥(polyhedron (barycentricSubdivision (barycentricSubdivision T)) \
        polyhedron (barycentricSubdivision (barycentricSubdivision L)))) := by
  rw [subdivision_eq h]
  exact Links.FullSubcomplex.nonempty_homotopyEquiv _ _

/-- The simplices of the second subdivision that meet the link form a neighbourhood of it; this and
the exterior make up the whole complex. -/
theorem neighbourhood_sup_complex :
    neighbourhood (barycentricSubdivision (barycentricSubdivision T))
      (barycentricSubdivision (barycentricSubdivision L)) ⊔ complex T L =
    barycentricSubdivision (barycentricSubdivision T) := by
  ext s
  constructor
  · rintro (⟨hs, t, ht, hst, -⟩ | hs)
    · exact (PreAbstractSimplicialComplex.isRelLowerSet_faces _ ht).2 hst hs
    · exact hs.1
  · intro hs
    by_cases h : ∃ v ∈ s, {v} ∈ (barycentricSubdivision (barycentricSubdivision L)).faces
    · exact .inl ⟨hs.1, s, hs, subset_rfl, h⟩
    · refine .inr ⟨hs, fun v hv hv' => h ⟨v, hv, by simp, fun w hw => ?_, by simp⟩⟩
      exact Finset.mem_singleton.mp hw ▸ hv'

/-- The exterior and the neighbourhood of the link meet in the frontier of the neighbourhood. -/
theorem neighbourhood_inf_complex :
    neighbourhood (barycentricSubdivision (barycentricSubdivision T))
      (barycentricSubdivision (barycentricSubdivision L)) ⊓ complex T L =
    frontier (barycentricSubdivision (barycentricSubdivision T))
      (barycentricSubdivision (barycentricSubdivision L)) := by
  ext s
  constructor
  · exact fun ⟨h, h'⟩ => ⟨h, fun v hv hv' => h'.2 hv (hv'.2.1 v (Finset.mem_singleton_self v))⟩
  · rintro ⟨h, h'⟩
    obtain ⟨hs, t, ht, hst, -⟩ := id h
    refine ⟨h, (PreAbstractSimplicialComplex.isRelLowerSet_faces _ ht).2 hst hs, fun v hv hv' => ?_⟩
    exact h' v hv ⟨by simp, fun w hw => Finset.mem_singleton.mp hw ▸ hv', by simp⟩

end Published2.LinkExterior.Sanity
