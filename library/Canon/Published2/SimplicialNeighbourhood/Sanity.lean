/-
Tests for simplicial neighbourhoods.
-/
import Canon.AlgebraicTopology.Spectrum.SpanierWhitehead.Geometric
import Canon.DefectTQFT.Orbifold.DualStratification
import Canon.Published2.SimplicialNeighbourhood

/-!
# Tests for simplicial neighbourhoods

* The neighbourhood in terms of faces; the regular neighbourhoods of the library are those in the
  second barycentric subdivision.
* On a subdivided line the neighbourhood of a vertex consists of two edges, its frontier of their
  other ends.
* In the barycentric subdivision the vertices of the frontier are the simplices that meet the
  subcomplex without lying in it.
-/

namespace Published2.SimplicialNeighbourhood.Sanity

variable {V : Type*} {K L : PreAbstractSimplicialComplex V} {s : Finset V}

/-- A simplex has a vertex in a complex exactly when it has a face in it. -/
theorem exists_vertex_iff : (∃ v ∈ s, {v} ∈ L.faces) ↔ ∃ t ∈ L.faces, t ⊆ s := by
  constructor
  · rintro ⟨v, hv, hL⟩
    exact ⟨{v}, hL, Finset.singleton_subset_iff.2 hv⟩
  · rintro ⟨t, ht, hts⟩
    obtain ⟨v, hv⟩ := (L.isRelLowerSet_faces ht).1
    exact ⟨v, hts hv, (L.isRelLowerSet_faces ht).2 (Finset.singleton_subset_iff.2 hv)
      (Finset.singleton_nonempty v)⟩

/-- A simplex belongs to the neighbourhood exactly when it is a face of a simplex of the complex that
has a face in the subcomplex. -/
theorem mem_neighbourhood_iff : s ∈ (neighbourhood K L).faces ↔
    s.Nonempty ∧ ∃ t ∈ K.faces, s ⊆ t ∧ ∃ r ∈ L.faces, r ⊆ t :=
  and_congr_right fun _ => exists_congr fun _ => and_congr_right fun _ =>
    and_congr_right fun _ => exists_vertex_iff

/-- The regular neighbourhoods of the library are simplicial neighbourhoods in the second barycentric
subdivision. -/
theorem neighbourhood_eq_regularNeighborhood (K : AbstractSimplicialComplex V) :
    neighbourhood
      (DefectTQFT.barycentricSubdivision
        (DefectTQFT.barycentricSubdivision K.toPreAbstractSimplicialComplex))
      (DefectTQFT.barycentricSubdivision (DefectTQFT.barycentricSubdivision L)) =
        K.regularNeighborhood L := rfl

/-- A subcomplex lies in its neighbourhood, and this lies in the complex. -/
theorem le_neighbourhood (h : L ≤ K) : L ≤ neighbourhood K L ∧ neighbourhood K L ≤ K := by
  refine ⟨fun s hs => ⟨(L.isRelLowerSet_faces hs).1, s, h hs, subset_rfl, ?_⟩, ?_⟩
  · exact exists_vertex_iff.2 ⟨s, hs, subset_rfl⟩
  · rintro s ⟨hs, t, ht, hst, -⟩
    exact (K.isRelLowerSet_faces ht).2 hst hs

/-- The neighbourhood of the empty complex is empty; the whole complex is its own neighbourhood,
without a frontier. -/
theorem neighbourhood_bot_self : neighbourhood K ⊥ = ⊥ ∧ neighbourhood K K = K ∧
    frontier K K = ⊥ := by
  refine ⟨bot_unique ?_, le_antisymm (le_neighbourhood le_rfl).2 (le_neighbourhood le_rfl).1,
    bot_unique ?_⟩
  · rintro s ⟨-, t, -, -, v, -, hv⟩
    exact hv
  · rintro s ⟨⟨⟨v, hv⟩, t, ht, hst, -⟩, h⟩
    exact h v hv ((K.isRelLowerSet_faces ht).2 (Finset.singleton_subset_iff.2 (hst hv))
      (Finset.singleton_nonempty v))

/-! ### The line -/

/-- The line with its integer points as vertices. -/
def line : PreAbstractSimplicialComplex ℤ where
  faces := {s | s.Nonempty ∧ ∃ k, s ⊆ {k, k + 1}}
  isRelLowerSet_faces := fun _ ⟨hs, k, hk⟩ => ⟨hs, fun _ hrs hr => ⟨hr, k, hrs.trans hk⟩⟩

/-- The vertex zero. -/
def origin : PreAbstractSimplicialComplex ℤ where
  faces := {{0}}
  isRelLowerSet_faces := by
    rintro _ rfl
    exact ⟨Finset.singleton_nonempty 0, fun _ hr hne =>
      (Finset.subset_singleton_iff.1 hr).resolve_left hne.ne_empty⟩

/-- The neighbourhood of the origin consists of the edges from `-1` to `0` and from `0` to `1`. -/
theorem neighbourhood_line (s : Finset ℤ) :
    s ∈ (neighbourhood line origin).faces ↔ s.Nonempty ∧ (s ⊆ {-1, 0} ∨ s ⊆ {0, 1}) := by
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨t, ⟨-, k, hk⟩, hst, v, hv, hv0⟩
    obtain rfl := Finset.singleton_injective hv0
    have h0 := hk hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at h0
    rcases h0 with rfl | h0
    · exact .inr (hst.trans hk)
    · obtain rfl : k = -1 := by omega
      exact .inl (hst.trans hk)
  · rintro (h | h)
    · exact ⟨_, ⟨⟨-1, by simp⟩, -1, subset_rfl⟩, h, 0, by simp, rfl⟩
    · exact ⟨_, ⟨⟨0, by simp⟩, 0, subset_rfl⟩, h, 0, by simp, rfl⟩

/-- The frontier of the neighbourhood of the origin consists of the points `-1` and `1`. -/
theorem frontier_line : (frontier line origin).faces = {{-1}, {1}} := by
  have h0 : ∀ v : ℤ, {v} ∈ origin.faces ↔ v = 0 := fun v => Finset.singleton_inj
  ext s
  refine (and_congr (neighbourhood_line s) (forall₂_congr fun v _ => not_congr (h0 v))).trans ?_
  constructor
  · rintro ⟨⟨hs, h | h⟩, hv⟩
    · refine .inl ((Finset.subset_singleton_iff.1 fun v hvs => ?_).resolve_left hs.ne_empty)
      have h1 : v = -1 ∨ v = 0 := by simpa using h hvs
      exact Finset.mem_singleton.2 (h1.resolve_right (hv v hvs))
    · refine .inr ((Finset.subset_singleton_iff.1 fun v hvs => ?_).resolve_left hs.ne_empty)
      have h1 : v = 0 ∨ v = 1 := by simpa using h hvs
      exact Finset.mem_singleton.2 (h1.resolve_left (hv v hvs))
  · rintro (rfl | rfl) <;> simp

/-! ### Derived neighbourhoods -/

/-- In the barycentric subdivision, the vertices of the frontier of the neighbourhood of a
subcomplex are the barycentres of the simplices that meet the subcomplex without lying in it. -/
theorem singleton_mem_frontier_iff (h : L ≤ K) :
    {s} ∈ (frontier (DefectTQFT.barycentricSubdivision K)
      (DefectTQFT.barycentricSubdivision L)).faces ↔
      s ∈ K.faces ∧ s ∉ L.faces ∧ ∃ v ∈ s, {v} ∈ L.faces := by
  have h1 : ∀ {M : PreAbstractSimplicialComplex V} {t}, {t} ∈
      (DefectTQFT.barycentricSubdivision M).faces ↔ t ∈ M.faces := fun {M t} =>
    ⟨fun ht => ht.2.1 t (Finset.mem_singleton_self t), fun ht => ⟨Finset.singleton_nonempty t,
      fun u hu => Finset.mem_singleton.1 hu ▸ ht, by simp⟩⟩
  rw [exists_vertex_iff]
  constructor
  · rintro ⟨⟨-, c, hc, hsc, t, htc, ht⟩, hs⟩
    have hs' := hs s (Finset.mem_singleton_self s)
    rw [h1] at hs' ht
    have hsc := Finset.singleton_subset_iff.1 hsc
    refine ⟨hc.2.1 s hsc, hs', t, ht, (hc.2.2.total htc hsc).resolve_right fun hst => hs' ?_⟩
    exact (L.isRelLowerSet_faces ht).2 hst (K.isRelLowerSet_faces (hc.2.1 s hsc)).1
  · classical
    rintro ⟨hs, hsL, t, ht, hts⟩
    refine ⟨⟨Finset.singleton_nonempty s, {t, s}, ⟨Finset.insert_nonempty _ _, ?_, ?_⟩, by simp,
      t, by simp, h1.2 ht⟩, fun u hu => ?_⟩
    · simpa using ⟨h ht, hs⟩
    · rw [Finset.coe_pair]
      exact IsChain.pair hts
    · rwa [Finset.mem_singleton.1 hu, h1]

end Published2.SimplicialNeighbourhood.Sanity
