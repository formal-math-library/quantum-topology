/-
Tests for cones over simplicial complexes.
-/
import Canon.Published3.SimplicialComplex.Cone
import Canon.SimplicialComplex.SingularManifold
import Canon.SimplicialComplex.StarLink
import Mathlib.Tactic

/-!
# Tests for cones over simplicial complexes

Every simplex of a cone either misses the apex or is spanned by the apex and a simplex of the base.
The star of a vertex is the cone on its link, the cone over a hexagon has six triangles, and coning
off the boundary of a simplex gives the boundary of a simplex with one vertex more.
-/

namespace Published3

namespace ConeChecks

variable {V : Type*}

/-- The simplices of a cone without the apex are those of the base. -/
theorem map_some_mem_complexCone {K : PreAbstractSimplicialComplex V} {s : Finset V} :
    s.map .some ∈ complexCone K ↔ s ∈ K := by
  have h : (s.map Function.Embedding.some).eraseNone = s := by
    ext; simp
  constructor
  · rintro ⟨h0, h1⟩
    rw [h] at h1
    exact h1.resolve_left (Finset.map_nonempty.1 h0).ne_empty
  · intro hs
    refine ⟨Finset.map_nonempty.2 (K.isRelLowerSet_faces hs).1, Or.inr ?_⟩
    rwa [h]

/-- The simplices of a cone with the apex are the apex and its joins with the simplices of the
base. -/
theorem insertNone_mem_complexCone {K : PreAbstractSimplicialComplex V} {s : Finset V} :
    s.insertNone ∈ complexCone K ↔ s = ∅ ∨ s ∈ K := by
  constructor
  · rintro ⟨-, h1⟩
    rwa [Finset.eraseNone_insertNone] at h1
  · intro hs
    refine ⟨⟨none, Finset.none_mem_insertNone⟩, ?_⟩
    rwa [Finset.eraseNone_insertNone]

/-- The simplices of `K` with `L` coned off that miss the apex are those of `K` and `L`. -/
theorem map_some_mem_coneOff [DecidableEq V] {K L : PreAbstractSimplicialComplex V} {s : Finset V} :
    s.map .some ∈ coneOff K L ↔ s ∈ K ∨ s ∈ L := by
  refine or_congr ⟨?_, fun hs => ⟨s, hs, (Finset.map_eq_image .some s).symm⟩⟩
    map_some_mem_complexCone
  rintro ⟨u, hu, h⟩
  rwa [← Finset.map_injective .some ((Finset.map_eq_image .some u).trans h)]

/-- The simplices of `K` with `L` coned off that contain the apex are the apex and its joins with
the simplices of `L`. -/
theorem insertNone_mem_coneOff [DecidableEq V] {K L : PreAbstractSimplicialComplex V}
    {s : Finset V} : s.insertNone ∈ coneOff K L ↔ s = ∅ ∨ s ∈ L := by
  refine ⟨?_, fun hs => Or.inr (insertNone_mem_complexCone.2 hs)⟩
  rintro (⟨u, hu, h⟩ | h)
  · have h2 : none ∈ u.image some := (Finset.ext_iff.1 h none).2 Finset.none_mem_insertNone
    simp at h2
  · exact insertNone_mem_complexCone.1 h

/-- A set of vertices that misses the apex consists of vertices of the base. -/
theorem image_some_eraseNone [DecidableEq V] {s : Finset (Option V)} (h : none ∉ s) :
    s.eraseNone.image some = s := by
  ext (_ | v)
  · simpa using h
  · simp

/-- The link of the apex is the base of the cone. -/
theorem link_apex [DecidableEq V] (K : PreAbstractSimplicialComplex V) :
    (complexCone K).link {none} = K.map some := by
  refine PreAbstractSimplicialComplex.ext (Set.ext fun t => ?_)
  constructor
  · rintro ⟨h0, h1, h2, h3⟩
    have h4 : none ∉ t := fun h => Finset.disjoint_left.1 h1 h (Finset.mem_singleton_self _)
    have h5 : (t ∪ {none}).eraseNone = t.eraseNone := by ext; simp
    rw [h5] at h3
    refine ⟨t.eraseNone, h3.resolve_left fun h => ?_, image_some_eraseNone h4⟩
    rw [← image_some_eraseNone h4, h] at h0
    exact Finset.not_nonempty_empty h0
  · rintro ⟨s, hs, rfl⟩
    have h5 : (s.image some ∪ {none}).eraseNone = s := by ext; simp
    refine ⟨(K.isRelLowerSet_faces hs).1.image _, by simp, ⟨none, by simp⟩, Or.inr ?_⟩
    rwa [h5]

/-- The star of a vertex is the cone on its link, with the vertex in the place of the apex. -/
theorem simplexStar_vertex [DecidableEq V] (K : PreAbstractSimplicialComplex V) (x : V)
    (hx : {x} ∈ K.faces) :
    K.simplexStar ⟨{x}, hx⟩ =
      (complexCone (K.simplexLink ⟨{x}, hx⟩)).map fun y => y.getD x := by
  refine PreAbstractSimplicialComplex.ext (Set.ext fun t => ?_)
  constructor
  · rintro ⟨h0, u, hu, hxu, htu⟩
    have hxu' : x ∈ u := Finset.singleton_subset_iff.1 hxu
    by_cases hxt : x ∈ t
    · refine ⟨(t.erase x).insertNone, ⟨⟨none, Finset.none_mem_insertNone⟩, ?_⟩, ?_⟩
      · rw [Finset.eraseNone_insertNone]
        refine (t.erase x).eq_empty_or_nonempty.imp id fun h => ⟨⟨h, u, hu, hxu, ?_⟩, ?_⟩
        · exact (t.erase_subset x).trans htu
        · simp
      · ext v
        simp only [Finset.mem_image, Option.exists]
        by_cases hv : v = x
        · simp [hv, hxt]
        · simp [hv, Ne.symm hv]
    · refine ⟨t.image some, ⟨h0.image _, Or.inr ?_⟩, ?_⟩
      · have h5 : (t.image some).eraseNone = t := by ext; simp
        rw [h5]
        exact ⟨⟨h0, u, hu, hxu, htu⟩, by simpa using hxt⟩
      · ext; simp
  · rintro ⟨s, ⟨h0, h1⟩, rfl⟩
    refine ⟨h0.image _, ?_⟩
    rcases h1 with h1 | ⟨⟨-, u, hu, hxu, hsu⟩, -⟩
    · refine ⟨{x}, hx, subset_rfl, fun v hv => ?_⟩
      obtain ⟨_ | w, hw, rfl⟩ := Finset.mem_image.1 hv
      · exact Finset.mem_singleton_self x
      · exact absurd (Finset.mem_eraseNone.2 hw) (by simp [h1])
    · refine ⟨u, hu, hxu, fun v hv => ?_⟩
      obtain ⟨_ | w, hw, rfl⟩ := Finset.mem_image.1 hv
      · exact Finset.singleton_subset_iff.1 hxu
      · exact hsu (Finset.mem_eraseNone.2 hw)

/-- The boundary of a hexagon. -/
def hexagon : PreAbstractSimplicialComplex (ZMod 6) where
  faces := {s | s.Nonempty ∧ ∃ i, s ⊆ {i, i + 1}}
  isRelLowerSet_faces := fun _ hs =>
    ⟨hs.1, fun _ hts ht => ⟨ht, hs.2.imp fun _ h => hts.trans h⟩⟩

/-- The cone over a hexagon has six triangles, one for each side. -/
theorem card_triangles_hexagon :
    {s : Finset (Option (ZMod 6)) | s ∈ complexCone hexagon ∧ s.card = 3}.ncard = 6 := by
  have h : {s : Finset (Option (ZMod 6)) | s ∈ complexCone hexagon ∧ s.card = 3} =
      Set.range fun i : ZMod 6 => {none, some i, some (i + 1)} := by
    have key : ∀ s : Finset (Option (ZMod 6)), (s.Nonempty ∧ (s.eraseNone = ∅ ∨
        s.eraseNone.Nonempty ∧ ∃ i, s.eraseNone ⊆ {i, i + 1})) ∧ s.card = 3 ↔
          ∃ i : ZMod 6, ({none, some i, some (i + 1)} : Finset (Option (ZMod 6))) = s := by
      decide +kernel
    exact Set.ext key
  rw [h, Set.ncard_range_of_injective, Nat.card_zmod]
  decide

/-- The simplex with the vertices `V`. -/
def simplex (V : Type*) : PreAbstractSimplicialComplex V := ⊤

/-- The boundary of the simplex with the vertices `V`: its proper faces. -/
def simplexBoundary (V : Type*) [Fintype V] : PreAbstractSimplicialComplex V where
  faces := {s | s.Nonempty ∧ s ≠ Finset.univ}
  isRelLowerSet_faces := fun _ hs =>
    ⟨hs.1, fun _ hts ht => ⟨ht, fun h => hs.2 (Finset.univ_subset_iff.1 (h ▸ hts))⟩⟩

/-- Coning off the boundary of a simplex gives the boundary of a simplex with one vertex more: a
sphere made of two balls. -/
theorem coneOff_simplexBoundary [Fintype V] [DecidableEq V] [Nonempty V] :
    coneOff (simplex V) (simplexBoundary V) = simplexBoundary (Option V) := by
  refine PreAbstractSimplicialComplex.ext (Set.ext fun s => ?_)
  constructor
  · rintro (⟨u, hu, rfl⟩ | ⟨h0, h1⟩)
    · refine ⟨hu.image _, fun h => ?_⟩
      have h2 : none ∈ u.image some := (Finset.ext_iff.1 h none).2 (Finset.mem_univ none)
      simp at h2
    · refine ⟨h0, ?_⟩
      rintro rfl
      have h2 : (Finset.univ : Finset (Option V)).eraseNone = Finset.univ := by ext; simp
      rw [h2] at h1
      exact h1.elim Finset.univ_nonempty.ne_empty fun h => h.2 rfl
  · rintro ⟨h0, h1⟩
    by_cases h : none ∈ s
    · refine Or.inr ⟨h0, s.eraseNone.eq_empty_or_nonempty.imp id fun h2 => ⟨h2, fun h3 => h1 ?_⟩⟩
      ext (_ | v)
      · simpa using h
      · simpa using Finset.ext_iff.1 h3 v
    · refine Or.inl ⟨s.eraseNone, ?_, image_some_eraseNone h⟩
      rw [← image_some_eraseNone h] at h0
      exact Finset.image_nonempty.1 h0

end ConeChecks

end Published3
