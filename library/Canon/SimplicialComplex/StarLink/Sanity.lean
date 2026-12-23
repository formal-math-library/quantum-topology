/-
Tests for the star and the link of a simplex.
-/
import Canon.SimplicialComplex.StarLink
import Canon.SimplicialComplex.SingularManifold
import Canon.Lemmas.SimplicialComplex.Examples
import Canon.Lemmas.SimplicialComplex.SingularManifold
import Canon.Topology.PiecewiseLinear.CombinatorialManifold.Basic

/-!
# Tests for the star and the link of a simplex

The running example is the boundary of the 4-simplex with vertices `Fin 5`, a triangulated
3-sphere: the complex `skeleton (Fin 5) 3` of all nonempty sets of at most four vertices.  There
the star of a vertex is the cone over the boundary of the opposite tetrahedron and its link is
that boundary; the link of an edge is the boundary of the opposite triangle, the link of a
triangle consists of the two remaining vertices, and the star of a tetrahedron is the
tetrahedron with its faces, with empty link.

The star is characterised as the least subcomplex that contains every simplex containing the
given one, and the link is compared with `PreAbstractSimplicialComplex.link`, which is defined
for all finite sets of vertices.
-/

namespace PreAbstractSimplicialComplex.StarLinkSanity

variable {V : Type*}

/-! ### The star -/

/-- Every simplex of the complex that contains `s` lies in the star of `s`. -/
theorem star_contains_cofaces (K : PreAbstractSimplicialComplex V) (s : K.faces) (u : Finset V)
    (hu : u ∈ K.faces) (hsu : (s : Finset V) ⊆ u) : u ∈ (K.simplexStar s).faces :=
  ⟨(K.isRelLowerSet_faces hu).1, u, hu, hsu, Finset.Subset.refl u⟩

/-- The simplex itself lies in its star. -/
theorem star_contains_simplex (K : PreAbstractSimplicialComplex V) (s : K.faces) :
    (s : Finset V) ∈ (K.simplexStar s).faces :=
  star_contains_cofaces K s s s.2 (Finset.Subset.refl _)

/-- The star is a subcomplex. -/
theorem star_subcomplex (K : PreAbstractSimplicialComplex V) (s : K.faces) :
    K.simplexStar s ≤ K := by
  rintro t ⟨ht, u, hu, -, htu⟩
  exact (K.isRelLowerSet_faces hu).2 htu ht

/-- The star of `s` is the least complex that contains all the simplices of `K` containing
`s`: a complex contains the star exactly when it contains these simplices. -/
theorem star_least (K L : PreAbstractSimplicialComplex V) (s : K.faces) :
    K.simplexStar s ≤ L ↔ ∀ u ∈ K.faces, (s : Finset V) ⊆ u → u ∈ L.faces := by
  constructor
  · intro h u hu hsu
    exact h (star_contains_cofaces K s u hu hsu)
  · rintro h t ⟨ht, u, hu, hsu, htu⟩
    exact (L.isRelLowerSet_faces (h u hu hsu)).2 htu ht

/-- The star of a larger simplex is smaller. -/
theorem star_antitone (K : PreAbstractSimplicialComplex V) (s s' : K.faces)
    (h : (s : Finset V) ⊆ s') : K.simplexStar s' ≤ K.simplexStar s := by
  rintro t ⟨ht, u, hu, hsu, htu⟩
  exact ⟨ht, u, hu, h.trans hsu, htu⟩

/-- Stars grow with the complex. -/
theorem star_monotone (K L : PreAbstractSimplicialComplex V) (h : K ≤ L) (s : K.faces) :
    K.simplexStar s ≤ L.simplexStar ⟨s, h s.2⟩ := by
  rintro t ⟨ht, u, hu, hsu, htu⟩
  exact ⟨ht, u, h hu, hsu, htu⟩

variable [DecidableEq V]

/-- A nonempty set of vertices is a face of the star of `s` exactly when together with `s` it
spans a simplex of the complex. -/
theorem star_iff_union (K : PreAbstractSimplicialComplex V) (s : K.faces) (t : Finset V) :
    t ∈ (K.simplexStar s).faces ↔ t.Nonempty ∧ t ∪ s ∈ K.faces := by
  constructor
  · rintro ⟨ht, u, hu, hsu, htu⟩
    exact ⟨ht, (K.isRelLowerSet_faces hu).2 (Finset.union_subset htu hsu)
      (ht.mono Finset.subset_union_left)⟩
  · rintro ⟨ht, h⟩
    exact ⟨ht, _, h, Finset.subset_union_right, Finset.subset_union_left⟩

/-- In the full simplex the star of every simplex is the full simplex. -/
theorem star_full_simplex (s : (⊤ : PreAbstractSimplicialComplex V).faces) :
    (⊤ : PreAbstractSimplicialComplex V).simplexStar s = ⊤ := by
  refine le_antisymm le_top ?_
  intro t ht
  have ht' : t.Nonempty := ht
  exact (star_iff_union ⊤ s t).mpr ⟨ht', ht'.mono Finset.subset_union_left⟩

/-- The faces of the star of `s` in a skeleton of the simplex. -/
theorem star_skeleton (d : ℕ) (s : (skeleton V d).faces) (t : Finset V) :
    t ∈ ((skeleton V d).simplexStar s).faces ↔ t.Nonempty ∧ (t ∪ s).card ≤ d + 1 := by
  rw [star_iff_union, mem_faces_skeleton]
  exact and_congr_right fun ht => and_iff_right (ht.mono Finset.subset_union_left)

/-- In the boundary of the 4-simplex the star of a vertex `v` is the cone with apex `v` over the
boundary of the opposite tetrahedron: a nonempty set is a face of it exactly when it has at most
three vertices other than `v`. -/
theorem star_vertex_simplex_boundary (v : Fin 5) (t : Finset (Fin 5)) :
    t ∈ ((skeleton (Fin 5) 3).simplexStar ⟨{v}, ⟨Finset.singleton_nonempty v, by simp⟩⟩).faces ↔
      t.Nonempty ∧ (t.erase v).card ≤ 3 := by
  rw [star_skeleton]
  refine and_congr_right fun _ => ?_
  rw [Finset.union_comm, ← Finset.insert_eq]
  by_cases hv : v ∈ t
  · rw [Finset.insert_eq_of_mem hv, ← Finset.card_erase_add_one hv]
    omega
  · rw [Finset.card_insert_of_notMem hv, Finset.erase_eq_of_notMem hv]
    omega

/-- In the boundary of the 4-simplex the star of the edge `{3, 4}` consists of the faces of the
three tetrahedra `{0, 1, 3, 4}`, `{0, 2, 3, 4}` and `{1, 2, 3, 4}` around the edge. -/
theorem star_edge_simplex_boundary (t : Finset (Fin 5)) :
    t ∈ ((skeleton (Fin 5) 3).simplexStar ⟨{3, 4}, ⟨by decide, by decide⟩⟩).faces ↔
      t.Nonempty ∧ (t ⊆ {0, 1, 3, 4} ∨ t ⊆ {0, 2, 3, 4} ∨ t ⊆ {1, 2, 3, 4}) := by
  rw [star_skeleton]
  revert t
  decide

/-- The tetrahedron `{0, 1, 2, 3}` of the boundary of the 4-simplex meets the edge `{3, 4}` but
does not contain it, and it is not in the star of that edge. -/
theorem star_edge_excludes_meeting_tetrahedron :
    ({0, 1, 2, 3} : Finset (Fin 5)) ∉
      ((skeleton (Fin 5) 3).simplexStar ⟨{3, 4}, ⟨by decide, by decide⟩⟩).faces := by
  rw [star_skeleton]
  decide

/-- In the boundary of the 4-simplex the star of a tetrahedron is that tetrahedron with all its
faces. -/
theorem star_tetrahedron_simplex_boundary (s : (skeleton (Fin 5) 3).faces)
    (hs : (s : Finset (Fin 5)).card = 4) (t : Finset (Fin 5)) :
    t ∈ ((skeleton (Fin 5) 3).simplexStar s).faces ↔ t.Nonempty ∧ t ⊆ s := by
  rw [star_skeleton]
  refine and_congr_right fun _ => ⟨fun h => ?_, fun h => ?_⟩
  · have h1 : (t ∪ (s : Finset (Fin 5))).card = (s : Finset (Fin 5)).card :=
      le_antisymm (by omega) (Finset.card_le_card Finset.subset_union_right)
    have h2 := Finset.eq_of_subset_of_card_le
      (Finset.subset_union_right : (s : Finset (Fin 5)) ⊆ t ∪ s) h1.le
    exact h2 ▸ Finset.subset_union_left
  · rw [Finset.union_eq_right.mpr h]
    omega

/-- In a complex without edges the star of a vertex is that vertex alone. -/
theorem star_isolated_vertex (s : (skeleton V 0).faces) (t : Finset V) :
    t ∈ ((skeleton V 0).simplexStar s).faces ↔ t = s := by
  rw [star_skeleton]
  have hs := s.2
  rw [mem_faces_skeleton] at hs
  constructor
  · rintro ⟨ht, h⟩
    have h1 : (t ∪ (s : Finset V)).card = 1 :=
      le_antisymm h (Finset.card_pos.mpr (ht.mono Finset.subset_union_left))
    have h2 : (s : Finset V).card = 1 := le_antisymm hs.2 hs.1.card_pos
    have h3 : t.card = 1 := le_antisymm
      ((Finset.card_le_card Finset.subset_union_left).trans h1.le) ht.card_pos
    have h4 := Finset.eq_of_subset_of_card_le
      (Finset.subset_union_left : t ⊆ t ∪ (s : Finset V)) (by omega)
    have h5 := Finset.eq_of_subset_of_card_le
      (Finset.subset_union_right : (s : Finset V) ⊆ t ∪ s) (by omega)
    exact h4.trans h5.symm
  · rintro rfl
    exact ⟨hs.1, by rw [Finset.union_self]; exact hs.2⟩

/-! ### The link -/

/-- A nonempty set of vertices is a face of the link of `s` exactly when it is disjoint from `s`
and together with `s` spans a simplex of the complex. -/
theorem link_iff_union (K : PreAbstractSimplicialComplex V) (s : K.faces) (t : Finset V) :
    t ∈ (K.simplexLink s).faces ↔ t.Nonempty ∧ Disjoint t (s : Finset V) ∧ t ∪ s ∈ K.faces := by
  change t ∈ (K.simplexStar s).faces ∧ Disjoint t (s : Finset V) ↔ _
  rw [star_iff_union]
  tauto

/-- The link of a simplex `s` of `K` is the complex `K.link s` that
`PreAbstractSimplicialComplex.link` defines for every finite set of vertices. -/
theorem link_eq_link (K : PreAbstractSimplicialComplex V) (s : K.faces) :
    K.simplexLink s = K.link s := by
  ext t
  exact (link_iff_union K s t).trans mem_faces_link.symm

/-- The link is a subcomplex of the star. -/
theorem link_le_star (K : PreAbstractSimplicialComplex V) (s : K.faces) :
    K.simplexLink s ≤ K.simplexStar s :=
  fun _ ht => ht.1

/-- No face of the link of `s` contains a vertex of `s`. -/
theorem link_avoids (K : PreAbstractSimplicialComplex V) (s : K.faces) (t : Finset V) (x : V)
    (hx : x ∈ (s : Finset V)) (ht : t ∈ (K.simplexLink s).faces) : x ∉ t :=
  fun hxt => Finset.disjoint_left.mp ht.2 hxt hx

/-- The simplex is not a face of its own link, while it is a face of its star. -/
theorem simplex_not_in_link (K : PreAbstractSimplicialComplex V) (s : K.faces) :
    (s : Finset V) ∉ (K.simplexLink s).faces := by
  intro h
  obtain ⟨x, hx⟩ := (K.isRelLowerSet_faces s.2).1
  exact link_avoids K s s x hx h hx

/-- The link of `s` is empty exactly when `s` is a maximal simplex. -/
theorem link_eq_bot_iff_maximal (K : PreAbstractSimplicialComplex V) (s : K.faces) :
    K.simplexLink s = ⊥ ↔ ∀ u ∈ K.faces, (s : Finset V) ⊆ u → u = s := by
  constructor
  · intro h u hu hsu
    by_contra hne
    have hlt : (s : Finset V) ⊂ u := lt_of_le_of_ne hsu (Ne.symm hne)
    obtain ⟨x, hxu, hxs⟩ := Finset.exists_of_ssubset hlt
    have hx : ({x} : Finset V) ∈ (K.simplexLink s).faces :=
      (link_iff_union K s {x}).mpr ⟨Finset.singleton_nonempty x,
        Finset.disjoint_singleton_left.mpr hxs,
        (K.isRelLowerSet_faces hu).2
          (Finset.union_subset (Finset.singleton_subset_iff.mpr hxu) hsu)
          ((Finset.singleton_nonempty x).mono Finset.subset_union_left)⟩
    rw [h] at hx
    exact hx
  · intro h
    ext t
    change t ∈ (K.simplexLink s).faces ↔ False
    refine iff_false_intro fun ht => ?_
    obtain ⟨hne, hd, hu⟩ := (link_iff_union K s t).mp ht
    have h1 := h _ hu Finset.subset_union_right
    have h2 : t ⊆ (s : Finset V) := h1 ▸ Finset.subset_union_left
    obtain ⟨x, hx⟩ := hne
    exact Finset.disjoint_left.mp hd hx (h2 hx)

/-- The star of `s` is the join of `s`, with its faces, and the link of `s`: a nonempty set is
a face of the star exactly when it lies in `s` or in the union of `s` with a face of the
link. -/
theorem star_eq_join (K : PreAbstractSimplicialComplex V) (s : K.faces) (t : Finset V) :
    t ∈ (K.simplexStar s).faces ↔
      t.Nonempty ∧ (t ⊆ (s : Finset V) ∨ ∃ b ∈ (K.simplexLink s).faces, t ⊆ s ∪ b) := by
  rw [star_iff_union]
  refine and_congr_right fun ht => ⟨fun h => ?_, ?_⟩
  · by_cases hts : t ⊆ (s : Finset V)
    · exact Or.inl hts
    · refine Or.inr ⟨t \ s, (link_iff_union K s _).mpr ⟨?_, Finset.sdiff_disjoint, ?_⟩, ?_⟩
      · rwa [Finset.sdiff_nonempty]
      · rwa [Finset.sdiff_union_self_eq_union]
      · rw [Finset.union_sdiff_self_eq_union]
        exact Finset.subset_union_right
  · rintro (h | ⟨b, hb, h⟩)
    · rw [Finset.union_eq_right.mpr h]
      exact s.2
    · obtain ⟨-, -, hbs⟩ := (link_iff_union K s b).mp hb
      refine (K.isRelLowerSet_faces hbs).2 ?_ (ht.mono Finset.subset_union_left)
      rw [Finset.union_comm b]
      exact Finset.union_subset h Finset.subset_union_left

/-- In the full simplex the link of `s` is the full simplex on the vertices outside `s`. -/
theorem link_full_simplex (s : (⊤ : PreAbstractSimplicialComplex V).faces) (t : Finset V) :
    t ∈ ((⊤ : PreAbstractSimplicialComplex V).simplexLink s).faces ↔
      t.Nonempty ∧ Disjoint t (s : Finset V) := by
  rw [link_iff_union]
  exact and_congr_right fun ht => and_iff_left (ht.mono Finset.subset_union_left)

/-- In the boundary of the 4-simplex the link of a vertex is the boundary of the opposite
tetrahedron: all sets of one, two or three of the other four vertices.  The opposite
tetrahedron itself is disjoint from the vertex but is not in its star, and so not in the
link. -/
theorem link_vertex_simplex_boundary (v : Fin 5) (t : Finset (Fin 5)) :
    t ∈ ((skeleton (Fin 5) 3).simplexLink ⟨{v}, ⟨Finset.singleton_nonempty v, by simp⟩⟩).faces ↔
      t.Nonempty ∧ v ∉ t ∧ t.card ≤ 3 := by
  rw [link_eq_link]
  change t ∈ ((skeleton (Fin 5) 3).link {v}).faces ↔ _
  rw [mem_faces_link_skeleton, Finset.card_singleton, Finset.disjoint_singleton_right]
  exact and_congr_right fun _ => and_congr_right fun _ => by constructor <;> intro h <;> omega

/-- In the boundary of the 4-simplex the link of the edge `{3, 4}` is the boundary of the
triangle `{0, 1, 2}`. -/
theorem link_edge_simplex_boundary (t : Finset (Fin 5)) :
    t ∈ ((skeleton (Fin 5) 3).simplexLink ⟨{3, 4}, ⟨by decide, by decide⟩⟩).faces ↔
      t = {0} ∨ t = {1} ∨ t = {2} ∨ t = {0, 1} ∨ t = {0, 2} ∨ t = {1, 2} := by
  rw [link_eq_link, mem_faces_link_skeleton]
  revert t
  decide

/-- In the boundary of the 4-simplex the link of the triangle `{2, 3, 4}` consists of the two
vertices `0` and `1`. -/
theorem link_triangle_simplex_boundary (t : Finset (Fin 5)) :
    t ∈ ((skeleton (Fin 5) 3).simplexLink ⟨{2, 3, 4}, ⟨by decide, by decide⟩⟩).faces ↔ t = {0} ∨ t = {1} := by
  rw [link_eq_link, mem_faces_link_skeleton]
  revert t
  decide

/-- In the boundary of the 4-simplex the link of a tetrahedron is empty. -/
theorem link_tetrahedron_simplex_boundary (s : (skeleton (Fin 5) 3).faces)
    (hs : (s : Finset (Fin 5)).card = 4) : (skeleton (Fin 5) 3).simplexLink s = ⊥ := by
  ext t
  change t ∈ ((skeleton (Fin 5) 3).simplexLink s).faces ↔ False
  rw [link_eq_link, mem_faces_link_skeleton, hs]
  refine iff_false_intro fun h => ?_
  have := h.1.card_pos
  omega

/-- In a complex without edges the link of a vertex is empty. -/
theorem link_isolated_vertex (s : (skeleton V 0).faces) : (skeleton V 0).simplexLink s = ⊥ := by
  rw [link_eq_bot_iff_maximal]
  intro u hu hsu
  have h1 := s.2
  rw [mem_faces_skeleton] at hu h1
  exact (Finset.eq_of_subset_of_card_le hsu (by have := h1.1.card_pos; omega)).symm

/-! ### Agreement with the other forms in the library -/

/-- For a simplicial complex in a real vector space the link of a simplex has the faces of
`Geometry.SimplicialComplex.link`, which is defined for every finite set of points. -/
theorem link_faces_eq_link_faces {E : Type*} [AddCommGroup E] [Module ℝ E] [DecidableEq E]
    (K : Geometry.SimplicialComplex ℝ E) (s : K.faces) :
    (K.toPreAbstractSimplicialComplex.simplexLink s).faces = (K.link s).faces := by
  ext t
  rw [link_iff_union]
  constructor
  · rintro ⟨ht, hd, hu⟩
    exact ⟨(K.isRelLowerSet_faces hu).2 Finset.subset_union_left ht, hd.symm,
      by rwa [Finset.union_comm]⟩
  · rintro ⟨ht, hd, hu⟩
    exact ⟨(K.isRelLowerSet_faces ht).1, hd.symm, by rwa [Finset.union_comm]⟩

end PreAbstractSimplicialComplex.StarLinkSanity
