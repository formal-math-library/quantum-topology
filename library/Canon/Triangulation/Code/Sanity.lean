/-
Tests for the word that writes a triangulation.
-/
import Canon.Triangulation.Code
import Canon.Triangulation.Basic.Sanity
import Canon.Complexity.Encoding.Sanity

/-!
# Tests for `TriangulationB.code`

* The lists of `TriangulationB.faceLists` are the increasing vertex lists of the faces,
  in strictly increasing lexicographic order, and they determine the complex.
* The word of a triangulation determines the number of vertices, the complex, and hence the
  triangulated space up to homeomorphism (`code_eq_iff`, `complex_heq_of_code_eq`,
  `nonempty_homeomorph_of_code_eq`); it does not record the homeomorphism (`code_trans`).
* Values: the words of the triangulations with at most two vertices, and of a tetrahedron
  (`code_of_tetrahedron`), which writes the closed unit ball of `ℝ³`
  (`exists_triangulation_closedBall_code`).
* Length: the word is short in terms of the complex (`length_code_le`), and for a triangulation
  in which every simplex lies in a tetrahedron its length is bounded by a polynomial in the number
  of tetrahedra (`length_code_le_of_tetrahedra`).
-/

namespace TriangulationB.CodeSanity

open Computability AbstractSimplicialComplex

section faceLists

variable {n : ℕ}

/-- The increasing list of the values of a set of vertices determines the set. -/
theorem sort_map_val_injective :
    Function.Injective fun s : Finset (Fin n) => s.sort.map Fin.val := by
  intro s t h
  have h' : s.sort = t.sort := List.map_injective_iff.mpr Fin.val_injective h
  have hs := Finset.sort_toFinset s (· ≤ ·)
  rw [h', Finset.sort_toFinset] at hs
  exact hs.symm

/-- The increasing list of a set of vertices is strictly increasing. -/
theorem pairwise_sort_map_val (s : Finset (Fin n)) : (s.sort.map Fin.val).Pairwise (· < ·) := by
  rw [List.pairwise_map]
  exact (Finset.sortedLT_sort s).pairwise

/-- The members of the increasing list of a set of vertices are the values of its elements. -/
theorem mem_sort_map_val {s : Finset (Fin n)} {a : ℕ} :
    a ∈ s.sort.map Fin.val ↔ ∃ i ∈ s, (i : ℕ) = a := by
  simp [List.mem_map]

/-- The increasing list of a set of vertices is the only strictly increasing list with the values
of its elements as members. -/
theorem sort_map_val_eq {s : Finset (Fin n)} {l : List ℕ} (hl : l.Pairwise (· < ·))
    (h : ∀ a, a ∈ l ↔ ∃ i ∈ s, (i : ℕ) = a) : s.sort.map Fin.val = l :=
  (pairwise_sort_map_val s).eq_of_mem_iff hl fun a => by rw [mem_sort_map_val, h]

/-- The lists of `faceLists` are exactly the increasing vertex lists of the members of the
family. -/
theorem mem_faceLists {F : Set (Finset (Fin n))} {l : List ℕ} :
    l ∈ faceLists F ↔ ∃ s ∈ F, s.sort.map Fin.val = l := by
  simp [faceLists]

/-- The lists of `faceLists` follow each other in strictly increasing lexicographic order; in
particular no list is repeated. -/
theorem pairwise_faceLists (F : Set (Finset (Fin n))) : (faceLists F).Pairwise (· < ·) :=
  (Finset.sortedLT_sort _).pairwise

/-- `faceLists` is the only strictly increasing list of lists whose members are the increasing
vertex lists of the members of the family. -/
theorem faceLists_eq {F : Set (Finset (Fin n))} {L : List (List ℕ)}
    (hL : L.Pairwise (· < ·)) (h : ∀ l, l ∈ L ↔ ∃ s ∈ F, s.sort.map Fin.val = l) :
    faceLists F = L :=
  (pairwise_faceLists F).eq_of_mem_iff hL fun l => by rw [mem_faceLists, h]

/-- There are as many lists in `faceLists` as the family has members. -/
theorem length_faceLists (F : Set (Finset (Fin n))) : (faceLists F).length = F.ncard := by
  rw [faceLists, Finset.length_sort, Finset.card_image_of_injective _ sort_map_val_injective,
    Set.ncard_eq_toFinset_card F (Set.toFinite _)]

/-- The list of face lists determines the family. -/
theorem faceLists_injective :
    Function.Injective (faceLists : Set (Finset (Fin n)) → List (List ℕ)) := by
  intro F F' h
  have key : ∀ F F' : Set (Finset (Fin n)), faceLists F = faceLists F' → F ⊆ F' := by
    intro F F' h s hs
    have : s.sort.map Fin.val ∈ faceLists F' := h ▸ mem_faceLists.mpr ⟨s, hs, rfl⟩
    obtain ⟨t, ht, hts⟩ := mem_faceLists.mp this
    rwa [← sort_map_val_injective hts]
  exact Set.Subset.antisymm (key F F' h) (key F' F h.symm)

/-- The list of face lists determines a complex. -/
theorem eq_of_faceLists_eq {K K' : AbstractSimplicialComplex (Fin n)}
    (h : faceLists K.faces = faceLists K'.faces) : K = K' :=
  AbstractSimplicialComplex.ext (faceLists_injective h)

end faceLists

section code

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Writing every list after its length loses nothing: the lists can be read back. -/
theorem flatMap_length_cons_injective :
    Function.Injective fun L : List (List ℕ) => L.flatMap fun l => l.length :: l := by
  intro L
  induction L with
  | nil =>
    intro L' h
    cases L' with
    | nil => rfl
    | cons l' L' => simp at h
  | cons l L ih =>
    intro L' h
    cases L' with
    | nil => simp at h
    | cons l' L' =>
      simp only [List.flatMap_cons, List.cons_append, List.cons.injEq] at h
      obtain ⟨hlen, happ⟩ := h
      obtain ⟨h1, h2⟩ := List.append_inj happ hlen
      rw [h1, ih h2]

/-- Two triangulations, possibly of different spaces, are written by the same word exactly when
they have the same number of vertices and the same list of face lists. -/
theorem code_eq_iff {T : TriangulationB X} {T' : TriangulationB Y} :
    T.code = T'.code ↔
      T.numVertices = T'.numVertices ∧ faceLists T.faces = faceLists T'.faces := by
  constructor
  · intro h
    have h1 : T.codeList = T'.codeList := Complexity.natListCode_injective h
    simp only [codeList, List.cons.injEq] at h1
    exact ⟨h1.1, flatMap_length_cons_injective h1.2⟩
  · rintro ⟨h1, h2⟩
    simp only [code, codeList, h1, h2]

/-- The word of a triangulation determines its number of vertices. -/
theorem numVertices_eq_of_code_eq {T : TriangulationB X} {T' : TriangulationB Y}
    (h : T.code = T'.code) : T.numVertices = T'.numVertices :=
  (code_eq_iff.mp h).1

/-- The word of a triangulation determines its simplicial complex. -/
theorem complex_heq_of_code_eq {T : TriangulationB X} {T' : TriangulationB Y}
    (h : T.code = T'.code) : HEq T.complex T'.complex := by
  obtain ⟨n, K, e, rfl⟩ := TriangulationSanity.exists_eq_ofHomeomorph T
  obtain ⟨n', K', e', rfl⟩ := TriangulationSanity.exists_eq_ofHomeomorph T'
  obtain ⟨hn, hK⟩ := code_eq_iff.mp h
  dsimp only at hn hK
  subst hn
  exact heq_of_eq (eq_of_faceLists_eq hK)

/-- The word of a triangulation determines its faces as sets of natural numbers: two
triangulations with the same word have the same faces. -/
theorem exists_face_iff_of_code_eq {T : TriangulationB X} {T' : TriangulationB Y}
    (h : T.code = T'.code) (s : Finset ℕ) :
    (∃ t ∈ T.faces, t.map Fin.valEmbedding = s) ↔
      ∃ t ∈ T'.faces, t.map Fin.valEmbedding = s := by
  obtain ⟨n, K, e, rfl⟩ := TriangulationSanity.exists_eq_ofHomeomorph T
  obtain ⟨n', K', e', rfl⟩ := TriangulationSanity.exists_eq_ofHomeomorph T'
  obtain ⟨hn, hK⟩ := code_eq_iff.mp h
  dsimp only at hn hK
  subst hn
  obtain rfl := eq_of_faceLists_eq hK
  exact Iff.rfl

/-- The word of a triangulation determines the triangulated space up to homeomorphism. -/
theorem nonempty_homeomorph_of_code_eq {T : TriangulationB X} {T' : TriangulationB Y}
    (h : T.code = T'.code) : Nonempty (X ≃ₜ Y) := by
  obtain ⟨n, K, e, rfl⟩ := TriangulationSanity.exists_eq_ofHomeomorph T
  obtain ⟨n', K', e', rfl⟩ := TriangulationSanity.exists_eq_ofHomeomorph T'
  obtain ⟨hn, hK⟩ := code_eq_iff.mp h
  dsimp only at hn hK
  subst hn
  obtain rfl := eq_of_faceLists_eq hK
  exact ⟨e.symm.trans e'⟩

/-- The word records the complex only: carrying a triangulation to another space by a
homeomorphism does not change the word. -/
theorem code_trans (T : TriangulationB X) (e : X ≃ₜ Y) :
    (TriangulationB.ofHomeomorph T.complex (T.toHomeomorph.trans e)).code = T.code :=
  rfl

/-- The word of a triangulation is never empty: it begins with the numeral of the number of
vertices. -/
theorem code_ne_nil (T : TriangulationB X) : T.code ≠ [] := by
  simp [code, codeList, Complexity.natListCode]

end code

section values

variable {n : ℕ}

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Every face of a complex is a non-empty set of vertices. -/
theorem nonempty_of_mem_faces {K : AbstractSimplicialComplex (Fin n)} {s : Finset (Fin n)}
    (hs : s ∈ K.faces) : s.Nonempty :=
  (K.isRelLowerSet_faces hs).1

/-- The triangulation without vertices, of the empty space, is written `0,`. -/
theorem code_of_numVertices_eq_zero (T : TriangulationB X) (h : T.numVertices = 0) :
    T.code = [Γ'.bit false, Γ'.comma] := by
  obtain ⟨n, K, e, rfl⟩ := TriangulationSanity.exists_eq_ofHomeomorph T
  dsimp only at h
  subst h
  have hK : faceLists K.faces = [] := faceLists_eq List.Pairwise.nil fun l => by
    simp only [List.not_mem_nil, false_iff, not_exists, not_and]
    intro s hs
    obtain ⟨i, -⟩ := nonempty_of_mem_faces hs
    exact i.elim0
  rw [code, codeList, hK]
  change Complexity.natListCode [0] = _
  decide

/-- A triangulation with one vertex, hence of a one-point space, is written `1,1,0,`: one
vertex, and one face with the one vertex `0`. -/
theorem code_of_numVertices_eq_one (T : TriangulationB X) (h : T.numVertices = 1) :
    T.code = [Γ'.bit true, Γ'.comma, Γ'.bit true, Γ'.comma, Γ'.bit false, Γ'.comma] := by
  obtain ⟨n, K, e, rfl⟩ := TriangulationSanity.exists_eq_ofHomeomorph T
  dsimp only at h
  subst h
  have hK : faceLists K.faces = [[0]] := faceLists_eq (List.pairwise_singleton _ _) fun l => by
    constructor
    · intro hl
      refine ⟨{0}, K.singleton_mem 0, ?_⟩
      rw [List.mem_singleton.mp hl, Finset.sort_singleton]
      rfl
    · rintro ⟨s, hs, rfl⟩
      have : s = {0} := (nonempty_of_mem_faces hs).eq_univ
      rw [this, Finset.sort_singleton]
      simp
  rw [code, codeList, hK]
  change Complexity.natListCode [1, 1, 0] = _
  decide

/-- The non-empty sets of vertices of a complex with two vertices. -/
theorem eq_or_eq_or_eq_of_nonempty (s : Finset (Fin 2)) (hs : s.Nonempty) :
    s = {0} ∨ s = {1} ∨ s = {0, 1} := by
  revert s
  decide

/-- The increasing list of the edge with vertices `0` and `1`. -/
theorem sort_map_val_pair : (({0, 1} : Finset (Fin 2)).sort).map Fin.val = [0, 1] := by
  rw [Finset.sort_insert] <;> simp

/-- A triangulation with two vertices joined by an edge, a triangulation of a segment, is written
`10,1,0,10,0,1,1,1,`: two vertices; the face `0`; the face `0, 1`; the face `1`. -/
theorem code_of_numVertices_eq_two_of_edge (T : TriangulationB X) (h : T.numVertices = 2)
    (he : ∃ s ∈ T.faces, s.card = 2) :
    T.code = [Γ'.bit true, Γ'.bit false, Γ'.comma, Γ'.bit true, Γ'.comma, Γ'.bit false, Γ'.comma,
      Γ'.bit true, Γ'.bit false, Γ'.comma, Γ'.bit false, Γ'.comma, Γ'.bit true, Γ'.comma,
      Γ'.bit true, Γ'.comma, Γ'.bit true, Γ'.comma] := by
  obtain ⟨n, K, e, rfl⟩ := TriangulationSanity.exists_eq_ofHomeomorph T
  dsimp only at h he
  subst h
  have h01 : ({0, 1} : Finset (Fin 2)) ∈ K.faces := by
    obtain ⟨s, hs, hc⟩ := he
    have : s = {0, 1} := by
      rcases eq_or_eq_or_eq_of_nonempty s (nonempty_of_mem_faces hs) with rfl | rfl | rfl
      · simp at hc
      · simp at hc
      · rfl
    exact this ▸ hs
  have hK : faceLists K.faces = [[0], [0, 1], [1]] := faceLists_eq (by decide) fun l => by
    constructor
    · intro hl
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl | rfl
      · exact ⟨{0}, K.singleton_mem 0, by rw [Finset.sort_singleton]; rfl⟩
      · exact ⟨{0, 1}, h01, sort_map_val_pair⟩
      · exact ⟨{1}, K.singleton_mem 1, by rw [Finset.sort_singleton]; rfl⟩
    · rintro ⟨s, hs, rfl⟩
      rcases eq_or_eq_or_eq_of_nonempty s (nonempty_of_mem_faces hs) with rfl | rfl | rfl
      · rw [Finset.sort_singleton]; simp
      · rw [Finset.sort_singleton]; simp
      · rw [sort_map_val_pair]; simp
  rw [code, codeList, hK]
  change Complexity.natListCode [2, 1, 0, 2, 0, 1, 1, 1] = _
  decide

/-- A triangulation with two vertices and no edge, a triangulation of a two-point space, is
written `10,1,0,1,1,`: two vertices; the face `0`; the face `1`. -/
theorem code_of_numVertices_eq_two_of_no_edge (T : TriangulationB X) (h : T.numVertices = 2)
    (he : ∀ s ∈ T.faces, s.card = 1) :
    T.code = [Γ'.bit true, Γ'.bit false, Γ'.comma, Γ'.bit true, Γ'.comma, Γ'.bit false, Γ'.comma,
      Γ'.bit true, Γ'.comma, Γ'.bit true, Γ'.comma] := by
  obtain ⟨n, K, e, rfl⟩ := TriangulationSanity.exists_eq_ofHomeomorph T
  dsimp only at h he
  subst h
  have hK : faceLists K.faces = [[0], [1]] := faceLists_eq (by decide) fun l => by
    constructor
    · intro hl
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl
      · exact ⟨{0}, K.singleton_mem 0, by rw [Finset.sort_singleton]; rfl⟩
      · exact ⟨{1}, K.singleton_mem 1, by rw [Finset.sort_singleton]; rfl⟩
    · rintro ⟨s, hs, rfl⟩
      rcases eq_or_eq_or_eq_of_nonempty s (nonempty_of_mem_faces hs) with rfl | rfl | rfl
      · rw [Finset.sort_singleton]; simp
      · rw [Finset.sort_singleton]; simp
      · exact absurd (he _ hs) (by decide)
  rw [code, codeList, hK]
  change Complexity.natListCode [2, 1, 0, 1, 1] = _
  decide

end values

section tetrahedron

variable {n : ℕ}

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- The face lists of the full complex on `n` vertices are the non-empty sublists of
`0, …, n - 1`. -/
theorem mem_faceLists_top {l : List ℕ} :
    l ∈ faceLists (⊤ : AbstractSimplicialComplex (Fin n)).faces ↔ l ≠ [] ∧ l.Sublist (List.range n) := by
  have hr : (List.range n).Pairwise (· < ·) := List.pairwise_lt_range
  rw [mem_faceLists]
  constructor
  · rintro ⟨s, hs, rfl⟩
    have hne : s.Nonempty := hs
    refine ⟨?_, ?_⟩
    · obtain ⟨i, hi⟩ := hne
      intro h
      have : (i : ℕ) ∈ s.sort.map Fin.val := mem_sort_map_val.mpr ⟨i, hi, rfl⟩
      rw [h] at this
      simp at this
    · refine List.sublist_of_subperm_of_pairwise
        ((pairwise_sort_map_val s).nodup.subperm ?_) (pairwise_sort_map_val s) hr
      intro a ha
      obtain ⟨i, -, rfl⟩ := mem_sort_map_val.mp ha
      exact List.mem_range.mpr i.2
  · rintro ⟨hne, hsub⟩
    have hl : l.Pairwise (· < ·) := hr.sublist hsub
    refine ⟨Finset.univ.filter fun i : Fin n => (i : ℕ) ∈ l, ?_, sort_map_val_eq hl fun a => ?_⟩
    · obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil l hne
      have han : a < n := List.mem_range.mp (hsub.subset ha)
      exact ⟨⟨a, han⟩, by simpa using ha⟩
    · constructor
      · intro ha
        have han : a < n := List.mem_range.mp (hsub.subset ha)
        exact ⟨⟨a, han⟩, by simpa using ha, rfl⟩
      · rintro ⟨i, hi, rfl⟩
        simpa using hi

/-- The fifteen face lists of a tetrahedron, in lexicographic order. -/
theorem faceLists_top_four :
    faceLists (⊤ : AbstractSimplicialComplex (Fin 4)).faces =
      [[0], [0, 1], [0, 1, 2], [0, 1, 2, 3], [0, 1, 3], [0, 2], [0, 2, 3], [0, 3], [1], [1, 2],
        [1, 2, 3], [1, 3], [2], [2, 3], [3]] := by
  have h1 : ∀ l ∈ (List.range 4).sublists, l ≠ [] → l ∈
      ([[0], [0, 1], [0, 1, 2], [0, 1, 2, 3], [0, 1, 3], [0, 2], [0, 2, 3], [0, 3], [1], [1, 2],
        [1, 2, 3], [1, 3], [2], [2, 3], [3]] : List (List ℕ)) := by decide
  have h2 : ∀ l ∈ ([[0], [0, 1], [0, 1, 2], [0, 1, 2, 3], [0, 1, 3], [0, 2], [0, 2, 3], [0, 3],
      [1], [1, 2], [1, 2, 3], [1, 3], [2], [2, 3], [3]] : List (List ℕ)),
      l ≠ [] ∧ l ∈ (List.range 4).sublists := by decide
  refine (pairwise_faceLists _).eq_of_mem_iff (by decide) fun l => ?_
  rw [mem_faceLists_top, ← List.mem_sublists]
  exact ⟨fun h => h1 l h.2 h.1, h2 l⟩

/-- A triangulation by one tetrahedron with all its faces is written as the word of the list
`4; 1, 0; 2, 0, 1; 3, 0, 1, 2; 4, 0, 1, 2, 3; …; 1, 3`: four vertices, then the fifteen faces,
each as its number of vertices followed by its vertices. -/
theorem code_of_tetrahedron (T : TriangulationB X) (h : T.numVertices = 4)
    (hT : ∀ s : Finset (Fin T.numVertices), s.Nonempty → s ∈ T.faces) :
    T.code = Complexity.natListCode [4, 1, 0, 2, 0, 1, 3, 0, 1, 2, 4, 0, 1, 2, 3, 3, 0, 1, 3,
      2, 0, 2, 3, 0, 2, 3, 2, 0, 3, 1, 1, 2, 1, 2, 3, 1, 2, 3, 2, 1, 3, 1, 2, 2, 2, 3, 1, 3] := by
  obtain ⟨n, K, e, rfl⟩ := TriangulationSanity.exists_eq_ofHomeomorph T
  dsimp only at h hT
  subst h
  have hK : K = ⊤ := by
    refine AbstractSimplicialComplex.ext (Set.Subset.antisymm (fun s hs => ?_) fun s hs => hT s hs)
    exact (K.isRelLowerSet_faces hs).1
  subst hK
  rw [code, codeList, faceLists_top_four]
  rfl

/-- The closed unit ball of `ℝ³`, triangulated by one tetrahedron, is written by the word of
`code_of_tetrahedron`. -/
theorem exists_triangulation_closedBall_code :
    ∃ T : TriangulationB (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1),
      T.code = Complexity.natListCode [4, 1, 0, 2, 0, 1, 3, 0, 1, 2, 4, 0, 1, 2, 3, 3, 0, 1, 3,
        2, 0, 2, 3, 0, 2, 3, 2, 0, 3, 1, 1, 2, 1, 2, 3, 1, 2, 3, 2, 1, 3, 1, 2, 2, 2, 3, 1, 3] := by
  obtain ⟨e⟩ := SimplexBall.nonempty_homeomorph_closedBall 3
  exact ⟨.ofHomeomorph (n := 4) ⊤
    ((Homeomorph.setCongr TriangulationSanity.realization_top).trans e),
    code_of_tetrahedron _ rfl fun s hs => hs⟩

end tetrahedron

section length

variable {n : ℕ}

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- A face list has as many entries as the face has vertices, at most `n`, and each entry is
smaller than `n`. -/
theorem length_le_and_lt_of_mem_faceLists {F : Set (Finset (Fin n))} {l : List ℕ}
    (hl : l ∈ faceLists F) :
    (∃ s ∈ F, l.length = s.card) ∧ l.length ≤ n ∧ ∀ a ∈ l, a < n := by
  obtain ⟨s, hs, rfl⟩ := mem_faceLists.mp hl
  have hlen : (s.sort.map Fin.val).length = s.card := by rw [List.length_map, Finset.length_sort]
  refine ⟨⟨s, hs, hlen⟩, ?_, ?_⟩
  · rw [hlen]
    simpa using s.card_le_univ
  · intro a ha
    obtain ⟨i, -, rfl⟩ := mem_sort_map_val.mp ha
    exact i.2

/-- The list of numbers of a triangulation has one entry for the number of vertices and, for each
face, one entry more than the face has vertices. -/
theorem length_codeList (T : TriangulationB X) :
    T.codeList.length = 1 + ((faceLists T.faces).map fun l => l.length + 1).sum := by
  simp [codeList, List.length_flatMap, add_comm]

/-- No number in the list of a triangulation exceeds the number of vertices. -/
theorem le_numVertices_of_mem_codeList (T : TriangulationB X) {a : ℕ} (ha : a ∈ T.codeList) :
    a ≤ T.numVertices := by
  rw [codeList, List.mem_cons, List.mem_flatMap] at ha
  rcases ha with rfl | ⟨l, hl, ha⟩
  · exact le_rfl
  · obtain ⟨-, h1, h2⟩ := length_le_and_lt_of_mem_faceLists hl
    rcases List.mem_cons.mp ha with rfl | ha
    · exact h1
    · exact (h2 a ha).le

/-- The word of a list of numbers, none larger than `N`, has at most `⌊log₂ N⌋ + 2` symbols for
each number. -/
theorem length_natListCode_le {l : List ℕ} {N : ℕ} (h : ∀ a ∈ l, a ≤ N) :
    (Complexity.natListCode l).length ≤ l.length * (Nat.log 2 N + 2) := by
  rw [Complexity.length_natListCode]
  have := List.sum_le_card_nsmul (l.map fun a => Nat.log 2 a + 2) (Nat.log 2 N + 2) (by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
    exact Nat.add_le_add_right (Nat.log_mono_right (h a ha)) 2)
  simpa using this

/-- The word of a triangulation with `n` vertices and `f` faces has at most
`(1 + f (n + 1)) (⌊log₂ n⌋ + 2)` symbols: it is short in terms of the complex. -/
theorem length_code_le (T : TriangulationB X) :
    T.code.length ≤
      (1 + T.faces.ncard * (T.numVertices + 1)) * (Nat.log 2 T.numVertices + 2) := by
  refine (length_natListCode_le fun a ha => le_numVertices_of_mem_codeList T ha).trans
    (Nat.mul_le_mul_right _ ?_)
  rw [length_codeList, ← length_faceLists]
  refine Nat.add_le_add_left ?_ 1
  have := List.sum_le_card_nsmul ((faceLists T.faces).map fun l => l.length + 1)
    (T.numVertices + 1) (by
      intro x hx
      obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hx
      exact Nat.add_le_add_right (length_le_and_lt_of_mem_faceLists hl).2.1 1)
  simpa using this

/-- For a triangulation in which every simplex is a face of a tetrahedron, as in a triangulation
of a `3`-manifold, the word has at most `(1 + 75 t) (⌊log₂ (4 t)⌋ + 2)` symbols, where `t` is the
number of tetrahedra: the length of the word is bounded by a polynomial in the number of
tetrahedra, the usual measure of the size of a triangulation. -/
theorem length_code_le_of_tetrahedra (T : TriangulationB X)
    (hT : ∀ s ∈ T.faces, ∃ t ∈ T.faces, t.card = 4 ∧ s ⊆ t) :
    T.code.length ≤ (1 + 75 * {s | s ∈ T.faces ∧ s.card = 4}.ncard) *
      (Nat.log 2 (4 * {s | s ∈ T.faces ∧ s.card = 4}.ncard) + 2) := by
  obtain ⟨n, K, e, rfl⟩ := TriangulationSanity.exists_eq_ofHomeomorph T
  dsimp only at hT ⊢
  classical
  set 𝒯 : Finset (Finset (Fin n)) := (Set.toFinite {s | s ∈ K.faces ∧ s.card = 4}).toFinset
    with h𝒯
  have ht : {s | s ∈ K.faces ∧ s.card = 4}.ncard = 𝒯.card :=
    Set.ncard_eq_toFinset_card _ (Set.toFinite _)
  have hmem : ∀ τ, τ ∈ 𝒯 ↔ τ ∈ K.faces ∧ τ.card = 4 := fun τ => by simp [h𝒯]
  rw [ht]
  -- the number of vertices
  have hn : n ≤ 4 * 𝒯.card := by
    have hsub : (Finset.univ : Finset (Fin n)) ⊆ 𝒯.biUnion id := by
      intro i _
      obtain ⟨τ, hτ, hc, hi⟩ := hT {i} (K.singleton_mem i)
      exact Finset.mem_biUnion.mpr ⟨τ, (hmem τ).mpr ⟨hτ, hc⟩, hi (Finset.mem_singleton_self i)⟩
    calc n = (Finset.univ : Finset (Fin n)).card := by simp
      _ ≤ (𝒯.biUnion id).card := Finset.card_le_card hsub
      _ ≤ ∑ τ ∈ 𝒯, (id τ).card := Finset.card_biUnion_le
      _ = ∑ τ ∈ 𝒯, 4 := Finset.sum_congr rfl fun τ hτ => ((hmem τ).mp hτ).2
      _ = 4 * 𝒯.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  -- the number of faces
  have hf : K.faces.ncard ≤ 15 * 𝒯.card := by
    rw [Set.ncard_eq_toFinset_card K.faces (Set.toFinite _)]
    have hsub : (Set.toFinite K.faces).toFinset ⊆ 𝒯.biUnion fun τ => τ.powerset.erase ∅ := by
      intro s hs
      rw [Set.Finite.mem_toFinset] at hs
      obtain ⟨τ, hτ, hc, hi⟩ := hT s hs
      refine Finset.mem_biUnion.mpr ⟨τ, (hmem τ).mpr ⟨hτ, hc⟩, ?_⟩
      rw [Finset.mem_erase, Finset.mem_powerset]
      exact ⟨(K.isRelLowerSet_faces hs).1.ne_empty, hi⟩
    calc (Set.toFinite K.faces).toFinset.card
        ≤ (𝒯.biUnion fun τ => τ.powerset.erase ∅).card := Finset.card_le_card hsub
      _ ≤ ∑ τ ∈ 𝒯, (τ.powerset.erase ∅).card := Finset.card_biUnion_le
      _ = ∑ τ ∈ 𝒯, 15 := Finset.sum_congr rfl fun τ hτ => by
          rw [Finset.card_erase_of_mem (Finset.empty_mem_powerset τ), Finset.card_powerset,
            ((hmem τ).mp hτ).2]
          norm_num
      _ = 15 * 𝒯.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  -- every face list has at most four entries
  have h4 : ∀ l ∈ faceLists K.faces, l.length ≤ 4 := by
    intro l hl
    obtain ⟨⟨s, hs, hls⟩, -⟩ := length_le_and_lt_of_mem_faceLists hl
    obtain ⟨τ, -, hc, hi⟩ := hT s hs
    rw [hls, ← hc]
    exact Finset.card_le_card hi
  have hlen : (TriangulationB.ofHomeomorph K e).codeList.length ≤ 1 + 75 * 𝒯.card := by
    rw [length_codeList]
    refine Nat.add_le_add_left ?_ 1
    have := List.sum_le_card_nsmul ((faceLists K.faces).map fun l => l.length + 1) 5 (by
      intro x hx
      obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hx
      exact Nat.add_le_add_right (h4 l hl) 1)
    rw [List.length_map, length_faceLists, smul_eq_mul] at this
    calc _ ≤ K.faces.ncard * 5 := this
      _ ≤ 15 * 𝒯.card * 5 := Nat.mul_le_mul_right 5 hf
      _ = 75 * 𝒯.card := by ring
  calc (TriangulationB.ofHomeomorph K e).code.length
      ≤ (TriangulationB.ofHomeomorph K e).codeList.length * (Nat.log 2 (4 * 𝒯.card) + 2) :=
        length_natListCode_le fun a ha =>
          (le_numVertices_of_mem_codeList (TriangulationB.ofHomeomorph K e) ha).trans hn
    _ ≤ (1 + 75 * 𝒯.card) * (Nat.log 2 (4 * 𝒯.card) + 2) := Nat.mul_le_mul_right _ hlen

end length

end TriangulationB.CodeSanity
