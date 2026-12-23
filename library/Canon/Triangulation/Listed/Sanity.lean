/-
Tests for triangulations written as lists of simplices.
-/
import Canon.Triangulation.Listed
import Canon.Manifold3.SphereRecognition
import Canon.Lemmas.NormalSurface.Tetrahedron

/-!
# Tests for `TriangulationB.IsListedBy`

* Link: a space with a triangulation written by `c` is homeomorphic to the realisation
  `Manifold3.tetrahedraSpace c`, and every `c` writes a triangulation of this realisation.
* The list determines the vertices and the simplices.
* Example: the tetrahedron is written by one list of four labels, in any order, with repetitions,
  with faces added, and after shifting the labels.
* Non-examples: the same tetrahedron is not written by the list of its facets, by a triangle, by a
  list using a label out of range, or by a list with a fifth vertex.
-/

namespace TriangulationB.ListedSanity

open AbstractSimplicialComplex

/-- Extending coordinates by zero along an increasing labelling identifies the realisation of a
complex with the space of the list that writes it. -/
theorem nonempty_realization_homeomorph {N : ℕ} {c : ℕ × List (List ℕ)} {ι : Fin N → ℕ}
    {F : Set (Finset (Fin N))} (hι : StrictMono ι) (hle : ∀ v, ι v ≤ c.1)
    (hcover : ∀ l ∈ c.2, ∀ a ∈ l, a ≤ c.1 → ∃ v, ι v = a)
    (hF : ∀ s : Finset (Fin N), s ∈ F ↔ s.Nonempty ∧ ∃ l ∈ c.2, s.image ι ⊆ l.toFinset) :
    Nonempty (↥(⋃ s ∈ F, closedFace s) ≃ₜ Manifold3.tetrahedraSpace c) := by
  classical
  let j : Fin N → Fin (c.1 + 1) := fun v => ⟨ι v, Nat.lt_succ_of_le (hle v)⟩
  have hj : Function.Injective j := fun a b h => hι.injective (congrArg Fin.val h)
  have hsum : ∀ x : Fin N → ℝ, ∑ i, Function.extend j x 0 i = ∑ v, x v := fun x => by
    refine (Fintype.sum_of_injective j hj _ _ (fun i hi => ?_) fun v =>
      (hj.extend_apply _ _ v).symm).symm
    rw [Function.extend_apply' _ _ _ fun ⟨a, ha⟩ => hi ⟨a, ha⟩]
    rfl
  have hext : ∀ y : Fin (c.1 + 1) → ℝ, y ∈ Manifold3.tetrahedraSpace c →
      Function.extend j (y ∘ j) 0 = y := fun y hy => by
    funext i
    by_cases h : ∃ a, j a = i
    · obtain ⟨a, rfl⟩ := h
      exact hj.extend_apply _ _ a
    · rw [Function.extend_apply' _ _ _ h]
      simp only [Manifold3.tetrahedraSpace, Set.mem_iUnion] at hy
      obtain ⟨l, hl, -, hy⟩ := hy
      refine (hy i fun hil => h ?_).symm
      obtain ⟨v, hv⟩ := hcover l hl i (Finset.mem_filter.1 hil).2 (Nat.le_of_lt_succ i.2)
      exact ⟨v, Fin.ext hv⟩
  have hto : ∀ x : Fin N → ℝ, x ∈ (⋃ s ∈ F, closedFace s) →
      Function.extend j x 0 ∈ Manifold3.tetrahedraSpace c := fun x hx => by
    simp only [Set.mem_iUnion] at hx
    obtain ⟨s, hs, ⟨hnn, h1⟩, hzero⟩ := hx
    obtain ⟨-, l, hl, hsl⟩ := (hF s).1 hs
    simp only [Manifold3.tetrahedraSpace, Set.mem_iUnion]
    refine ⟨l, hl, ⟨fun i => ?_, (hsum x).trans h1⟩, fun i hi => ?_⟩
    · by_cases h : ∃ a, j a = i
      · obtain ⟨a, rfl⟩ := h
        exact (hj.extend_apply _ _ a).symm ▸ hnn a
      · rw [Function.extend_apply' _ _ _ h]
        rfl
    · by_cases h : ∃ a, j a = i
      · obtain ⟨a, rfl⟩ := h
        rw [hj.extend_apply]
        refine hzero a fun ha => hi (Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩)
        exact List.mem_toFinset.1 (hsl (Finset.mem_image_of_mem ι ha))
      · rw [Function.extend_apply' _ _ _ h]
        rfl
  have hback : ∀ y : Fin (c.1 + 1) → ℝ, y ∈ Manifold3.tetrahedraSpace c →
      y ∘ j ∈ (⋃ s ∈ F, closedFace s) := fun y hy => by
    have hy1 := hy
    simp only [Manifold3.tetrahedraSpace, Set.mem_iUnion] at hy1
    obtain ⟨l, hl, ⟨hnn, h1⟩, hzero⟩ := hy1
    have hs : ∀ v : Fin N, v ∉ Finset.univ.filter (fun v => ι v ∈ l) → y (j v) = 0 := fun v hv =>
      hzero (j v) fun h => hv (Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 h).2⟩)
    have hone : ∑ v, y (j v) = 1 := by
      rw [← h1, ← hext y hy, hsum, hext y hy]
      rfl
    simp only [Set.mem_iUnion]
    refine ⟨Finset.univ.filter fun v => ι v ∈ l, (hF _).2 ⟨?_, l, hl, ?_⟩,
      ⟨fun v => hnn _, hone⟩, hs⟩
    · by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      have : ∑ v, y (j v) = 0 := Finset.sum_eq_zero fun v _ => hs v (by simp [h])
      rw [hone] at this
      exact one_ne_zero this
    · intro a ha
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 ha
      exact List.mem_toFinset.2 (Finset.mem_filter.1 hv).2
  exact ⟨{
    toFun := fun x => ⟨Function.extend j x.1 0, hto _ x.2⟩
    invFun := fun y => ⟨y.1 ∘ j, hback _ y.2⟩
    left_inv := fun x => Subtype.ext (funext fun v => hj.extend_apply _ _ v)
    right_inv := fun y => Subtype.ext (hext _ y.2)
    continuous_toFun := Continuous.subtype_mk (continuous_pi fun i => by
      by_cases h : ∃ a, j a = i
      · obtain ⟨a, rfl⟩ := h
        simp only [hj.extend_apply]
        exact (continuous_apply a).comp continuous_subtype_val
      · simp only [Function.extend_apply' _ _ _ h]
        exact continuous_const) _
    continuous_invFun := Continuous.subtype_mk
      ((continuous_pi fun v : Fin N => continuous_apply (j v)).comp continuous_subtype_val) _ }⟩

variable {X : Type*} [TopologicalSpace X]

/-- A space with a triangulation written by `c` is homeomorphic to the realisation of `c`. -/
theorem nonempty_homeomorph_tetrahedraSpace {T : TriangulationB X} {c : ℕ × List (List ℕ)}
    (h : T.IsListedBy c) : Nonempty (X ≃ₜ Manifold3.tetrahedraSpace c) := by
  obtain ⟨ι, hι, hle, hcover, hF⟩ := h
  obtain ⟨e⟩ := nonempty_realization_homeomorph hι hle hcover hF
  exact ⟨T.toHomeomorph.symm.trans e⟩

/-- Every pair of a number and a list writes a triangulation of its realisation. -/
theorem exists_isListedBy (c : ℕ × List (List ℕ)) :
    ∃ T : TriangulationB (Manifold3.tetrahedraSpace c), T.IsListedBy c := by
  classical
  let V : Finset ℕ := (Finset.range (c.1 + 1)).filter fun a => ∃ l ∈ c.2, a ∈ l
  let ι : Fin V.card → ℕ := fun v => V.orderEmbOfFin rfl v
  have hι : StrictMono ι := (V.orderEmbOfFin rfl).strictMono
  have hmem : ∀ v, ι v ∈ V := fun v => Finset.orderEmbOfFin_mem V rfl v
  have hle : ∀ v, ι v ≤ c.1 := fun v =>
    Nat.le_of_lt_succ (Finset.mem_range.1 (Finset.mem_filter.1 (hmem v)).1)
  have hcover : ∀ l ∈ c.2, ∀ a ∈ l, a ≤ c.1 → ∃ v, ι v = a := fun l hl a ha hac => by
    have hV : a ∈ (V : Set ℕ) :=
      Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.lt_succ_of_le hac), l, hl, ha⟩
    rw [← Finset.range_orderEmbOfFin V rfl] at hV
    exact hV
  obtain ⟨e⟩ := nonempty_realization_homeomorph
    (F := {s | s.Nonempty ∧ ∃ l ∈ c.2, s.image ι ⊆ l.toFinset}) hι hle hcover fun _ => Iff.rfl
  exact ⟨{
    numVertices := V.card
    faces := {s | s.Nonempty ∧ ∃ l ∈ c.2, s.image ι ⊆ l.toFinset}
    nonempty_of_mem := fun _ hs => hs.1
    down_closed := fun _ ⟨_, l, hl, hsl⟩ _ hts ht =>
      ⟨ht, l, hl, (Finset.image_subset_image hts).trans hsl⟩
    singleton_mem := fun v => by
      obtain ⟨l, hl, hv⟩ := (Finset.mem_filter.1 (hmem v)).2
      exact ⟨Finset.singleton_nonempty v, l, hl, by simpa using hv⟩
    toHomeomorph := e }, ι, hι, hle, hcover, fun _ => Iff.rfl⟩

/-- The labels of the vertices are the labels up to `c.1` that occur in the list. -/
theorem range_eq {T : TriangulationB X} {c : ℕ × List (List ℕ)} {ι : Fin T.numVertices → ℕ}
    (h : T.IsListedVia c ι) : Set.range ι = {a | a ≤ c.1 ∧ ∃ l ∈ c.2, a ∈ l} := by
  obtain ⟨hι, hle, hcover, hF⟩ := h
  ext a
  refine ⟨?_, fun ⟨hac, l, hl, ha⟩ => hcover l hl a ha hac⟩
  rintro ⟨v, rfl⟩
  obtain ⟨-, l, hl, hv⟩ := (hF {v}).1 (T.singleton_mem v)
  exact ⟨hle v, l, hl, by simpa using hv⟩

/-- The list determines the number of vertices and the simplices, also those that it leaves out
as faces of others. -/
theorem eq_of_isListedBy {Y : Type*} [TopologicalSpace Y] {T : TriangulationB X}
    {U : TriangulationB Y} {c : ℕ × List (List ℕ)} (hT : T.IsListedBy c) (hU : U.IsListedBy c) :
    T.numVertices = U.numVertices ∧ HEq T.faces U.faces := by
  obtain ⟨nT, FT, _, _, _, eT⟩ := T
  obtain ⟨nU, FU, _, _, _, eU⟩ := U
  obtain ⟨ι, hι⟩ := hT
  obtain ⟨κ, hκ⟩ := hU
  have hr : Set.range ι = Set.range κ := (range_eq hι).trans (range_eq hκ).symm
  have hn : nT = nU := by
    have h := congrArg Set.ncard hr
    rw [Set.ncard_range_of_injective hι.1.injective,
      Set.ncard_range_of_injective hκ.1.injective] at h
    simpa using h
  subst hn
  obtain rfl : ι = κ := (hι.1.range_inj hκ.1).1 hr
  exact ⟨rfl, heq_of_eq (Set.ext fun s => (hι.2.2.2 s).trans (hκ.2.2.2 s).symm)⟩

/-! ### Values -/

/-- The tetrahedron, triangulated by itself. -/
abbrev tetrahedron :
    TriangulationB ↥(⊤ : AbstractSimplicialComplex (Fin 4)).stdRealization :=
  TriangulationB.ofComplex ⊤

/-- The simplices of the tetrahedron are all nonempty sets of vertices. -/
theorem mem_tetrahedron_faces {s : Finset (Fin 4)} :
    s ∈ tetrahedron.faces ↔ s.Nonempty := Iff.rfl

/-- The tetrahedron is written by its four labels. -/
theorem isListedBy_tetrahedron : tetrahedron.IsListedBy (3, [[0, 1, 2, 3]]) := by
  refine ⟨fun v => v.val, fun a b h => h, fun v => Nat.le_of_lt_succ v.isLt, ?_, fun s => ?_⟩
  · intro l hl a ha hle
    exact ⟨⟨a, Nat.lt_succ_of_le hle⟩, rfl⟩
  · have key : ∀ v : Fin 4, v.val ∈ [0, 1, 2, 3] := by decide
    rw [mem_tetrahedron_faces]
    refine ⟨fun hs => ⟨hs, _, List.mem_singleton_self _, ?_⟩, And.left⟩
    intro a ha
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 ha
    exact List.mem_toFinset.2 (key v)

/-- Order, repetition, added faces and a shift of the labels do not matter. -/
theorem isListedBy_tetrahedron_shifted :
    tetrahedron.IsListedBy (9, [[7, 5, 6, 4, 4], [5, 6]]) := by
  refine ⟨fun v => v.val + 4, fun a b h => Nat.add_lt_add_right h 4,
    fun v => show v.val + 4 ≤ 9 by have h : v.val < 4 := v.isLt; omega, ?_, fun s => ?_⟩
  · intro l hl a ha _
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    have : 4 ≤ a ∧ a < 8 := by
      rcases hl with rfl | rfl <;>
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          omega
    exact ⟨⟨a - 4, show a - 4 < 4 by omega⟩, show a - 4 + 4 = a by omega⟩
  · have key : ∀ v : Fin 4, v.val + 4 ∈ [7, 5, 6, 4, 4] := by decide
    rw [mem_tetrahedron_faces]
    refine ⟨fun hs => ⟨hs, _, List.mem_cons_self, ?_⟩, And.left⟩
    intro a ha
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 ha
    exact List.mem_toFinset.2 (key v)

/-- The facets alone write the boundary sphere and not the tetrahedron. -/
theorem not_isListedBy_facets :
    ¬ tetrahedron.IsListedBy (3, [[1, 2, 3], [0, 2, 3], [0, 1, 3], [0, 1, 2]]) := by
  rintro ⟨ι, hι, -, -, hF⟩
  obtain ⟨-, l, hl, hsub⟩ := (hF Finset.univ).1 Finset.univ_nonempty
  have h4 : (Finset.univ.image ι).card = 4 := by
    rw [Finset.card_image_of_injective _ hι.injective]
    exact Finset.card_fin 4
  have h3 := Finset.card_le_card hsub
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl <;> simp [h4] at h3

/-- A label above the bound is no vertex. -/
theorem not_isListedBy_out_of_range : ¬ tetrahedron.IsListedBy (2, [[0, 1, 2, 3]]) := by
  rintro ⟨ι, hι, hle, -, -⟩
  have h : ∀ a b : Fin 4, a < b → ι a < ι b := fun a b hab => hι hab
  have := h 0 1 (by decide)
  have := h 1 2 (by decide)
  have := h 2 3 (by decide)
  have h3 : ι (3 : Fin 4) ≤ 2 := hle 3
  omega

/-- A further listed label within the bound is a further vertex. -/
theorem not_isListedBy_extra_vertex :
    ¬ tetrahedron.IsListedBy (4, [[0, 1, 2, 3], [4]]) := by
  rintro ⟨ι, h⟩
  have hr := range_eq h
  have hall : ∀ a ∈ Finset.range 5, a ∈ Finset.univ.image ι := fun a ha => by
    have : a ∈ Set.range ι := by
      rw [hr]
      refine ⟨Nat.le_of_lt_succ (Finset.mem_range.1 ha), ?_⟩
      revert a
      decide
    obtain ⟨v, rfl⟩ := this
    exact Finset.mem_image_of_mem ι (Finset.mem_univ v)
  have := (Finset.card_le_card hall).trans Finset.card_image_le
  simp at this

end TriangulationB.ListedSanity
