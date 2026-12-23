/-
Tests of the words of flips and of the identification of edges along them.
-/
import Canon.QuantumTeichmuller.FlipWord
import Canon.Lemmas.QuantumTeichmuller.ModularFlip
import Canon.Lemmas.FareySet.FlipExistence
import Canon.Lemmas.FareySet.Holonomy
import Canon.Lemmas.FareySet.PuncturedTorus

/-!
# Tests of the words of flips

The first section has the rules: a word determines the graph up to its numbering and, with a
given numbering, the identification; edges whose names are not in the word keep their arcs;
words compose from the right; every pair of graphs is related by some word.  The square shows an
edge that cannot be flipped and the several markings of one word.  The pentagon shows the order of
the letters, and that two words between the same two graphs can give different identifications.  The
last example is on the torus with one puncture, where the fundamental group is not trivial.
-/

namespace FareySet

namespace FlipWordSanity

open CategoryTheory IdealTriangulation Polygon

/-! ### Rules -/

section Rules

variable {S : Type*} [TopologicalSpace S] {G : Type*} {C : Type*} [Group G] [CircularOrder C]
  [MulAction G C] {E : Type*} [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → S} {cusp : C → Filter E} {ι : Type*}
variable {T T' T'' : IdealTriangulation G p cusp ι} {l l' : List ι} {e e' : Equiv.Perm ι}

/-- Every numbering of a graph named by a word is named by it, with the identification moved
along: no marking of the new graph is specified. -/
theorem isFlipWord_reindex (h : T.IsFlipWord l T' e) (σ : Equiv.Perm ι) :
    T.IsFlipWord l (T'.reindex σ) (e * σ) := by
  cases l with
  | nil =>
    simp only [IsFlipWord] at h ⊢
    rw [h, reindex_reindex]
  | cons α l =>
    simp only [IsFlipWord] at h ⊢
    obtain ⟨U, V, h1, h2, rfl⟩ := h
    exact ⟨U, V, h1, h2, reindex_reindex V e σ⟩

/-- The numbering is separate from the word: a graph named with identification `e` is the graph
named with the trivial identification, numbered by `e`. -/
theorem exists_isFlipWord_one (h : T.IsFlipWord l T' e) :
    ∃ U, T.IsFlipWord l U 1 ∧ T' = U.reindex e := by
  refine ⟨T'.reindex e⁻¹, ?_, ?_⟩
  · simpa using isFlipWord_reindex h e⁻¹
  · rw [reindex_reindex, inv_mul_cancel, reindex_one]

/-- The word of one letter is the diagonal exchange at that edge. -/
theorem isFlipWord_singleton_iff (α : ι) :
    T.IsFlipWord [α] T' e ↔ T.IsFlip (T'.reindex e⁻¹) α := by
  simp only [IsFlipWord, reindex_one]
  constructor
  · rintro ⟨_, V, rfl, h, rfl⟩
    rwa [reindex_reindex, mul_inv_cancel, reindex_one]
  · intro h
    exact ⟨T, _, rfl, h, by rw [reindex_reindex, inv_mul_cancel, reindex_one]⟩

/-- The dual picture of the identification: an edge of the new graph that is identified with an
edge whose name is not in the word is the same arc. -/
theorem label_eq_some_iff_of_not_mem (h : T.IsFlipWord l T' e) {j : ι} (hj : e j ∉ l)
    (s : Sym2 C) : T'.label s = some j ↔ T.label s = some (e j) := by
  induction l generalizing T' e j with
  | nil =>
    simp only [IsFlipWord] at h
    rw [h, label_reindex_eq_some_iff]
  | cons α l ih =>
    simp only [IsFlipWord] at h
    obtain ⟨U, V, hU, hf, rfl⟩ := h
    rw [List.mem_cons, not_or] at hj
    rw [label_reindex_eq_some_iff, ← hf.2 s (e j) hj.1, ih hU (j := e j) hj.2]
    rfl

/-- Words compose: the right part of a word acts first. -/
theorem isFlipWord_append_iff : T.IsFlipWord (l ++ l') T' e ↔
    ∃ U, T.IsFlipWord l' U 1 ∧ U.IsFlipWord l T' e := by
  induction l generalizing T' e with
  | nil =>
    simp only [List.nil_append, IsFlipWord]
    constructor
    · exact exists_isFlipWord_one
    · rintro ⟨U, hU, rfl⟩
      simpa using isFlipWord_reindex hU e
  | cons α l ih =>
    simp only [List.cons_append, IsFlipWord]
    constructor
    · rintro ⟨U, V, hU, hf, rfl⟩
      obtain ⟨W, hW, hWU⟩ := ih.mp hU
      exact ⟨W, hW, U, V, hWU, hf, rfl⟩
    · rintro ⟨W, hW, U, V, hWU, hf, rfl⟩
      exact ⟨U, V, ih.mpr ⟨W, hW, hWU⟩, hf, rfl⟩

/-- A word and a numbering determine the graph. -/
theorem isFlipWord_unique (h : T.IsFlipWord l T' e) (h' : T.IsFlipWord l T'' e) : T' = T'' := by
  have := T.isFareyAction
  induction l generalizing T' T'' e with
  | nil =>
    simp only [IsFlipWord] at h h'
    rw [h, h']
  | cons α l ih =>
    simp only [IsFlipWord] at h h'
    obtain ⟨U, V, hU, hf, rfl⟩ := h
    obtain ⟨U', V', hU', hf', rfl⟩ := h'
    obtain rfl := ih hU hU'
    rw [hf.unique hf']

/-- Along a given word the identification of the edges of two given graphs is canonical. -/
theorem identification_unique (h : T.IsFlipWord l T' e) (h' : T.IsFlipWord l T' e') : e = e' := by
  obtain ⟨U, hU, hUe⟩ := exists_isFlipWord_one h
  obtain ⟨U', hU', rfl⟩ := exists_isFlipWord_one h'
  obtain rfl := isFlipWord_unique hU hU'
  ext j
  obtain ⟨s, hs⟩ := (U.reindex e').exists_label_eq j
  have h1 := (label_reindex_eq_some_iff U e' s j).mp hs
  rw [hUe] at hs
  have h2 := (label_reindex_eq_some_iff U e s j).mp hs
  exact Option.some_injective _ (h2.symm.trans h1)

/-- The mapping classes carry the graphs of a word to the graphs of the same word, with the same
identification. -/
theorem isFlipWord_smul (h : T.IsFlipWord l T' e) (φ : orderNormalizer G C) :
    (φ • T).IsFlipWord l (φ • T') e := by
  induction l generalizing T' e with
  | nil =>
    simp only [IsFlipWord] at h ⊢
    rw [h, smul_reindex]
  | cons α l ih =>
    simp only [IsFlipWord] at h ⊢
    obtain ⟨U, V, hU, hf, rfl⟩ := h
    exact ⟨φ • U, φ • V, ih hU, hf.smul φ, smul_reindex φ V e⟩

/-- For finitely many edges, any two marked graphs of the surface are related by a word. -/
theorem exists_isFlipWord [Finite ι] (T T' : IdealTriangulation G p cusp ι) :
    ∃ (l : List ι) (e : Equiv.Perm ι), T.IsFlipWord l T' e := by
  have := T.isFareyAction
  obtain ⟨a, ha⟩ := exists_reflTransGen_isFlip T T'
  have key : ∀ U, Relation.ReflTransGen
      (fun U U' : IdealTriangulation G p cusp ι => ∃ i, U.IsFlip U' i) T U →
      ∃ l : List ι, T.IsFlipWord l U 1 := by
    intro U hU
    induction hU with
    | refl => exact ⟨[], by simp only [IsFlipWord, reindex_one]⟩
    | tail _ h ih =>
      obtain ⟨l, hl⟩ := ih
      obtain ⟨i, hi⟩ := h
      refine ⟨i :: l, ?_⟩
      simp only [IsFlipWord, reindex_one]
      exact ⟨_, _, hl, hi, rfl⟩
  obtain ⟨l, hl⟩ := key _ ha
  refine ⟨l, a⁻¹, ?_⟩
  simpa [reindex_reindex, reindex_one] using isFlipWord_reindex hl a⁻¹

end Rules

/-! ### The square -/

section Square

attribute [local instance] btwDecidable sbtwDecidable

/-- The one-letter word of the diagonal names the other triangulation of the square, numbered
in any way, and the identification is that numbering. -/
theorem isFlipWord_square (σ : Equiv.Perm (Fin 5)) :
    (square true).IsFlipWord [4] ((square false).reindex σ) σ := by
  simp only [IsFlipWord, reindex_one]
  exact ⟨_, _, rfl, square_isFlip, rfl⟩

/-- Exchanging the diagonal twice gives the square back, each edge identified with itself; the
second letter is read in the exchanged graph. -/
theorem isFlipWord_square_twice : (square true).IsFlipWord [4, 4] (square true) 1 := by
  simp only [IsFlipWord, reindex_one]
  exact ⟨_, _, ⟨_, _, rfl, square_isFlip, rfl⟩, square_isFlip.symm, rfl⟩

/-- A side of the square cannot be exchanged, also after an exchange of the diagonal: these
words name no graph. -/
theorem not_isFlipWord_square_side (T' : ModelTriangulation (⊥ : Subgroup (Equiv.Perm (Fin 4)))
    (Fin 4) (Fin 5)) (e : Equiv.Perm (Fin 5)) :
    ¬ (square true).IsFlipWord [0] T' e ∧ ¬ (square true).IsFlipWord [0, 4] T' e := by
  have := (square true).isFareyAction
  have hb : ∀ c : Fin 4, ¬ sbtw (0 : Fin 4) c 1 := by decide
  have side : ∀ (d : Bool) (V : ModelTriangulation (⊥ : Subgroup (Equiv.Perm (Fin 4)))
      (Fin 4) (Fin 5)), ¬ (square d).IsFlip V 0 := by
    have key : ∀ d : Bool, squareLabel d 0 1 = some 0 := by decide
    intro d V hf
    have h : (square d).label s(0, 1) = some 0 := by rw [square_label, key]
    obtain ⟨v₁, v₃, hq, -, -⟩ := hf.exists_isLiftedSquare h
    exact hb v₃ hq.sbtw_faces.1
  simp only [IsFlipWord, reindex_one]
  constructor
  · rintro ⟨_, V, rfl, hf, -⟩
    exact side true V hf
  · rintro ⟨_, V, ⟨_, W, rfl, hf, rfl⟩, hg, -⟩
    rw [← square_isFlip.unique hf] at hg
    exact side false V hg

/-- The identification is not the marking: if the sides `0`, `1`, `2` of the new square get the
numbers `2`, `0`, `1`, then the new edge of number `0` is identified with the old edge `1`. -/
theorem label_of_isFlipWord_square
    {T' : ModelTriangulation (⊥ : Subgroup (Equiv.Perm (Fin 4))) (Fin 4) (Fin 5)}
    (h : (square true).IsFlipWord [4] T' (Equiv.swap 0 1 * Equiv.swap 1 2)) :
    T'.label s(1, 2) = some 0 ∧ T'.label s(1, 3) = some 4 := by
  obtain rfl := isFlipWord_unique h (isFlipWord_square _)
  rw [label_reindex_eq_some_iff, label_reindex_eq_some_iff, square_label, square_label]
  decide

end Square

/-! ### The pentagon -/

section Pentagon

/-- The last letter is exchanged first: the word `65` leads from the diagonals at `v` to those
at `v + 1`. -/
theorem isFlipWord_pentagon_order (v : Fin 5) :
    (pentagon v true).IsFlipWord [6, 5] (pentagon (v + 1) true) 1 := by
  have e1 : v + 3 + 3 = v + 1 := by revert v; decide
  have h2 := pentagon_isFlip (v + 3) false
  rw [e1] at h2
  simp only [IsFlipWord, reindex_one]
  exact ⟨_, _, ⟨_, _, rfl, pentagon_isFlip v true, rfl⟩, h2, rfl⟩

/-- The other order of the two letters gives the diagonals at `v + 4`, which are not those at
`v + 1` in any numbering. -/
theorem not_isFlipWord_pentagon_order (v : Fin 5) (e : Equiv.Perm (Fin 7)) :
    ¬ (pentagon v true).IsFlipWord [5, 6] (pentagon (v + 1) true) e := by
  have := (pentagon v true).isFareyAction
  have e1 : v + 2 + 3 = v := by revert v; decide
  have e2 : v + 4 + 3 = v + 2 := by revert v; decide
  have k1 := (pentagon_isFlip (v + 2) false).symm
  have k2 := (pentagon_isFlip (v + 4) true).symm
  rw [e1] at k1
  rw [e2] at k2
  simp only [IsFlipWord, reindex_one]
  rintro ⟨_, V, ⟨_, W, rfl, hW, rfl⟩, hV, h⟩
  rw [← k1.unique hW] at hV
  rw [← k2.unique hV] at h
  have key : ∀ w : Fin 5, (pentagonLabel (w + 4) true (w + 4) (w + 2)).isSome = true ∧
      (pentagonLabel (w + 1) true (w + 4) (w + 2)).isSome = false := by decide
  have h1 : ((pentagon (v + 4) true).reindex e).IsEdge s(v + 4, v + 2) := by
    rw [isEdge_reindex_iff]
    exact (key v).1
  rw [← h] at h1
  exact Bool.false_ne_true ((key v).2.symm.trans h1)

/-- No identification comes with a morphism alone: the empty word and the word of the five
exchanges both relate the pentagon to itself, the first matching each edge with itself and the
second exchanging the two diagonals. -/
theorem isFlipWord_pentagon_five (v : Fin 5) :
    (pentagon v true).IsFlipWord [] (pentagon v true) 1 ∧
      (pentagon v true).IsFlipWord [5, 6, 5, 6, 5] (pentagon v true) (Equiv.swap 5 6) := by
  have e1 : ∀ w : Fin 5, w + 3 + 3 = w + 1 := by decide
  have e2 : ∀ w : Fin 5, w + 1 + 3 = w + 4 := by decide
  have e3 : ∀ w : Fin 5, w + 4 + 3 = w + 2 := by decide
  have e4 : ∀ w : Fin 5, w + 2 + 3 = w := by decide
  have k₁ := pentagon_isFlip v true
  have k₂ := pentagon_isFlip (v + 3) false
  have k₃ := pentagon_isFlip (v + 1) true
  have k₄ := pentagon_isFlip (v + 4) false
  have k₅ := pentagon_isFlip (v + 2) true
  rw [e1] at k₂
  rw [e2] at k₃
  rw [e3] at k₄
  rw [e4] at k₅
  simp only [IsFlipWord, reindex_one]
  exact ⟨trivial, _, _, ⟨_, _, ⟨_, _, ⟨_, _, ⟨_, _, rfl, k₁, rfl⟩, k₂, rfl⟩, k₃, rfl⟩, k₄, rfl⟩, k₅,
    (pentagon_reindex_swap v false).symm⟩

end Pentagon

/-! ### The torus with one puncture -/

section Torus

open Modular

/-- On the torus with one puncture an exchange at the edge `1` puts an arc from infinity to
`1/2` under that name, and exchanging it again gives the first graph back. -/
theorem exists_isFlipWord_puncturedTorus :
    ∃ T' : ModelTriangulation torusGroup Cusp (Fin 3),
      puncturedTorus.IsFlipWord [1] T' 1 ∧ T'.label s(infty, ofRat (1 / 2)) = some 1 ∧
        puncturedTorus.IsFlipWord [1, 1] puncturedTorus 1 := by
  obtain ⟨T', hf, hl⟩ := exists_isFlip_puncturedTorus
  refine ⟨T', ?_, hl, ?_⟩ <;> simp only [IsFlipWord, reindex_one]
  · exact ⟨_, _, rfl, hf, rfl⟩
  · exact ⟨_, _, ⟨_, _, rfl, hf, rfl⟩, hf.symm, rfl⟩

end Torus

end FlipWordSanity

end FareySet
