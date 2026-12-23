/-
Tests for the chord diagram of a word.
-/
import Canon.Lemmas.StrandChord.Monoid
import Canon.Published3.ChordDiagram.StrandWord
import Mathlib.Tactic

/-!
# Tests for the chord diagram of a word

* The chords of small words: two crossing chords, two nested chords, an isolated chord at the top.
* Two end points are joined exactly when they carry the same letter.
* Renaming the letters does not change the diagram.
* Every chord diagram on one strand has a word.
-/

namespace Published3.StrandWordSanity

/-- The word `abab` has two crossing chords. -/
theorem chords_crossing : (strandWordDiagram (0 : Fin 1) [0, 1, 0, 1] (by decide)).chords =
    {s((0, 3), (0, 1)), s((0, 2), (0, 0))} := by
  decide

/-- The word `abba` has two nested chords. -/
theorem chords_nested : (strandWordDiagram (0 : Fin 1) [0, 1, 1, 0] (by decide)).chords =
    {s((0, 3), (0, 0)), s((0, 2), (0, 1))} := by
  decide

/-- The word `aabcbc` is read from the top: the isolated chord lies above the two others. -/
theorem chords_top : (strandWordDiagram (0 : Fin 1) [0, 0, 1, 2, 1, 2] (by decide)).chords =
    {s((0, 5), (0, 4)), s((0, 3), (0, 1)), s((0, 2), (0, 0))} := by
  decide

variable {ι α β : Type*} [DecidableEq ι] [DecidableEq α] [DecidableEq β]

/-- Two end points are joined by a chord exactly when they carry the same letter. -/
theorem mem_chords_iff (i : ι) (w : List α) (hw : ∀ a ∈ w, w.count a = 2) {h k : ℕ}
    (hh : h < w.length) (hk : k < w.length) (hhk : h ≠ k) :
    s((i, h), (i, k)) ∈ (strandWordDiagram i w hw).chords ↔ w.reverse[h]? = w.reverse[k]? := by
  simp only [strandWordDiagram, wordChords, Finset.mem_image, Finset.mem_filter, Finset.mem_product,
    Finset.mem_range, List.length_reverse]
  constructor
  · rintro ⟨⟨a, b⟩, ⟨-, -, he⟩, hab⟩
    rcases Sym2.eq_iff.1 hab with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · simp only [Prod.mk.injEq, true_and] at h1 h2
      rw [← h1, ← h2, he]
    · simp only [Prod.mk.injEq, true_and] at h1 h2
      rw [← h1, ← h2, he]
  · intro he
    rcases hhk.lt_or_gt with hlt | hlt
    · exact ⟨(h, k), ⟨⟨hh, hk⟩, hlt, he⟩, rfl⟩
    · exact ⟨(k, h), ⟨⟨hk, hh⟩, hlt, he.symm⟩, Sym2.eq_swap⟩

/-- An injective renaming of the letters does not change the diagram. -/
theorem strandWordDiagram_map (i : ι) (w : List α) (hw : ∀ a ∈ w, w.count a = 2) {f : α → β}
    (hf : Function.Injective f) (hfw : ∀ a ∈ w.map f, (w.map f).count a = 2) :
    strandWordDiagram i (w.map f) hfw = strandWordDiagram i w hw := by
  apply StrandChord.Diagram.ext_chords
  simp only [strandWordDiagram, wordChords, List.length_map, ← List.map_reverse, List.getElem?_map,
    (Option.map_injective hf).eq_iff]

/-- Every chord diagram on one strand is the diagram of a word. -/
theorem exists_word (D : StrandChord.Diagram (Fin 1)) :
    ∃ (w : List (Sym2 (Fin 1 × ℕ))) (hw : ∀ a ∈ w, w.count a = 2),
      strandWordDiagram 0 w hw = D := by
  have hP : ∀ h, h < D.count 0 ↔ ∃ c ∈ D.chords, ((0, h) : Fin 1 × ℕ) ∈ c := fun h => by
    rw [← D.mem_points_iff, StrandChord.Raw.mem_points]
  have hf : ∀ h : Fin (D.count 0), ∃ c ∈ D.chords, ((0, (h : ℕ)) : Fin 1 × ℕ) ∈ c :=
    fun h => (hP h).1 h.2
  choose f hf1 hf2 using hf
  have hu : ∀ c ∈ D.chords, ∀ h : Fin (D.count 0), ((0, (h : ℕ)) : Fin 1 × ℕ) ∈ c → f h = c :=
    fun c hc h hh => D.isValid_chords.eq_of_mem (hf1 h) hc (hf2 h) hh
  have hl : ∀ (h : ℕ) (c : Sym2 (Fin 1 × ℕ)), c ∈ D.chords →
      ((List.ofFn f)[h]? = some c ↔ ((0, h) : Fin 1 × ℕ) ∈ c) := fun h c hc => by
    rw [List.getElem?_eq_some_iff]
    constructor
    · rintro ⟨hh, rfl⟩
      rw [List.getElem_ofFn]
      exact hf2 ⟨h, _⟩
    · intro hh
      have hn := (hP h).2 ⟨c, hc, hh⟩
      exact ⟨by rwa [List.length_ofFn], by rw [List.getElem_ofFn]; exact hu c hc ⟨h, hn⟩ hh⟩
  have hpair : ∀ c ∈ D.chords, ∃ x y : ℕ, x ≠ y ∧ c = s((0, x), (0, y)) := fun c hc => by
    have hd := D.not_isDiag c hc
    induction c using Sym2.ind with
    | _ x y =>
      obtain ⟨x0, x⟩ := x
      obtain ⟨y0, y⟩ := y
      rw [Subsingleton.elim x0 0, Subsingleton.elim y0 0] at hd ⊢
      exact ⟨x, y, fun h => hd (by rw [h]; rfl), rfl⟩
  have hw : ∀ a ∈ (List.ofFn f).reverse, (List.ofFn f).reverse.count a = 2 := fun a ha => by
    obtain ⟨h, rfl⟩ := List.mem_ofFn.1 (List.mem_reverse.1 ha)
    obtain ⟨x, y, hxy, he⟩ := hpair _ (hf1 h)
    rw [List.count_reverse, ← card_positions, ← Finset.card_pair hxy]
    congr 1
    ext k
    rw [Finset.mem_filter, hl k _ (hf1 h), he, Finset.mem_range, List.length_ofFn, hP]
    simp only [Sym2.mem_iff, Prod.mk.injEq, true_and, Finset.mem_insert, Finset.mem_singleton,
      and_iff_right_iff_imp]
    intro hk
    exact ⟨_, hf1 h, by rw [he]; simpa using hk⟩
  refine ⟨_, hw, StrandChord.Diagram.ext_chords (Finset.ext fun c => ?_)⟩
  have hlen : (List.ofFn f).reverse.length = D.count 0 := by simp
  constructor
  · simp only [strandWordDiagram, wordChords, Finset.mem_image, Finset.mem_filter,
      Finset.mem_product, Finset.mem_range, List.reverse_reverse, List.length_ofFn]
    rintro ⟨⟨h, k⟩, ⟨⟨hh, -⟩, hhk, he⟩, rfl⟩
    have h1 := (hl h _ (hf1 ⟨h, hh⟩)).2 (hf2 ⟨h, hh⟩)
    have h2 := (hl k _ (hf1 ⟨h, hh⟩)).1 (he.symm.trans h1)
    have h3 : ((0, h) : Fin 1 × ℕ) ≠ (0, k) := fun h => hhk.ne (Prod.ext_iff.1 h).2
    rw [← (Sym2.mem_and_mem_iff h3).1 ⟨hf2 ⟨h, hh⟩, h2⟩]
    exact hf1 ⟨h, hh⟩
  · intro hc
    obtain ⟨x, y, hxy, rfl⟩ := hpair c hc
    have hx := (hP x).2 ⟨_, hc, Sym2.mem_mk_left _ _⟩
    have hy := (hP y).2 ⟨_, hc, Sym2.mem_mk_right _ _⟩
    rw [mem_chords_iff _ _ _ (by rwa [hlen]) (by rwa [hlen]) hxy, List.reverse_reverse,
      (hl x _ hc).2 (Sym2.mem_mk_left _ _), (hl y _ hc).2 (Sym2.mem_mk_right _ _)]

end Published3.StrandWordSanity
