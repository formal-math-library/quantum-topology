/-
The chord diagram on one strand with a given word.
-/
import Canon.StrandChord.Diagram
import Mathlib.Data.Finset.Prod
import Mathlib.Order.Interval.Finset.Nat

/-!
# Chord diagrams on a strand and words

Name the chords of a chord diagram on one strand and read the names of the end points from the top
of the strand. The result is a word in which every letter occurs twice, and every such word belongs
to a chord diagram.

* `Published3.strandWordDiagram i w hw`: the chord diagram with the word `w` on the strand `i`.
-/

namespace Published3

variable {ι α : Type*} [DecidableEq ι] [DecidableEq α]

/-- The number of positions of a letter in a word. -/
theorem card_positions (v : List α) (a : α) :
    ((Finset.range v.length).filter fun h => v[h]? = some a).card = v.count a := by
  induction v using List.reverseRecOn with
  | nil => rfl
  | append_singleton v b ih =>
    have h : (Finset.range v.length).filter (fun h => (v ++ [b])[h]? = some a) =
        (Finset.range v.length).filter fun h => v[h]? = some a :=
      Finset.filter_congr fun h hh => by rw [List.getElem?_append_left (Finset.mem_range.1 hh)]
    rw [List.length_append, List.length_singleton, Finset.range_add_one, Finset.filter_insert, h]
    by_cases hb : b = a
    · subst hb
      rw [if_pos (by simp), Finset.card_insert_of_notMem (by simp), ih, List.count_append]
      simp
    · rw [if_neg (by simpa using hb), ih, List.count_append, List.count_singleton]
      simp [hb]

/-- In a word whose letters occur twice each letter has exactly two positions. -/
theorem exists_positions {v : List α} (hv : ∀ a ∈ v, v.count a = 2) {h : ℕ} (hh : h < v.length) :
    ∃ k < v.length, k ≠ h ∧ v[k]? = v[h]? ∧ ∀ l, v[l]? = v[h]? → l = h ∨ l = k := by
  have hc := (card_positions v v[h]).trans (hv _ (List.getElem_mem hh))
  have hm : h ∈ (Finset.range v.length).filter fun l => v[l]? = some v[h] :=
    Finset.mem_filter.2 ⟨Finset.mem_range.2 hh, List.getElem?_eq_getElem hh⟩
  obtain ⟨k, hk, hkh⟩ := Finset.exists_mem_ne (hc.symm ▸ Nat.one_lt_two :
    1 < ((Finset.range v.length).filter fun l => v[l]? = some v[h]).card) h
  obtain ⟨hk1, hk2⟩ := Finset.mem_filter.1 hk
  rw [← List.getElem?_eq_getElem hh] at hk2
  refine ⟨k, Finset.mem_range.1 hk1, hkh, hk2, fun l hl => ?_⟩
  have hl' : l ∈ (Finset.range v.length).filter fun l => v[l]? = some v[h] := by
    rw [List.getElem?_eq_getElem hh] at hl
    exact Finset.mem_filter.2 ⟨Finset.mem_range.2 (List.getElem?_eq_some_iff.1 hl).1, hl⟩
  have he : (Finset.range v.length).filter (fun l => v[l]? = some v[h]) = {h, k} :=
    (Finset.eq_of_subset_of_card_le (Finset.insert_subset hm (Finset.singleton_subset_iff.2 hk))
      (by rw [hc, Finset.card_pair hkh.symm])).symm
  simpa [he] using hl'

/-- The chords on the strand `i` which join the end points of heights `h < k` when the word `v` has
the same letter at the positions `h` and `k`. -/
def wordChords (i : ι) (v : List α) : Finset (Sym2 (ι × ℕ)) :=
  ((Finset.range v.length ×ˢ Finset.range v.length).filter fun p =>
    p.1 < p.2 ∧ v[p.1]? = v[p.2]?).image fun p => s((i, p.1), (i, p.2))

/-- The chords of a word have distinct end points. -/
theorem wordChords_not_isDiag (i : ι) (v : List α) : ∀ c ∈ wordChords i v, ¬ c.IsDiag := by
  simp only [wordChords, Finset.mem_image, Finset.mem_filter]
  rintro _ ⟨p, ⟨-, hp, -⟩, rfl⟩ h
  exact hp.ne (Prod.ext_iff.1 h).2

/-- If every letter occurs twice, different chords share no end point. -/
theorem wordChords_disjoint (i : ι) {v : List α} (hv : ∀ a ∈ v, v.count a = 2) :
    ∀ c ∈ wordChords i v, ∀ c' ∈ wordChords i v, c ≠ c' → Disjoint c.toFinset c'.toFinset := by
  simp only [wordChords, Finset.mem_image, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  rintro _ ⟨⟨h, k⟩, ⟨⟨hh, hk⟩, hhk, he⟩, rfl⟩ _ ⟨⟨h', k'⟩, ⟨⟨hh', hk'⟩, hhk', he'⟩, rfl⟩ hne
  rw [Finset.disjoint_left]
  rintro ⟨j, m⟩ h1 h2
  simp only [Sym2.mem_toFinset, Sym2.mem_iff, Prod.mk.injEq] at h1 h2
  obtain ⟨l, -, -, -, hu⟩ := exists_positions hv (h := m) (by omega)
  have e : ∀ {x y : ℕ}, v[x]? = v[y]? → (j = i ∧ m = x ∨ j = i ∧ m = y) →
      v[x]? = v[m]? ∧ v[y]? = v[m]? := fun hxy hm => by
    rcases hm with ⟨-, rfl⟩ | ⟨-, rfl⟩
    exacts [⟨rfl, hxy.symm⟩, ⟨hxy, rfl⟩]
  have h3 := hu h (e he h1).1
  have h4 := hu k (e he h1).2
  have h5 := hu h' (e he' h2).1
  have h6 := hu k' (e he' h2).2
  obtain ⟨rfl, rfl⟩ : h = h' ∧ k = k' := by omega
  exact hne rfl

/-- If every letter occurs twice, the heights of the end points have no gaps. -/
theorem wordChords_lower (i : ι) {v : List α} (hv : ∀ a ∈ v, v.count a = 2) :
    ∀ c ∈ wordChords i v, ∀ x ∈ c.toFinset, ∀ m < x.2, ∃ c' ∈ wordChords i v, (x.1, m) ∈ c' := by
  simp only [wordChords, Finset.mem_image, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  rintro _ ⟨⟨h, k⟩, ⟨⟨hh, hk⟩, -, -⟩, rfl⟩ x hx m hm
  simp only [Sym2.mem_toFinset, Sym2.mem_iff] at hx
  have hi : x.1 = i := by rcases hx with rfl | rfl <;> rfl
  have hm' : m < v.length := by rcases hx with rfl | rfl <;> exact hm.trans ‹_›
  obtain ⟨l, hl, hlm, he, -⟩ := exists_positions hv hm'
  rcases hlm.lt_or_gt with hlt | hlt
  · exact ⟨_, ⟨(l, m), ⟨⟨hl, hm'⟩, hlt, he⟩, rfl⟩, by simp [hi]⟩
  · exact ⟨_, ⟨(m, l), ⟨⟨hm', hl⟩, hlt, he.symm⟩, rfl⟩, by simp [hi]⟩

/-- The **chord diagram of a word** `w` in which every letter that occurs, occurs exactly twice. All
end points lie on the strand `i`; there is one for each position of the word, the first letter being
at the top, and a chord joins the two end points which carry the same letter.

See more: standard notion (chord diagrams as double occurrence words)
Convention: the height of an end point is the number of letters which follow it in the word; the other strands carry no chords, so on a single strand this is the diagram whose end points, read from the top, spell the word. -/
def strandWordDiagram (i : ι) (w : List α) (hw : ∀ a ∈ w, w.count a = 2) :
    StrandChord.Diagram ι where
  chords := wordChords i w.reverse
  not_isDiag := wordChords_not_isDiag i _
  disjoint := wordChords_disjoint i (by simpa using hw)
  lower := wordChords_lower i (by simpa using hw)

end Published3
