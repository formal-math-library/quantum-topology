/-
Tests for words in a right-angled Artin group, their reductions and normal forms.
-/
import Canon.Lemmas.Links2.RightAngledArtin.NormalForm
import Canon.Published2.RightAngledArtin.Words

/-!
# Tests for words in a right-angled Artin group

* exchanges and elementary reductions: words of two letters, the graph without edges, the element
  that a word stands for, and the word problem;
* the shuffle equivalence: the two extreme graphs, and the description by the letters at pairs of
  vertices that are not adjacent;
* reduced words: the word `u v u⁻¹`, the graph without edges, and the shortest words;
* the normal form theorem.
-/

namespace Published2.RightAngledArtin.WordsSanity

variable {V : Type*} (G : SimpleGraph V)

section Exchange

/-- Example. In a word of two letters these can be exchanged exactly when their vertices are
adjacent. -/
theorem exchange_pair_iff (a b : V × Bool) (w : List (V × Bool)) :
    Exchange G [a, b] w ↔ G.Adj a.1 b.1 ∧ w = [b, a] := by
  constructor
  · intro h
    generalize hu : [a, b] = u at h
    obtain ⟨p, q, hcd⟩ := h
    rcases p with _ | ⟨x, _ | ⟨y, _ | ⟨z, p⟩⟩⟩ <;> simp_all
  · rintro ⟨h, rfl⟩
    exact .swap [] [] h

/-- Property. Exchanges can be undone. -/
theorem exchange_comm (w w' : List (V × Bool)) : Exchange G w w' ↔ Exchange G w' w :=
  ⟨Exchange.symm, Exchange.symm⟩

/-- Non-example. Without edges nothing can be exchanged. -/
theorem not_exchange_bot (w w' : List (V × Bool)) : ¬ Exchange (⊥ : SimpleGraph V) w w' := by
  rintro ⟨p, q, h⟩
  exact h

end Exchange

section Reduction

/-- Example. For adjacent vertices `u` and `v` the word `u v u⁻¹` becomes `v` by two elementary
reductions. -/
theorem reduction_conj {u v : V} (h : G.Adj u v) :
    Reduction G [(u, true), (v, true), (u, false)] [(u, true), (u, false), (v, true)] ∧
      Reduction G [(u, true), (u, false), (v, true)] [(v, true)] :=
  ⟨.inl (.swap [(u, true)] [] h.symm), .inr (.not (L₁ := []))⟩

/-- Property. Without edges the elementary reductions are those of the free group. -/
theorem reduction_bot_iff (w w' : List (V × Bool)) :
    Reduction (⊥ : SimpleGraph V) w w' ↔ FreeGroup.Red.Step w w' :=
  or_iff_right (not_exchange_bot w w')

/-- Property. An elementary reduction leaves the length of a word as it is, or makes the word
shorter by two letters. -/
theorem length_of_reduction {w w' : List (V × Bool)} (h : Reduction G w w') :
    w'.length = w.length ∨ w'.length + 2 = w.length := by
  obtain ⟨p, q, -⟩ | h := h
  · simp
  · exact .inr h.length

/-- Property. Two words stand for the same element of the right-angled Artin group exactly when
elementary reductions, used forwards and backwards, lead from one to the other. -/
theorem lift_eq_iff_eqvGen_reduction (w w' : List (V × Bool)) :
    FreeGroup.lift G.artinGenerator (.mk w) = FreeGroup.lift G.artinGenerator (.mk w') ↔
      Relation.EqvGen (Reduction G) w w' :=
  value_eq_iff_eqvGen

end Reduction

section Shuffle

open scoped Classical in
/-- Property. Two words are shuffles of each other exactly when, for any two vertices that are not
adjacent, equal ones included, the letters at these vertices form the same word in both. -/
theorem shuffle_iff_filter (w w' : List (V × Bool)) :
    shuffle G w w' ↔ ∀ u v, ¬ G.Adj u v →
      w.filter (fun a => a.1 = u ∨ a.1 = v) = w'.filter fun a => a.1 = u ∨ a.1 = v :=
  shuffle_iff_restrict

/-- Property. Without edges a word is a shuffle of no other word. -/
theorem shuffle_bot_iff (w w' : List (V × Bool)) : shuffle (⊥ : SimpleGraph V) w w' ↔ w = w' := by
  refine ⟨fun h => ?_, fun h => h ▸ (shuffle _).refl w⟩
  exact shuffle_induction (P := fun w w' => w = w') (fun _ _ h => (not_exchange_bot _ _ h).elim)
    (fun _ => rfl) (fun _ _ h => h.symm) (fun _ _ _ h h' => h.trans h') h

/-- Property. If any two vertices are adjacent, then the words in the generators, without inverses,
are shuffles of each other exactly when one is a permutation of the other. -/
theorem shuffle_top_iff (l l' : List V) :
    shuffle (⊤ : SimpleGraph V) (l.map (·, true)) (l'.map (·, true)) ↔ l.Perm l' := by
  constructor
  · intro h
    simpa [Function.comp_def] using (perm_of_shuffle h).map Prod.fst
  · intro h
    induction h with
    | nil => exact (shuffle _).refl _
    | cons x _ ih => exact shuffle_cons (x, true) ih
    | swap x y l =>
      by_cases hxy : y = x
      · rw [hxy]
      · exact shuffle_swap (a := (y, true)) (b := (x, true)) hxy _
    | trans _ _ ih1 ih2 => exact (shuffle _).trans ih1 ih2

end Shuffle

section IsReduced

/-- Example and non-example. The word `u v u⁻¹` is reduced exactly when `u` and `v` are different
and not adjacent. -/
theorem isReduced_conj_iff (u v : V) :
    IsReduced G [(u, true), (v, true), (u, false)] ↔ u ≠ v ∧ ¬ G.Adj u v := by
  rw [isReduced_iff_good]
  by_cases h : u = v
  · subst h
    simp [Good, strip, flip]
  · by_cases h' : G.Adj u v <;> simp [Good, strip, flip, h, h', Ne.symm h, G.adj_comm v u]

/-- Property. Without edges the reduced words are those of the free group. -/
theorem isReduced_bot_iff (w : List (V × Bool)) :
    IsReduced (⊥ : SimpleGraph V) w ↔ FreeGroup.IsReduced w := by
  simp [IsReduced, shuffle_bot_iff]

/-- Property. The reduced words are the shortest words for their elements. -/
theorem isReduced_iff_length_le (w : List (V × Bool)) :
    IsReduced G w ↔ ∀ w' : List (V × Bool), FreeGroup.lift G.artinGenerator (.mk w') =
      FreeGroup.lift G.artinGenerator (.mk w) → w.length ≤ w'.length :=
  RightAngledArtin.isReduced_iff_length_le

end IsReduced

section NormalForm

/-- Property. The normal form theorem: the normal forms correspond to the elements of the
right-angled Artin group, and the words of a normal form are all the reduced words for its
element. -/
theorem normalForm_equiv :
    ∃ e : NormalForm G ≃ G.RightAngledArtinGroup, ∀ N w,
      w ∈ N.words ↔ IsReduced G w ∧ FreeGroup.lift G.artinGenerator (.mk w) = e N :=
  exists_normalForm_equiv G

/-- Example. For adjacent vertices `u` and `v` the words `u v` and `v u` make up a normal form. -/
theorem normalForm_of_adj {u v : V} (h : G.Adj u v) :
    ∃ N : NormalForm G, N.words = {[(u, true), (v, true)], [(v, true), (u, true)]} := by
  refine ⟨⟨_, [(u, true), (v, true)],
    isReduced_iff_good.mpr (by simp [Good, strip, flip, h]), ?_⟩, rfl⟩
  refine Set.ext fun w => ⟨?_, fun hw => ?_⟩
  · rintro (rfl | rfl)
    exacts [(shuffle G).refl _, shuffle_swap (a := (u, true)) (b := (v, true)) h []]
  · have hp := perm_of_shuffle hw
    obtain ⟨x, y, rfl⟩ := List.length_eq_two.mp hp.length_eq.symm
    have hx : x = (u, true) ∨ x = (v, true) := by simpa using hp.mem_iff.mpr (List.mem_cons_self ..)
    obtain rfl | rfl := hx
    · have := List.perm_singleton.mp ((List.perm_cons _).mp hp).symm
      exact .inl (by rw [this])
    · have := List.perm_singleton.mp ((List.perm_cons _).mp ((List.Perm.swap _ _ []).trans hp)).symm
      exact .inr (by rw [this]; rfl)

end NormalForm

end Published2.RightAngledArtin.WordsSanity
