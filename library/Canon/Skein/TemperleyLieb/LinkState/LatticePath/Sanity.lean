import Canon.Skein.TemperleyLieb.LinkState.LatticePath
import Mathlib

/-!
# Tests for increasing walks on the square lattice

A walk is read off from a word in the letters "right" and "up"; every increasing walk is the walk
of exactly one word. This gives the length of a walk, the fact that a walk never moves left or
down, and the walks between near points. The walks from `(0, 0)` to `(n - p, p)` that stay on or
below the diagonal are counted by removing the last step: their number is
`d_{n,p} = C(n, p) - C(n, p - 1)` for `2 p ≤ n`, and the Catalan number for `n = 2 p`.
-/

namespace MonotoneLatticePathSanity

section Words

/-- The points visited from `a` along a word: `true` is a step to the right, `false` a step up. -/
def wordPoints (a : ℤ × ℤ) : List Bool → List (ℤ × ℤ)
  | [] => [a]
  | true :: w => a :: wordPoints (a + (1, 0)) w
  | false :: w => a :: wordPoints (a + (0, 1)) w

/-- The point reached from `a` along a word. -/
def wordEnd (a : ℤ × ℤ) : List Bool → ℤ × ℤ
  | [] => a
  | true :: w => wordEnd (a + (1, 0)) w
  | false :: w => wordEnd (a + (0, 1)) w

theorem wordPoints_ne_nil (a : ℤ × ℤ) (w : List Bool) : wordPoints a w ≠ [] := by
  cases w with
  | nil => simp [wordPoints]
  | cons s w => cases s <;> simp [wordPoints]

theorem head?_wordPoints (a : ℤ × ℤ) (w : List Bool) : (wordPoints a w).head? = some a := by
  cases w with
  | nil => rfl
  | cons s w => cases s <;> rfl

theorem getLast?_wordPoints (a : ℤ × ℤ) (w : List Bool) :
    (wordPoints a w).getLast? = some (wordEnd a w) := by
  induction w generalizing a with
  | nil => rfl
  | cons s w ih =>
    cases s
    · obtain ⟨x, t, ht⟩ := List.exists_cons_of_ne_nil (wordPoints_ne_nil (a + (0, 1)) w)
      simp only [wordPoints, wordEnd]
      rw [ht, List.getLast?_cons_cons, ← ht, ih]
    · obtain ⟨x, t, ht⟩ := List.exists_cons_of_ne_nil (wordPoints_ne_nil (a + (1, 0)) w)
      simp only [wordPoints, wordEnd]
      rw [ht, List.getLast?_cons_cons, ← ht, ih]

theorem length_wordPoints (a : ℤ × ℤ) (w : List Bool) :
    (wordPoints a w).length = w.length + 1 := by
  induction w generalizing a with
  | nil => rfl
  | cons s w ih => cases s <;> simp [wordPoints, ih]

/-- A word with `r` letters "right" and `u` letters "up" leads from `a` to `a + (r, u)`. -/
theorem wordEnd_eq (a : ℤ × ℤ) (w : List Bool) :
    wordEnd a w = a + ((w.count true : ℤ), (w.count false : ℤ)) := by
  induction w generalizing a with
  | nil => simp [wordEnd]
  | cons s w ih =>
    cases s
    · simp only [wordEnd, ih, List.count_cons_self, List.count_cons_of_ne (by decide : false ≠ true)]
      refine Prod.ext ?_ ?_
      · simp
      · simp only [Prod.snd_add, Nat.cast_add, Nat.cast_one]
        ring
    · simp only [wordEnd, ih, List.count_cons_self, List.count_cons_of_ne (by decide : true ≠ false)]
      refine Prod.ext ?_ ?_
      · simp only [Prod.fst_add, Nat.cast_add, Nat.cast_one]
        ring
      · simp

/-- Two words with the same points are equal. -/
theorem wordPoints_injective (a : ℤ × ℤ) : Function.Injective (wordPoints a) := by
  intro w
  induction w generalizing a with
  | nil =>
    intro w' h
    cases w' with
    | nil => rfl
    | cons s w' =>
      have := congrArg List.length h
      rw [length_wordPoints, length_wordPoints] at this
      simp at this
  | cons s w ih =>
    intro w' h
    cases w' with
    | nil =>
      have := congrArg List.length h
      rw [length_wordPoints, length_wordPoints] at this
      simp at this
    | cons s' w' =>
      have hne : a + ((1 : ℤ), (0 : ℤ)) ≠ a + (0, 1) := fun h => by
        have := congrArg Prod.fst h
        simp at this
      cases s <;> cases s' <;> simp only [wordPoints, List.cons.injEq, true_and] at h
      · rw [ih _ h]
      · have h1 := (head?_wordPoints (a + (0, 1)) w).symm.trans
          ((congrArg List.head? h).trans (head?_wordPoints (a + (1, 0)) w'))
        exact absurd (Option.some.inj h1).symm hne
      · have h1 := (head?_wordPoints (a + (1, 0)) w).symm.trans
          ((congrArg List.head? h).trans (head?_wordPoints (a + (0, 1)) w'))
        exact absurd (Option.some.inj h1) hne
      · rw [ih _ h]

/-- The points visited along `m` steps to the right followed by a word. -/
theorem wordPoints_replicate_true_append (m : ℕ) (a : ℤ × ℤ) (w : List Bool) :
    wordPoints a (List.replicate m true ++ w) =
      (List.range m).map (fun i : ℕ => a + ((i : ℤ), 0)) ++ wordPoints (a + ((m : ℤ), 0)) w := by
  induction m generalizing a with
  | zero => simp [show ((0 : ℤ), (0 : ℤ)) = 0 from rfl]
  | succ m ih =>
    rw [List.replicate_succ, List.cons_append, wordPoints, ih, List.range_succ_eq_map,
      List.map_cons, List.map_map, List.cons_append]
    congr 2
    · simp
    · refine List.map_congr_left fun i _ => ?_
      simp only [Function.comp_apply, Nat.cast_succ]
      refine Prod.ext ?_ ?_
      · simp only [Prod.fst_add]
        ring
      · simp
    · congr 1
      refine Prod.ext ?_ ?_
      · simp only [Prod.fst_add, Nat.cast_succ]
        ring
      · simp

/-- The points visited along `m` steps up followed by a word. -/
theorem wordPoints_replicate_false_append (m : ℕ) (a : ℤ × ℤ) (w : List Bool) :
    wordPoints a (List.replicate m false ++ w) =
      (List.range m).map (fun j : ℕ => a + (0, (j : ℤ))) ++ wordPoints (a + (0, (m : ℤ))) w := by
  induction m generalizing a with
  | zero => simp [show ((0 : ℤ), (0 : ℤ)) = 0 from rfl]
  | succ m ih =>
    rw [List.replicate_succ, List.cons_append, wordPoints, ih, List.range_succ_eq_map,
      List.map_cons, List.map_map, List.cons_append]
    congr 2
    · simp
    · refine List.map_congr_left fun i _ => ?_
      simp only [Function.comp_apply, Nat.cast_succ]
      refine Prod.ext ?_ ?_
      · simp
      · simp only [Prod.snd_add]
        ring
    · congr 1
      refine Prod.ext ?_ ?_
      · simp
      · simp only [Prod.snd_add, Nat.cast_succ]
        ring

end Words

section General

variable {a b : ℤ × ℤ}

/-- A walk visits at least one point. -/
theorem points_ne_nil (γ : MonotoneLatticePath a b) : γ.points ≠ [] := fun h => by
  have := γ.head?_points
  rw [h] at this
  simp at this

/-- The points of a word form an increasing walk: each point is one step to the right of, or
above, the one before. -/
theorem exists_walk_points_eq_wordPoints (a : ℤ × ℤ) (w : List Bool) :
    ∃ γ : MonotoneLatticePath a (wordEnd a w), γ.points = wordPoints a w := by
  refine ⟨⟨wordPoints a w, head?_wordPoints a w, getLast?_wordPoints a w, ?_⟩, rfl⟩
  induction w generalizing a with
  | nil => exact List.isChain_singleton a
  | cons s w ih =>
    cases s
    · obtain ⟨x, t, ht⟩ := List.exists_cons_of_ne_nil (wordPoints_ne_nil (a + (0, 1)) w)
      have hx : x = a + (0, 1) := by
        have := head?_wordPoints (a + (0, 1)) w
        rw [ht] at this
        exact Option.some.inj this
      have := ih (a + (0, 1))
      simp only [wordPoints]
      rw [ht] at this ⊢
      exact List.isChain_cons_cons.2 ⟨Or.inr hx, this⟩
    · obtain ⟨x, t, ht⟩ := List.exists_cons_of_ne_nil (wordPoints_ne_nil (a + (1, 0)) w)
      have hx : x = a + (1, 0) := by
        have := head?_wordPoints (a + (1, 0)) w
        rw [ht] at this
        exact Option.some.inj this
      have := ih (a + (1, 0))
      simp only [wordPoints]
      rw [ht] at this ⊢
      exact List.isChain_cons_cons.2 ⟨Or.inl hx, this⟩

/-- The walk of a word that leads from `a` to `b`. -/
def ofWord (a : ℤ × ℤ) (w : List Bool) (b : ℤ × ℤ) (h : wordEnd a w = b) :
    MonotoneLatticePath a b where
  points := wordPoints a w
  head?_points := head?_wordPoints a w
  getLast?_points := h ▸ getLast?_wordPoints a w
  isChain_points := by
    obtain ⟨γ, hγ⟩ := exists_walk_points_eq_wordPoints a w
    exact hγ ▸ γ.isChain_points

/-- Every increasing walk is the walk of a word. -/
theorem exists_word (γ : MonotoneLatticePath a b) :
    ∃ w : List Bool, γ.points = wordPoints a w ∧ wordEnd a w = b := by
  obtain ⟨l, h1, h2, h3⟩ := γ
  change ∃ w : List Bool, l = wordPoints a w ∧ wordEnd a w = b
  induction l generalizing a with
  | nil => simp at h1
  | cons x t ih =>
    have hx : x = a := by simpa using h1
    subst hx
    cases t with
    | nil =>
      refine ⟨[], rfl, ?_⟩
      simpa [wordEnd] using h2
    | cons y t' =>
      rw [List.getLast?_cons_cons] at h2
      obtain ⟨hxy, hc⟩ := List.isChain_cons_cons.1 h3
      obtain ⟨w, hw, he⟩ := ih (a := y) rfl h2 hc
      rcases hxy with rfl | rfl
      · exact ⟨true :: w, by simp only [wordPoints]; rw [← hw], he⟩
      · exact ⟨false :: w, by simp only [wordPoints]; rw [← hw], he⟩

/-- A walk never moves to the left or down: its end point is to the upper right of its start. -/
theorem fst_le_and_snd_le (γ : MonotoneLatticePath a b) : a.1 ≤ b.1 ∧ a.2 ≤ b.2 := by
  obtain ⟨w, -, rfl⟩ := exists_word γ
  rw [wordEnd_eq]
  constructor <;> simp

/-- There is no increasing walk to a point on the left of, or below, the start. -/
theorem isEmpty_of_lt (h : b.1 < a.1 ∨ b.2 < a.2) : IsEmpty (MonotoneLatticePath a b) :=
  ⟨fun γ => by
    have := fst_le_and_snd_le γ
    omega⟩

/-- A walk takes one step for each unit of distance: the number of points visited is one more
than the sum of the two coordinate differences. Steps along a diagonal, or of length two, or
steps that stay at a point, would break this. -/
theorem length_points (γ : MonotoneLatticePath a b) :
    (γ.points.length : ℤ) = (b.1 - a.1) + (b.2 - a.2) + 1 := by
  obtain ⟨w, hw, rfl⟩ := exists_word γ
  rw [hw, length_wordPoints, wordEnd_eq, ← List.count_true_add_count_false w]
  push_cast
  simp

/-- A walk is determined by the points it visits, and these by its word: walks from `a` to `b`
are the same as words that lead from `a` to `b`. -/
theorem existsUnique_word (γ : MonotoneLatticePath a b) :
    ∃! w : List Bool, γ.points = wordPoints a w := by
  obtain ⟨w, hw, -⟩ := exists_word γ
  exact ⟨w, hw, fun w' hw' => wordPoints_injective a (hw'.symm.trans hw)⟩

/-- The only walk from a point to itself is the walk that stays there. -/
theorem points_eq_singleton (γ : MonotoneLatticePath a a) : γ.points = [a] := by
  have h := length_points γ
  simp only [sub_self, zero_add] at h
  have h1 : γ.points.length = 1 := by exact_mod_cast h
  obtain ⟨x, hx⟩ := List.length_eq_one_iff.1 h1
  have := γ.head?_points
  rw [hx] at this ⊢
  simpa using this

end General

section Counting

variable {a b : ℤ × ℤ}

/-- Walks from `a` to `b` correspond to the words that lead from `a` to `b`. -/
noncomputable def wordEquiv (a b : ℤ × ℤ) :
    MonotoneLatticePath a b ≃ {w : List Bool // wordEnd a w = b} where
  toFun γ := ⟨(exists_word γ).choose, (exists_word γ).choose_spec.2⟩
  invFun w := ofWord a w.1 b w.2
  left_inv γ := MonotoneLatticePath.ext (exists_word γ).choose_spec.1.symm
  right_inv w := Subtype.ext (wordPoints_injective a
    (exists_word (ofWord a w.1 b w.2)).choose_spec.1.symm)

/-- The points of the walk of a word. -/
theorem points_wordEquiv_symm (w : {w : List Bool // wordEnd a w = b}) :
    ((wordEquiv a b).symm w).points = wordPoints a w.1 :=
  rfl

/-- The word with `n` letters "right" leads `n` steps to the right. -/
theorem wordEnd_replicate_true (n : ℕ) (a : ℤ × ℤ) :
    wordEnd a (List.replicate n true) = a + ((n : ℤ), 0) := by
  induction n generalizing a with
  | zero => simp [wordEnd]
  | succ n ih =>
    rw [List.replicate_succ, wordEnd, ih]
    refine Prod.ext ?_ ?_
    · simp only [Prod.fst_add, Nat.cast_add, Nat.cast_one]
      ring
    · simp

/-- The walk that only moves to the right: every walk from `(0, 0)` to `(n, 0)` visits the points
`(0, 0)`, `(1, 0)`, …, `(n, 0)` in this order. -/
theorem points_eq_of_horizontal (n : ℕ) (γ : MonotoneLatticePath (0, 0) ((n : ℤ), 0)) :
    γ.points = (List.range (n + 1)).map (fun i : ℕ => ((i : ℤ), (0 : ℤ))) := by
  obtain ⟨w, hw, he⟩ := exists_word γ
  have hw' : w = List.replicate n true := by
    rw [wordEnd_eq] at he
    have h1 : w.count true = n := by
      have := congrArg Prod.fst he
      simp at this
      exact_mod_cast this
    have h2 : w.count false = 0 := by
      have := congrArg Prod.snd he
      simp at this
      exact this
    have h3 : w.length = n := by
      rw [← List.count_true_add_count_false w, h1, h2, add_zero]
    refine List.eq_replicate_iff.2 ⟨h3, fun x hx => ?_⟩
    cases x
    · have := List.count_pos_iff.2 hx
      omega
    · rfl
  have h := wordPoints_replicate_true_append n ((0 : ℤ), (0 : ℤ)) []
  rw [List.append_nil] at h
  rw [hw, hw', h, List.range_succ, List.map_append, wordPoints]
  simp

/-- A walk on a horizontal line is unique: the only walk from `(0, 0)` to `(n, 0)` moves to the
right `n` times. -/
theorem natCard_horizontal (n : ℕ) : Nat.card (MonotoneLatticePath (0, 0) ((n : ℤ), 0)) = 1 := by
  rw [Nat.card_eq_one_iff_unique]
  refine ⟨⟨fun γ γ' => MonotoneLatticePath.ext ?_⟩, ⟨ofWord (0, 0) (List.replicate n true) _ ?_⟩⟩
  · rw [points_eq_of_horizontal n γ, points_eq_of_horizontal n γ']
  · rw [wordEnd_replicate_true]
    simp

/-- There are exactly two walks from `(0, 0)` to `(1, 1)`. -/
theorem natCard_one_one : Nat.card (MonotoneLatticePath (0, 0) (1, 1)) = 2 := by
  rw [Nat.card_congr (wordEquiv _ _)]
  have hset : {w : List Bool | wordEnd ((0 : ℤ), (0 : ℤ)) w = (1, 1)} =
      {[true, false], [false, true]} := by
    ext w
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · intro hw
      have hw' := hw
      rw [wordEnd_eq] at hw'
      have h1 : w.count true = 1 := by
        have := congrArg Prod.fst hw'
        simp at this
        exact_mod_cast this
      have h2 : w.count false = 1 := by
        have := congrArg Prod.snd hw'
        simp at this
        exact_mod_cast this
      have h3 : w.length = 2 := by rw [← List.count_true_add_count_false w, h1, h2]
      rcases w with _ | ⟨s, _ | ⟨t, _ | ⟨u, w⟩⟩⟩ <;> simp at h3
      cases s <;> cases t <;> simp [wordEnd] at hw <;> simp
    · rintro (rfl | rfl) <;> rfl
  change Nat.card {w : List Bool | wordEnd ((0 : ℤ), (0 : ℤ)) w = (1, 1)} = 2
  rw [hset, Nat.card_coe_set_eq, Set.ncard_pair (by decide)]

end Counting

section Ballot

/-- The points visited along a word extended by one letter: those of the word, then the new end
point. -/
theorem wordPoints_append_singleton (a : ℤ × ℤ) (w : List Bool) (s : Bool) :
    wordPoints a (w ++ [s]) = wordPoints a w ++ [wordEnd a (w ++ [s])] := by
  induction w generalizing a with
  | nil => cases s <;> rfl
  | cons t w ih => cases t <;> simp [wordPoints, wordEnd, ih]

/-- The words of length `n` with `p` letters "up" whose walk from `(0, 0)` stays on or below the
diagonal. -/
def ballotWords (n p : ℕ) : Set (List Bool) :=
  {w | w.length = n ∧ w.count false = p ∧ ∀ q ∈ wordPoints (0, 0) w, q.2 ≤ q.1}

theorem finite_ballotWords (n p : ℕ) : (ballotWords n p).Finite :=
  (List.finite_length_eq Bool n).subset fun _ hw => hw.1

theorem count_le_of_mem_ballotWords {n p : ℕ} {w : List Bool} (hw : w ∈ ballotWords n p) :
    2 * p ≤ n := by
  obtain ⟨h1, h2, h3⟩ := hw
  have h := h3 _ (List.mem_of_getLast? (getLast?_wordPoints (0, 0) w))
  rw [wordEnd_eq] at h
  have h' : w.count false ≤ w.count true := by simpa using h
  have := List.count_true_add_count_false w
  omega

theorem append_mem_ballotWords {n p : ℕ} {w : List Bool} (s : Bool) :
    w ++ [s] ∈ ballotWords (n + 1) p ↔
      w.length = n ∧ (w ++ [s]).count false = p ∧ (∀ q ∈ wordPoints (0, 0) w, q.2 ≤ q.1) ∧
        (w ++ [s]).count false ≤ (w ++ [s]).count true := by
  simp only [ballotWords, Set.mem_ofPred_eq, wordPoints_append_singleton, List.mem_append,
    List.mem_singleton, List.length_append, List.length_singleton, Nat.add_right_cancel_iff]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  constructor
  · intro h
    refine ⟨fun q hq => h q (Or.inl hq), ?_⟩
    have := h _ (Or.inr rfl)
    rw [wordEnd_eq] at this
    simp only [Prod.snd_add, Prod.fst_add, zero_add] at this
    exact_mod_cast this
  · rintro ⟨h1, h2⟩ q (hq | rfl)
    · exact h1 q hq
    · rw [wordEnd_eq]
      simp only [Prod.snd_add, Prod.fst_add, zero_add]
      exact_mod_cast h2

theorem ballotWords_zero_zero : ballotWords 0 0 = {[]} := by
  ext w
  simp only [ballotWords, Set.mem_ofPred_eq, List.length_eq_zero_iff, Set.mem_singleton_iff]
  constructor
  · exact fun h => h.1
  · rintro rfl
    simp [wordPoints]

/-- A word without letters "up" comes from a shorter one by a step to the right. -/
theorem ballotWords_succ_zero (n : ℕ) :
    ballotWords (n + 1) 0 = (fun w => w ++ [true]) '' ballotWords n 0 := by
  ext w
  constructor
  · intro hw
    rcases List.eq_nil_or_concat' w with rfl | ⟨v, s, rfl⟩
    · simp [ballotWords] at hw
    · obtain ⟨h1, h2, h3, -⟩ := (append_mem_ballotWords s).1 hw
      cases s
      · simp at h2
      · exact ⟨v, ⟨h1, by simpa using h2, h3⟩, rfl⟩
  · rintro ⟨v, ⟨h1, h2, h3⟩, rfl⟩
    refine (append_mem_ballotWords true).2 ⟨h1, by simpa using h2, h3, ?_⟩
    simp [h2]

/-- The last step of a walk that stays on or below the diagonal is a step to the right from such
a walk, or a step up from such a walk. -/
theorem ballotWords_succ_succ (n p : ℕ) (h : 2 * (p + 1) ≤ n + 1) :
    ballotWords (n + 1) (p + 1) =
      (fun w => w ++ [true]) '' ballotWords n (p + 1) ∪
        (fun w => w ++ [false]) '' ballotWords n p := by
  ext w
  constructor
  · intro hw
    rcases List.eq_nil_or_concat' w with rfl | ⟨v, s, rfl⟩
    · simp [ballotWords] at hw
    · obtain ⟨h1, h2, h3, -⟩ := (append_mem_ballotWords s).1 hw
      cases s
      · exact Or.inr ⟨v, ⟨h1, by simpa using h2, h3⟩, rfl⟩
      · exact Or.inl ⟨v, ⟨h1, by simpa using h2, h3⟩, rfl⟩
  · rintro (⟨v, ⟨h1, h2, h3⟩, rfl⟩ | ⟨v, ⟨h1, h2, h3⟩, rfl⟩)
    · refine (append_mem_ballotWords true).2 ⟨h1, by simpa using h2, h3, ?_⟩
      have := List.count_true_add_count_false v
      rw [List.count_append, List.count_append, show List.count false [true] = 0 from rfl,
        show List.count true [true] = 1 from rfl]
      omega
    · refine (append_mem_ballotWords false).2 ⟨h1, by simpa using h2, h3, ?_⟩
      have := List.count_true_add_count_false v
      rw [List.count_append, List.count_append, show List.count false [false] = 1 from rfl,
        show List.count true [false] = 0 from rfl]
      omega

theorem ncard_image_append (s : Bool) (S : Set (List Bool)) :
    ((fun w => w ++ [s]) '' S).ncard = S.ncard :=
  Set.ncard_image_of_injective S fun _ _ h => List.append_cancel_right h

theorem ncard_ballotWords_zero (n : ℕ) : (ballotWords n 0).ncard = 1 := by
  induction n with
  | zero => rw [ballotWords_zero_zero, Set.ncard_singleton]
  | succ n ih => rw [ballotWords_succ_zero, ncard_image_append, ih]

theorem ncard_ballotWords_succ (n p : ℕ) (h : 2 * (p + 1) ≤ n + 1) :
    (ballotWords n (p + 1)).ncard + n.choose p = n.choose (p + 1) := by
  induction n generalizing p with
  | zero => omega
  | succ n ih =>
    rcases Nat.lt_or_ge (n + 1) (2 * (p + 1)) with h' | h'
    · have hn : n + 1 = 2 * p + 1 := by omega
      have hempty : ballotWords (n + 1) (p + 1) = ∅ :=
        Set.eq_empty_of_forall_notMem fun w hw => by
          have := count_le_of_mem_ballotWords hw
          omega
      rw [hempty, Set.ncard_empty, zero_add, hn, Nat.choose_symm_half]
    · have hdisj : Disjoint ((fun w => w ++ [true]) '' ballotWords n (p + 1))
          ((fun w => w ++ [false]) '' ballotWords n p) := by
        rw [Set.disjoint_left]
        rintro _ ⟨v, -, rfl⟩ ⟨v', -, hv⟩
        have := congrArg List.getLast? hv
        simp at this
      rw [ballotWords_succ_succ n p h', Set.ncard_union_eq hdisj
        ((finite_ballotWords _ _).image _) ((finite_ballotWords _ _).image _),
        ncard_image_append, ncard_image_append]
      have h1 := ih p h'
      cases p with
      | zero =>
        rw [ncard_ballotWords_zero]
        simp only [Nat.choose_zero_right, zero_add, Nat.choose_one_right] at h1 ⊢
        omega
      | succ p =>
        have h2 := ih p (by omega)
        rw [Nat.choose_succ_succ' n (p + 1), Nat.choose_succ_succ' n p]
        omega

/-- Walks from `(0, 0)` to `(n - p, p)` that stay on or below the diagonal correspond to their
words. -/
theorem natCard_diagonalAvoidingWalk_eq_ncard (n p : ℕ) (h : p ≤ n) :
    Nat.card (DiagonalAvoidingWalk n p) = (ballotWords n p).ncard := by
  have e1 : DiagonalAvoidingWalk n p ≃
      {w : {w : List Bool // wordEnd ((0 : ℤ), (0 : ℤ)) w = ((n : ℤ) - p, (p : ℤ))} //
        ∀ q ∈ wordPoints (0, 0) w.1, q.2 ≤ q.1} :=
    (wordEquiv _ _).subtypeEquiv fun γ => by
      change (∀ q ∈ γ.points, q.2 ≤ q.1) ↔ _
      rw [show γ.points = wordPoints (0, 0) ((wordEquiv _ _) γ).1 from
        (exists_word γ).choose_spec.1]
  have e2 : {w : List Bool // wordEnd ((0 : ℤ), (0 : ℤ)) w = ((n : ℤ) - p, (p : ℤ)) ∧
      ∀ q ∈ wordPoints (0, 0) w, q.2 ≤ q.1} ≃ {w : List Bool // w ∈ ballotWords n p} :=
    Equiv.subtypeEquivRight fun w => by
      change _ ↔ w.length = n ∧ w.count false = p ∧ ∀ q ∈ wordPoints (0, 0) w, q.2 ≤ q.1
      rw [← and_assoc]
      refine and_congr_left fun _ => ?_
      rw [wordEnd_eq, Prod.ext_iff]
      have := List.count_true_add_count_false w
      simp only [Prod.fst_add, Prod.snd_add, zero_add, Nat.cast_inj]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨?_, h2⟩
        have : ((w.count true : ℕ) : ℤ) + p = n := by rw [h1]; ring
        omega
      · rintro ⟨h1, h2⟩
        refine ⟨?_, h2⟩
        have : w.count true = n - p := by omega
        rw [this, Nat.cast_sub h]
  rw [Nat.card_congr ((e1.trans (Equiv.subtypeSubtypeEquivSubtypeInter
    (fun w : List Bool => wordEnd ((0 : ℤ), (0 : ℤ)) w = ((n : ℤ) - p, (p : ℤ)))
    (fun w => ∀ q ∈ wordPoints (0, 0) w, q.2 ≤ q.1))).trans e2), Nat.card_coe_set_eq]

/-- The boundary value `d_{n,0} = 1`: one walk from `(0, 0)` to `(n, 0)` stays on or below the
diagonal, the horizontal one. -/
theorem natCard_diagonalAvoidingWalk_zero (n : ℕ) : Nat.card (DiagonalAvoidingWalk n 0) = 1 := by
  rw [natCard_diagonalAvoidingWalk_eq_ncard n 0 (Nat.zero_le n), ncard_ballotWords_zero]

/-- Equation (2.9): for `2 (p + 1) ≤ n` the number of walks from `(0, 0)` to `(n - (p + 1), p + 1)`
that stay on or below the diagonal is `C(n, p + 1) - C(n, p)`. -/
theorem natCard_diagonalAvoidingWalk_succ (n p : ℕ) (h : 2 * (p + 1) ≤ n) :
    Nat.card (DiagonalAvoidingWalk n (p + 1)) + n.choose p = n.choose (p + 1) := by
  rw [natCard_diagonalAvoidingWalk_eq_ncard n (p + 1) (by omega)]
  exact ncard_ballotWords_succ n p (by omega)

/-- The value `d_{4,2} = C(4, 2) - C(4, 1) = 2`: two walks from `(0, 0)` to `(2, 2)` stay on or
below the diagonal. -/
theorem natCard_diagonalAvoidingWalk_four_two : Nat.card (DiagonalAvoidingWalk 4 2) = 2 := by
  have h : Nat.card (DiagonalAvoidingWalk 4 2) + Nat.choose 4 1 = Nat.choose 4 2 :=
    natCard_diagonalAvoidingWalk_succ 4 1 (by norm_num)
  have h1 : Nat.choose 4 1 = 4 := by decide
  have h2 : Nat.choose 4 2 = 6 := by decide
  omega

/-- The boundary value `d_{2p-1,p} = 0`: the point `(p - 1, p)` lies above the diagonal, so no
walk to it stays on or below the diagonal. -/
theorem isEmpty_diagonalAvoidingWalk_boundary (p : ℕ) :
    IsEmpty (DiagonalAvoidingWalk (2 * p + 1) (p + 1)) :=
  ⟨fun γ => by
    have hmem := List.mem_of_getLast? γ.1.getLast?_points
    have := γ.2 _ hmem
    push_cast at this
    omega⟩

/-- The boundary value `d_{1,1} = 0`: no walk to `(0, 1)` stays on or below the diagonal. -/
theorem isEmpty_diagonalAvoidingWalk_one_one : IsEmpty (DiagonalAvoidingWalk 1 1) :=
  isEmpty_diagonalAvoidingWalk_boundary 0

/-- Equation (2.10): the walks from `(0, 0)` to `(n, n)` that stay on or below the diagonal are
counted by the `n`-th Catalan number. -/
theorem natCard_diagonalAvoidingWalk_catalan (n : ℕ) :
    Nat.card (DiagonalAvoidingWalk (2 * n) n) = catalan n := by
  cases n with
  | zero =>
    rw [natCard_diagonalAvoidingWalk_eq_ncard _ _ le_rfl, ncard_ballotWords_zero, catalan_zero]
  | succ n =>
    have h := natCard_diagonalAvoidingWalk_succ (2 * (n + 1)) n (by omega)
    have h1 := succ_mul_catalan_eq_centralBinom (n + 1)
    have h2 := Nat.choose_succ_right_eq (2 * (n + 1)) n
    have h3 : 2 * (n + 1) - n = n + 2 := by omega
    rw [Nat.centralBinom] at h1
    rw [h3] at h2
    nlinarith

end Ballot

section Examples

/-- The two walks from `(0, 0)` to `(1, 1)`: right then up, and up then right. -/
theorem exists_points_eq_one_one :
    (∃ γ : MonotoneLatticePath (0, 0) (1, 1), γ.points = [(0, 0), (1, 0), (1, 1)]) ∧
      ∃ γ : MonotoneLatticePath (0, 0) (1, 1), γ.points = [(0, 0), (0, 1), (1, 1)] :=
  ⟨⟨ofWord (0, 0) [true, false] _ rfl, rfl⟩, ⟨ofWord (0, 0) [false, true] _ rfl, rfl⟩⟩

/-- There are no other walks from `(0, 0)` to `(1, 1)`; in particular the diagonal step is not
allowed. -/
theorem points_eq_of_one_one (γ : MonotoneLatticePath (0, 0) (1, 1)) :
    γ.points = [(0, 0), (1, 0), (1, 1)] ∨ γ.points = [(0, 0), (0, 1), (1, 1)] := by
  obtain ⟨w, hw, he⟩ := exists_word γ
  rw [hw]
  have hl : w.length = 2 := by
    have h := length_points γ
    rw [hw, length_wordPoints] at h
    norm_num at h
    omega
  rcases w with _ | ⟨s, _ | ⟨t, _ | ⟨u, w⟩⟩⟩ <;> simp at hl
  cases s <;> cases t <;> simp [wordEnd] at he <;> simp [wordPoints]

/-- The walk of the empty word of the Temperley–Lieb algebra on three strands: three steps to the
right, then three steps up. -/
theorem exists_points_eq_corner :
    ∃ γ : MonotoneLatticePath (0, 0) (3, 3),
      γ.points = [(0, 0), (1, 0), (2, 0), (3, 0), (3, 1), (3, 2), (3, 3)] ∧
        γ.NeverAboveDiagonal :=
  ⟨ofWord (0, 0) [true, true, true, false, false, false] _ rfl, rfl, by
    intro q hq
    simp only [ofWord, wordPoints] at hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp⟩

/-- The walk of the empty word on `n` strands, `(0, 0) → (n, 0) → (n, n)`: it visits the points
`(i, 0)` for `i < n`, then the points `(n, j)` for `j < n`, then `(n, n)`, and it stays on or
below the diagonal. -/
theorem exists_corner_walk (n : ℕ) :
    ∃ γ : MonotoneLatticePath (0, 0) ((n : ℤ), (n : ℤ)),
      γ.points = (List.range n).map (fun i : ℕ => ((i : ℤ), (0 : ℤ))) ++
        (List.range n).map (fun j : ℕ => ((n : ℤ), (j : ℤ))) ++ [((n : ℤ), (n : ℤ))] ∧
        γ.NeverAboveDiagonal := by
  have hp : wordPoints ((0 : ℤ), (0 : ℤ)) (List.replicate n true ++ List.replicate n false) =
      (List.range n).map (fun i : ℕ => ((i : ℤ), (0 : ℤ))) ++
        (List.range n).map (fun j : ℕ => ((n : ℤ), (j : ℤ))) ++ [((n : ℤ), (n : ℤ))] := by
    have h := wordPoints_replicate_false_append n (((0 : ℤ), (0 : ℤ)) + ((n : ℤ), 0)) []
    rw [List.append_nil] at h
    rw [wordPoints_replicate_true_append, h, wordPoints, List.append_assoc]
    simp
  have he : wordEnd ((0 : ℤ), (0 : ℤ)) (List.replicate n true ++ List.replicate n false) =
      ((n : ℤ), (n : ℤ)) := by
    rw [wordEnd_eq]
    simp [List.count_replicate]
  refine ⟨ofWord (0, 0) _ _ he, hp, fun q hq => ?_⟩
  change q ∈ wordPoints _ _ at hq
  rw [hp] at hq
  simp only [List.mem_append, List.mem_map, List.mem_range, List.mem_singleton] at hq
  rcases hq with (⟨i, -, rfl⟩ | ⟨j, hj, rfl⟩) | rfl
  · simp
  · simp only [Nat.cast_le]
    omega
  · simp

/-- The walk of the reduced word `(u₁)(u₄ u₃ u₂)(u₆ u₅ u₄ u₃)(u₈ u₇)` of the Temperley–Lieb
algebra on nine strands, with corners `(1, 0)`, `(1, 1)`, `(4, 1)`, `(4, 2)`, `(6, 2)`, `(6, 3)`,
`(8, 3)`, `(8, 7)`, `(9, 7)`: it leads from `(0, 0)` to `(9, 9)` in eighteen steps and stays on
or below the diagonal. -/
theorem exists_walk_nine :
    ∃ γ : MonotoneLatticePath (0, 0) (9, 9),
      γ.points = [(0, 0), (1, 0), (1, 1), (2, 1), (3, 1), (4, 1), (4, 2), (5, 2), (6, 2), (6, 3),
        (7, 3), (8, 3), (8, 4), (8, 5), (8, 6), (8, 7), (9, 7), (9, 8), (9, 9)] ∧
        γ.NeverAboveDiagonal :=
  ⟨ofWord (0, 0) [true, false, true, true, true, false, true, true, false, true, true, false,
    false, false, false, true, false, false] _ rfl, rfl, by
    intro q hq
    simp only [ofWord, wordPoints] at hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl <;> simp⟩

/-- No walk jumps along the diagonal: a walk from `(0, 0)` to `(1, 1)` visits three points. -/
theorem not_exists_points_eq_diagonal :
    ¬ ∃ γ : MonotoneLatticePath (0, 0) (1, 1), γ.points = [(0, 0), (1, 1)] := by
  rintro ⟨γ, hγ⟩
  have h := length_points γ
  rw [hγ] at h
  norm_num at h

/-- No walk goes to the left or down. -/
theorem isEmpty_left_and_down :
    IsEmpty (MonotoneLatticePath (0, 0) (-1, 0)) ∧ IsEmpty (MonotoneLatticePath (0, 0) (0, -1)) :=
  ⟨isEmpty_of_lt (Or.inl (by norm_num)), isEmpty_of_lt (Or.inr (by norm_num))⟩

end Examples

end MonotoneLatticePathSanity
