import Canon.Lemmas.Links3.Kauffman.ChordBracket
import Canon.TemperleyLieb.Encircle
import Mathlib.Order.Circular.ZMod
import Mathlib.Tactic

/-!
# Tests for the Kauffman bracket of stacked chords

* Brackets are given freely by their values on the diagrams without crossings.
* For four points the brackets correspond to pairs of values, those of the two diagrams without a
  crossing; with values in the Temperley–Lieb algebra the crossing has the value of the library.
* At `A = 1` the product of the lengths of the chords is a bracket, by the theorem of Ptolemy.
* A diagram turned over has the bracket with `A⁻¹` in place of `A`.
* The constant function `1` is a bracket only if `A + A⁻¹ = 1`.
-/

namespace Published2.StackedChordsTests

open NoncrossingChords KauffmanBracket

variable {P R V : Type*} [CircularOrder P] [CommRing R] [AddCommGroup V] [Module R V] {A : Rˣ}

/-- Opposite sides of a quadrilateral do not cross. -/
theorem isNoncrossing_of_sbtw {a b c d : P} (h : sbtw a b c) (h' : sbtw c d a) :
    IsNoncrossing ![s(a, b), s(c, d)] := by
  have hb : sbtw b c d := (h'.trans_right h.cyclic_right).cyclic_right
  have hd : sbtw d a b := (h.trans_right h'.cyclic_right).cyclic_right
  have n1 : ¬ sbtw a c b := fun k => h.not_sbtw k.cyclic_left
  have n2 : ¬ sbtw a d b := fun k => hd.not_sbtw k.cyclic_right
  have n3 : ¬ sbtw c a d := fun k => h'.not_sbtw k.cyclic_left
  have n4 : ¬ sbtw c b d := fun k => hb.not_sbtw k.cyclic_right
  have key : ∀ {z : Sym2 P} {p q x y : P}, z = s(p, q) → z = s(x, y) → ¬ sbtw p x q := by
    rintro z p q x y rfl hz k
    rcases Sym2.eq_iff.1 hz with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [sbtw_irrefl_left k, sbtw_irrefl_right k]
  intro i j p q x y h1 h2 h3 h4
  fin_cases i <;> fin_cases j
  · exact key h1 h2 h3
  · rcases Sym2.eq_iff.1 h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases Sym2.eq_iff.1 h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [n1 h3, n2 h3, n2 h4, n1 h4]
  · rcases Sym2.eq_iff.1 h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases Sym2.eq_iff.1 h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [n3 h3, n4 h3, n4 h4, n3 h4]
  · exact key h1 h2 h3

/-- **Turned over**, so that the lowest chord becomes the highest, a diagram has the bracket of the
inverse variable. -/
theorem isChordBracket_reverse {v : List (Sym2 P) → V} (h : IsChordBracket A v) :
    IsChordBracket A⁻¹ fun l => v l.reverse := by
  refine ⟨fun l l' c d hcd => ?_, fun l l' a b c d h1 h2 => ?_⟩
  · simpa using (h.exchange l'.reverse l.reverse c d hcd).symm
  · have hb := (h2.trans_right h1.cyclic_right).cyclic_right
    have hd := (h1.trans_right h2.cyclic_right).cyclic_right
    have h3 := h.resolve l'.reverse l.reverse b c d a hb hd
    rw [Sym2.eq_swap (a := c), h.exchange _ _ _ _ (isNoncrossing_of_sbtw hb hd)] at h3
    simpa [add_comm] using h3

/-- **Brackets are given freely by their values on the diagrams without crossings**, if they are
zero on the lists that are no diagrams. These diagrams are a basis of the relative skein modules of
the disc, so the brackets are the linear maps on these modules. -/
theorem existsUnique_bracket {n : ℕ} (A : Rˣ) (f : Finset (Sym2 (Fin n)) → V) :
    ∃! v : List (Sym2 (Fin n)) → V, IsChordBracket A v ∧
      (∀ l, ¬ (l.flatMap fun c => [c.inf, c.sup]).Nodup → v l = 0) ∧
      ∀ l, (l.flatMap fun c => [c.inf, c.sup]).Nodup → IsNoncrossing l.get → v l = f l.toFinset :=
  existsUnique_isChordBracket A f

/-! ### The product of the lengths -/

/-- The length of a chord whose ends are points of the line. -/
def length : Sym2 ℤ → ℤ :=
  Sym2.lift ⟨fun a b => |a - b|, abs_sub_comm⟩

private theorem length_mk (a b : ℤ) : length s(a, b) = |a - b| := rfl

private theorem ptolemy {a b c d : ℤ} (h1 : a < b) (h2 : b < c) (h3 : c < d) :
    |a - c| * |b - d| = |b - c| * |d - a| + |a - b| * |c - d| := by
  rw [abs_of_neg (by omega : a - c < 0), abs_of_neg (by omega : b - d < 0),
    abs_of_neg (by omega : b - c < 0), abs_of_pos (by omega : 0 < d - a),
    abs_of_neg (by omega : a - b < 0), abs_of_neg (by omega : c - d < 0)]
  ring

/-- **Ptolemy**: at `A = 1` the product of the lengths of the chords is a bracket. -/
theorem isChordBracket_length : IsChordBracket (1 : ℤˣ) fun l => (l.map length).prod := by
  refine ⟨fun l l' c d _ => ?_, fun l l' a b c d h h' => ?_⟩
  · simp [mul_left_comm]
  · have key : |a - c| * |b - d| = |b - c| * |d - a| + |a - b| * |c - d| := by
      rw [Int.sbtw_iff] at h h'
      have h4 : a < b ∧ b < c ∧ c < d ∨ b < c ∧ c < d ∧ d < a ∨ c < d ∧ d < a ∧ a < b ∨
          d < a ∧ a < b ∧ b < c := by omega
      rcases h4 with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
      · exact ptolemy h1 h2 h3
      · linear_combination ptolemy h1 h2 h3 + |b - d| * abs_sub_comm a c
      · linear_combination ptolemy h1 h2 h3 + |b - d| * abs_sub_comm a c +
          |c - a| * abs_sub_comm b d
      · linear_combination ptolemy h1 h2 h3 + |a - c| * abs_sub_comm b d
    simp only [List.map_append, List.map_cons, List.prod_append, List.prod_cons, length_mk,
      inv_one, one_smul]
    linear_combination (l.map length).prod * (l'.map length).prod * key

/-! ### Four points -/

/-- The number of a diagram on four points: `0` and `1` without a crossing, `2` and `3` with one,
and `4` for a list that is no diagram with two chords. -/
def code (l : List (Sym2 (Fin 4))) : Fin 5 :=
  if l = [s(0, 1), s(2, 3)] ∨ l = [s(2, 3), s(0, 1)] then 0
  else if l = [s(1, 2), s(3, 0)] ∨ l = [s(3, 0), s(1, 2)] then 1
  else if l = [s(0, 2), s(1, 3)] then 2
  else if l = [s(1, 3), s(0, 2)] then 3
  else 4

/-- The bracket on four points which has the values `u` and `w` without a crossing. -/
def fourPoint (A : Rˣ) (u w : V) (l : List (Sym2 (Fin 4))) : V :=
  ![u, w, A • w + A⁻¹ • u, A • u + A⁻¹ • w, 0] (code l)

private theorem code_append {l l' : List (Sym2 (Fin 4))} (h : ¬ (l = [] ∧ l' = []))
    (c d : Sym2 (Fin 4)) : code (l ++ c :: d :: l') = 4 := by
  have key : ∀ e f, l ++ c :: d :: l' ≠ [e, f] := fun e f h1 => h <| by
    have h2 := congrArg List.length h1
    simp only [List.length_append, List.length_cons, List.length_nil] at h2
    exact ⟨List.length_eq_zero_iff.1 (by omega), List.length_eq_zero_iff.1 (by omega)⟩
  simp [code, key]

/-- **The diagrams on four points are free**: any two values of the diagrams without a crossing
belong to a bracket. -/
theorem isChordBracket_fourPoint (u w : V) : IsChordBracket A (fourPoint A u w) := by
  refine ⟨fun l l' c d h => ?_, fun l l' a b c d h h' => ?_⟩
  · by_cases hl : l = [] ∧ l' = []
    · obtain ⟨rfl, rfl⟩ := hl
      have h1 : ∀ c d : Sym2 (Fin 4), code [c, d] = code [d, c] ∨ c = s(0, 2) ∧ d = s(1, 3) ∨
        c = s(1, 3) ∧ d = s(0, 2) := by decide
      rcases h1 c d with h1 | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact congrArg ![u, w, A • w + A⁻¹ • u, A • u + A⁻¹ • w, 0] h1
      · exact absurd (Or.inr (Or.inr ⟨by decide, by decide⟩))
          (h 0 1 0 2 1 3 rfl rfl (Or.inl ⟨by decide, by decide⟩))
      · exact absurd (Or.inr (Or.inr ⟨by decide, by decide⟩))
          (h 1 0 0 2 1 3 rfl rfl (Or.inl ⟨by decide, by decide⟩))
    · rw [fourPoint, fourPoint, code_append hl, code_append hl]
  · by_cases hl : l = [] ∧ l' = []
    · obtain ⟨rfl, rfl⟩ := hl
      rw [Fin.sbtw_iff] at h h'
      have h1 : a = 0 ∧ b = 1 ∧ c = 2 ∧ d = 3 ∨ a = 1 ∧ b = 2 ∧ c = 3 ∧ d = 0 ∨
        a = 2 ∧ b = 3 ∧ c = 0 ∧ d = 1 ∨ a = 3 ∧ b = 0 ∧ c = 1 ∧ d = 2 := by omega
      rcases h1 with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl, rfl⟩ <;> rfl
    · simp [fourPoint, code_append hl]

/-- The unit `2` of the integers modulo `101`, with the inverse `51`. -/
def two : (ZMod 101)ˣ :=
  ⟨2, 51, by decide, by decide⟩

/-- A bracket with values modulo `101`. -/
theorem isChordBracket_two : IsChordBracket two (fourPoint two (1 : ZMod 101) 0) :=
  isChordBracket_fourPoint 1 0

/-- The values of the diagrams without a crossing determine the others. -/
theorem eq_fourPoint {v : List (Sym2 (Fin 4)) → V} (h : IsChordBracket A v) :
    v [s(0, 2), s(1, 3)] = A • v [s(1, 2), s(3, 0)] + A⁻¹ • v [s(0, 1), s(2, 3)] :=
  h.resolve [] [] 0 1 2 3 (Or.inl ⟨by decide, by decide⟩) (Or.inr (Or.inr ⟨by decide, by decide⟩))

/-- **The crossing of the Temperley–Lieb algebra**: the bracket which sends two vertical strands to
the unit and a cup below a cap to the generator has the value of the library at the crossing whose
strand from the bottom left to the top right is the upper one. -/
theorem fourPoint_eq_bracketCrossing (A : Rˣ) :
    fourPoint A (TemperleyLiebB.TL.gen R (TemperleyLiebB.bracketLoop A) (n := 2) 0 one_lt_two) 1
      [s(0, 2), s(1, 3)] = TemperleyLiebB.bracketCrossing A 0 one_lt_two :=
  rfl

/-- The constant function `1` is a bracket only if `A + A⁻¹ = 1`. -/
theorem isChordBracket_one_iff :
    IsChordBracket A (fun _ : List (Sym2 (Fin 4)) => (1 : R)) ↔ (A : R) + ((A⁻¹ : Rˣ) : R) = 1 := by
  refine ⟨fun h => ?_, fun h => ⟨fun _ _ _ _ _ => rfl, fun _ _ _ _ _ _ _ _ => ?_⟩⟩
  · have h1 := eq_fourPoint h
    simpa [Units.smul_def] using h1.symm
  · simpa [Units.smul_def] using h.symm

end Published2.StackedChordsTests
