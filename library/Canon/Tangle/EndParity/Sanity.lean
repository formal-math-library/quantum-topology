/-
Tests for even tangles.
-/
import Canon.Tangle.EndParity
import Canon.Tangle.EvenTangle.Sanity
import Canon.Lemmas.Tangle.GraphDiagram
import Canon.Lemmas.Tangle.WordExamples

/-!
# Tests for `TangleB.IsEven`

* The numbers of end points on the two faces are the numbers of points of the tangle, as a
  set, on the two faces, and the lengths of the words of signs of the two faces; together they
  are twice the number of arcs.  So the two numbers have the same parity, and a tangle is even as
  soon as it has an even number of end points on the top face.
* A tangle is even exactly when it has `2 m` end points on the top face and `2 n` on the bottom
  face for some `m` and `n`.
* Khovanov's `(m, n)`-tangles with standard end points and vertical ends
  (`TangleB.IsEvenTangle`) have `2 m` and `2 n` end points, and are even.
* Examples: `k` vertical strands have `k` end points on each face, and form an even tangle
  exactly when `k` is even; one strand is not an even tangle.  A half circle standing on the
  bottom face is an even tangle, with no end point on the top face and two on the bottom face:
  a `(0, 1)`-tangle.  A tangle without arcs, a link, is even.
-/

namespace TangleB

open Set

variable {a c : ℕ}

/-! ### Counting the end points -/

/-- The number of end points on the top face is the length of the word of signs of the top
face. -/
theorem numTopEnds_eq_length_topWord (T : TangleB a c) : T.numTopEnds = T.topWord.length := by
  classical
  rw [topWord, length_faceWord, numTopEnds, Nat.card_eq_fintype_card, Fintype.card_subtype]
  congr 1
  ext e
  simp [IsTopEnd]

/-- The number of end points on the bottom face is the length of the word of signs of the
bottom face. -/
theorem numBotEnds_eq_length_botWord (T : TangleB a c) : T.numBotEnds = T.botWord.length := by
  classical
  rw [botWord, length_faceWord, numBotEnds, Nat.card_eq_fintype_card, Fintype.card_subtype]
  congr 1
  ext e
  simp [← not_isTopEnd_iff]

/-- Every arc has two end points, each on one of the two faces: the numbers of end points on the
top face and on the bottom face add up to twice the number of arcs. -/
theorem numTopEnds_add_numBotEnds (T : TangleB a c) : T.numTopEnds + T.numBotEnds = 2 * a := by
  rw [numTopEnds_eq_length_topWord, numBotEnds_eq_length_botWord,
    length_topWord_add_length_botWord]

/-- The number of end points on the top face is the number of points of the tangle, as a set,
on the top face of its box. -/
theorem numTopEnds_eq_ncard (T : TangleB a c) :
    T.numTopEnds = (T.carrier ∩ {p | p.2.2 = T.height}).ncard := by
  have himg : T.carrier ∩ {p | p.2.2 = T.height} =
      T.endPoint '' {e | (T.endPoint e).2.2 = T.height} := by
    ext p
    constructor
    · rintro ⟨hp, hz⟩
      rcases T.mem_openBox_or_eq_endPoint hp with hb | ⟨e, rfl⟩
      · exact absurd hz hb.2.2.2.2.2.ne
      · exact ⟨e, hz, rfl⟩
    · rintro ⟨e, he, rfl⟩
      refine ⟨?_, he⟩
      obtain ⟨i, b⟩ := e
      refine Or.inl (mem_iUnion.2 ⟨i, ?_⟩)
      cases b
      · exact ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
      · exact ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
  rw [himg, ncard_image_of_injective _ T.endPoint_injective, numTopEnds]
  rfl

/-- The number of end points on the bottom face is the number of points of the tangle, as a
set, on the bottom face of its box. -/
theorem numBotEnds_eq_ncard (T : TangleB a c) :
    T.numBotEnds = (T.carrier ∩ {p | p.2.2 = 0}).ncard := by
  have himg : T.carrier ∩ {p | p.2.2 = 0} = T.endPoint '' {e | (T.endPoint e).2.2 = 0} := by
    ext p
    constructor
    · rintro ⟨hp, hz⟩
      rcases T.mem_openBox_or_eq_endPoint hp with hb | ⟨e, rfl⟩
      · exact absurd hz hb.2.2.2.2.1.ne'
      · exact ⟨e, hz, rfl⟩
    · rintro ⟨e, he, rfl⟩
      refine ⟨?_, he⟩
      obtain ⟨i, b⟩ := e
      refine Or.inl (mem_iUnion.2 ⟨i, ?_⟩)
      cases b
      · exact ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
      · exact ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
  rw [himg, ncard_image_of_injective _ T.endPoint_injective, numBotEnds]
  rfl

/-! ### Parity -/

/-- A tangle is even as soon as it has an even number of end points on the top face: the number
on the bottom face then is even as well. -/
theorem isEven_iff_even_numTopEnds (T : TangleB a c) : T.IsEven ↔ Even T.numTopEnds := by
  refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
  have h2 : Even (T.numTopEnds + T.numBotEnds) := by
    rw [numTopEnds_add_numBotEnds]
    exact even_two_mul a
  exact (Nat.even_add.1 h2).1 h

/-- A tangle is even exactly when it is an `(m, n)`-tangle for some `m` and `n`: it has `2 m`
end points on the top face and `2 n` end points on the bottom face. -/
theorem isEven_iff_exists (T : TangleB a c) :
    T.IsEven ↔ ∃ m n : ℕ, T.numTopEnds = 2 * m ∧ T.numBotEnds = 2 * n := by
  constructor
  · rintro ⟨⟨m, hm⟩, ⟨n, hn⟩⟩
    exact ⟨m, n, by omega, by omega⟩
  · rintro ⟨m, n, hm, hn⟩
    exact ⟨⟨m, by omega⟩, ⟨n, by omega⟩⟩

/-- A tangle with `2 m` end points on the top face and `2 n` end points on the bottom face has
`m + n` arcs. -/
theorem arcs_eq_of_numEnds (T : TangleB a c) {m n : ℕ} (hm : T.numTopEnds = 2 * m)
    (hn : T.numBotEnds = 2 * n) : a = m + n := by
  have := T.numTopEnds_add_numBotEnds
  omega

/-! ### Khovanov's `(m, n)`-tangles -/

/-- An `(m, n)`-tangle in the sense of Khovanov, with its end points at the standard places, has
`2 m` end points on the top face and `2 n` end points on the bottom face. -/
theorem IsEvenTangle.numEnds {m n : ℕ} {T : TangleB a c} (hT : T.IsEvenTangle m n) :
    T.numTopEnds = 2 * m ∧ T.numBotEnds = 2 * n := by
  rw [numTopEnds_eq_length_topWord, numBotEnds_eq_length_botWord]
  exact ⟨hT.length_words.2, hT.length_words.1⟩

/-- An `(m, n)`-tangle in the sense of Khovanov is an even tangle. -/
theorem IsEvenTangle.isEven {m n : ℕ} {T : TangleB a c} (hT : T.IsEvenTangle m n) : T.IsEven :=
  (isEven_iff_exists T).2 ⟨m, n, hT.numEnds⟩

/-! ### Examples -/

/-- The tangle of `k` vertical strands has `k` end points on the top face and `k` end points on
the bottom face. -/
theorem numEnds_integerStrands (k : ℕ) :
    (integerStrands k).numTopEnds = k ∧ (integerStrands k).numBotEnds = k := by
  have htop : (integerStrands k).numTopEnds = k := by
    have h : ∀ e : Fin k × Bool,
        ((integerStrands k).endPoint e).2.2 = (integerStrands k).height ↔ e.2 = false := by
      rintro ⟨i, b⟩
      exact (signedStrands_isTopEnd_iff i b).trans (by simp)
    rw [numTopEnds, Nat.card_congr (Equiv.subtypeEquivRight h)]
    have e : {e : Fin k × Bool // e.2 = false} ≃ Fin k :=
      { toFun := fun e => e.1.1
        invFun := fun i => ⟨(i, false), rfl⟩
        left_inv := fun ⟨⟨i, b⟩, hb⟩ => by
          simp only at hb
          subst hb
          rfl
        right_inv := fun i => rfl }
    rw [Nat.card_congr e, Nat.card_fin]
  refine ⟨htop, ?_⟩
  have := (integerStrands k).numTopEnds_add_numBotEnds
  omega

/-- The tangle of `k` vertical strands is even exactly when `k` is even. -/
theorem isEven_integerStrands_iff (k : ℕ) : (integerStrands k).IsEven ↔ Even k := by
  rw [isEven_iff_even_numTopEnds, (numEnds_integerStrands k).1]

/-- A single vertical strand, with one end point on each face, is not an even tangle. -/
theorem not_isEven_integerStrands_one : ¬ (integerStrands 1).IsEven := by
  rw [isEven_integerStrands_iff]
  decide

/-- The half circle standing on the points `1` and `2` of the bottom face has no end point on
the top face and two end points on the bottom face: it is a `(0, 1)`-tangle, and an even
tangle. -/
theorem isEven_integerArch :
    integerArch.numTopEnds = 2 * 0 ∧ integerArch.numBotEnds = 2 * 1 ∧ integerArch.IsEven := by
  have htop : integerArch.numTopEnds = 0 := by
    have : IsEmpty {e : Fin 1 × Bool // (integerArch.endPoint e).2.2 = integerArch.height} :=
      ⟨fun e => halfCircleCap_not_isTopEnd e.1 e.2⟩
    rw [numTopEnds, Nat.card_of_isEmpty]
  have hbot : integerArch.numBotEnds = 2 := by
    have := integerArch.numTopEnds_add_numBotEnds
    omega
  exact ⟨htop, hbot, (isEven_iff_exists _).2 ⟨0, 1, htop, hbot⟩⟩

/-- A tangle without arcs, that is, a link in a box, is an even tangle: it has no end point. -/
theorem isEven_of_no_arcs (T : TangleB 0 c) : T.IsEven := by
  refine (isEven_iff_exists T).2 ⟨0, 0, ?_, ?_⟩
  · have := T.numTopEnds_add_numBotEnds
    omega
  · have := T.numTopEnds_add_numBotEnds
    omega

end TangleB
