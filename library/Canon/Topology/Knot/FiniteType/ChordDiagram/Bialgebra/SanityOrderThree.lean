/-
The fifteen linear chord diagrams with three chords, the five chord diagrams that they close up
to, and the four-term quadruples among them, for the tests of the chord diagram bialgebra.
-/
import Canon.Topology.Knot.FiniteType.Vassiliev
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases

/-!
# The chord diagrams with three chords

Nothing here names the spaces `A^fr_n`: these are facts on `LinearChordDiagram`, `ChordDiagram`,
`LinearChordDiagram.IsCutShift` and `LinearChordDiagram.IsFourTerm` in order three, found by
going through the fifteen involutions of six endpoints without fixed points.

* `ChordDiagramOrderThree.exists_eq_dia`: a linear diagram with three chords is one of
  fifteen, `dia k`.
* `ChordDiagramOrderThree.mk_cases`: it closes up to one of five chord diagrams: three chords
  side by side, three parallel chords, a crossed pair with a chord beside it, the chain, the
  triangle.
* `ChordDiagramOrderThree.crossings`: the number of pairs of crossing chords of a chord diagram
  with three chords; it is `0, 0, 1, 2, 3` on the five.
* `ChordDiagramOrderThree.crossings_fourTerm`: a function `g` of the number of crossings with
  `g 1 + g 3 = g 2 + g 2` has alternating sum zero on every four-term quadruple of order three.
* `ChordDiagramOrderThree.isFourTerm_chain`, `ChordDiagramOrderThree.isFourTerm_petals`: two
  four-term quadruples, which relate the triangle to the chain and the crossed pair, and three
  parallel chords to three chords side by side.
-/

namespace ChordDiagramOrderThree

open LinearChordDiagram

/-- The linear chord diagram with three chords in which the endpoint `i < 6` has the partner
`f i`, for an involution `f` of the six endpoints without fixed points. -/
def ofSix (f : Fin 6 → Fin 6) (hf : ∀ i, f (f i) = i) (hne : ∀ i, f i ≠ i) :
    LinearChordDiagram where
  degree := 3
  pair i := if h : i < 6 then f ⟨i, h⟩ else i
  pair_pair i := by
    by_cases h : i < 6
    · simp [h, hf]
    · simp [h]
  pair_eq_self i := by
    by_cases h : i < 6
    · simp only [h, dif_pos]
      exact ⟨fun e => absurd (Fin.ext e) (hne ⟨i, h⟩), fun h6 => by omega⟩
    · simp only [h, dif_neg, not_false_iff, true_iff]
      omega

/-- The fifteen involutions of six points without fixed points, in lexicographic order. -/
def table : Fin 15 → Fin 6 → Fin 6 :=
  ![![1, 0, 3, 2, 5, 4],
    ![1, 0, 4, 5, 2, 3],
    ![1, 0, 5, 4, 3, 2],
    ![2, 3, 0, 1, 5, 4],
    ![2, 4, 0, 5, 1, 3],
    ![2, 5, 0, 4, 3, 1],
    ![3, 2, 1, 0, 5, 4],
    ![3, 4, 5, 0, 1, 2],
    ![3, 5, 4, 0, 2, 1],
    ![4, 2, 1, 5, 0, 3],
    ![4, 3, 5, 1, 0, 2],
    ![4, 5, 3, 2, 0, 1],
    ![5, 2, 1, 4, 3, 0],
    ![5, 3, 4, 1, 2, 0],
    ![5, 4, 3, 2, 1, 0]]

/-- Each row of the table is an involution. -/
theorem table_table : ∀ k i, table k (table k i) = i := by decide

/-- No row of the table has a fixed point. -/
theorem table_ne : ∀ k i, table k i ≠ i := by decide

/-- The `k`-th linear chord diagram with three chords. -/
def dia (k : Fin 15) : LinearChordDiagram := ofSix (table k) (table_table k) (table_ne k)

set_option synthInstance.maxSize 2000 in
set_option synthInstance.maxHeartbeats 400000 in
/-- An involution of six points without fixed points, given by its six values, is a row of the
table. -/
theorem table_cases : ∀ a₀ : Fin 6, a₀ ≠ 0 →
    ∀ a₁ : Fin 6, a₁ ≠ 1 ∧ (a₁ = 0 ↔ a₀ = 1) →
    ∀ a₂ : Fin 6, a₂ ≠ 2 ∧ (a₂ = 0 ↔ a₀ = 2) ∧ (a₂ = 1 ↔ a₁ = 2) →
    ∀ a₃ : Fin 6, a₃ ≠ 3 ∧ (a₃ = 0 ↔ a₀ = 3) ∧ (a₃ = 1 ↔ a₁ = 3) ∧ (a₃ = 2 ↔ a₂ = 3) →
    ∀ a₄ : Fin 6, a₄ ≠ 4 ∧ (a₄ = 0 ↔ a₀ = 4) ∧ (a₄ = 1 ↔ a₁ = 4) ∧ (a₄ = 2 ↔ a₂ = 4) ∧
      (a₄ = 3 ↔ a₃ = 4) →
    ∀ a₅ : Fin 6, a₅ ≠ 5 ∧ (a₅ = 0 ↔ a₀ = 5) ∧ (a₅ = 1 ↔ a₁ = 5) ∧ (a₅ = 2 ↔ a₂ = 5) ∧
      (a₅ = 3 ↔ a₃ = 5) ∧ (a₅ = 4 ↔ a₄ = 5) →
    ∃ k, table k = ![a₀, a₁, a₂, a₃, a₄, a₅] := by
  decide +kernel

/-- The partner of an endpoint of a linear diagram with three chords is one of its six
endpoints. -/
theorem pair_lt_six {D : LinearChordDiagram} (hD : D.degree = 3) {i : ℕ} (hi : i < 6) :
    D.pair i < 6 := by
  by_contra h
  have e := (D.pair_eq_self (D.pair i)).2 (by omega)
  rw [D.pair_pair] at e
  have := (D.pair_eq_self i).1 e.symm
  omega

/-- Two linear diagrams with three chords are equal if the partners of their six endpoints
agree. -/
theorem ext_six {D E : LinearChordDiagram} (hD : D.degree = 3) (hE : E.degree = 3)
    (h : ∀ i < 6, D.pair i = E.pair i) : D = E := by
  ext k
  · rw [hD, hE]
  · rcases Nat.lt_or_ge k 6 with hk | hk
    · exact h k hk
    · rw [(D.pair_eq_self k).2 (by omega), (E.pair_eq_self k).2 (by omega)]

/-- Every linear chord diagram with three chords is one of the fifteen. -/
theorem exists_eq_dia (D : LinearChordDiagram) (hD : D.degree = 3) : ∃ k, D = dia k := by
  let f : Fin 6 → Fin 6 := fun i => ⟨D.pair i, pair_lt_six hD i.2⟩
  have hf : ∀ i, f (f i) = i := fun i => Fin.ext (D.pair_pair i)
  have hne : ∀ i, f i ≠ i := fun i h =>
    absurd ((D.pair_eq_self i).1 (congrArg Fin.val h)) (by have := i.2; omega)
  have hsym : ∀ i j, f j = i ↔ f i = j := fun i j =>
    ⟨fun h => by rw [← h, hf], fun h => by rw [← h, hf]⟩
  obtain ⟨k, hk⟩ := table_cases (f 0) (hne 0) (f 1) ⟨hne 1, hsym 0 1⟩ (f 2)
    ⟨hne 2, hsym 0 2, hsym 1 2⟩ (f 3) ⟨hne 3, hsym 0 3, hsym 1 3, hsym 2 3⟩ (f 4)
    ⟨hne 4, hsym 0 4, hsym 1 4, hsym 2 4, hsym 3 4⟩ (f 5)
    ⟨hne 5, hsym 0 5, hsym 1 5, hsym 2 5, hsym 3 5, hsym 4 5⟩
  have hkf : table k = f := hk.trans (by funext i; fin_cases i <;> rfl)
  refine ⟨k, ext_six hD rfl fun i hi => ?_⟩
  change D.pair i = if h : i < 6 then (table k ⟨i, h⟩ : ℕ) else i
  rw [dif_pos hi, hkf]

/-- The index of the diagram cut one endpoint later. -/
def rot : Fin 15 → Fin 15 := ![12, 13, 14, 5, 8, 11, 2, 7, 10, 1, 4, 9, 0, 3, 6]

/-- The partner map of `dia (rot k)` is that of `dia k` with the endpoints shifted by one. -/
theorem dia_rot_pair : ∀ k : Fin 15, ∀ i < 6,
    (dia (rot k)).pair i = ((dia k).pair ((i + 1) % 6) + 5) % 6 := by
  decide +kernel

/-- `dia (rot k)` is `dia k` cut one endpoint later. -/
theorem isRotation_dia (k : Fin 15) : IsCutShift (dia k) (dia (rot k)) :=
  ⟨rfl, fun i hi => dia_rot_pair k i hi⟩

/-- A diagram cut one endpoint later than `dia k` is `dia (rot k)`. -/
theorem eq_dia_rot {k : Fin 15} {E : LinearChordDiagram} (h : IsCutShift (dia k) E) :
    E = dia (rot k) :=
  ext_six h.1 rfl fun i hi => (h.2 i hi).trans (dia_rot_pair k i hi).symm

/-- The cuts of one chord diagram close up to it. -/
theorem mk_dia_iterate_rot (k : Fin 15) (m : ℕ) :
    ChordDiagram.mk (dia (rot^[m] k)) = ChordDiagram.mk (dia k) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    exact (Quot.sound (isRotation_dia _)).symm.trans ih

/-- Three chords side by side: `{0, 1}, {2, 3}, {4, 5}`. -/
def petals : LinearChordDiagram := dia 0

/-- Two nested chords and a chord beside them: `{0, 3}, {1, 2}, {4, 5}`; on the circle, three
parallel chords. -/
def nestIsolated : LinearChordDiagram := dia 6

/-- Two crossed chords and a chord beside them: `{0, 2}, {1, 5}, {3, 4}`. -/
def crossIsolated : LinearChordDiagram := dia 5

/-- The same chord diagram cut elsewhere: `{0, 2}, {1, 3}, {4, 5}`. -/
def crossIsolatedRotated : LinearChordDiagram := dia 3

/-- Three chords of which the third crosses the other two: `{0, 4}, {1, 3}, {2, 5}`. -/
def chain : LinearChordDiagram := dia 10

/-- The diagram `chain` cut one endpoint earlier: `{0, 3}, {1, 5}, {2, 4}`. -/
def chainRotated : LinearChordDiagram := dia 8

/-- Three chords that cross one another: `{0, 3}, {1, 4}, {2, 5}`. -/
def triangle : LinearChordDiagram := dia 7

/-- The index of a fixed cut of the chord diagram of `dia k`. -/
def rep : Fin 15 → Fin 15 := ![0, 5, 6, 5, 10, 5, 6, 7, 10, 5, 10, 5, 0, 5, 6]

/-- Each of the fifteen diagrams becomes its fixed cut after at most five shifts. -/
theorem exists_iterate_rot : ∀ k : Fin 15, ∃ m < 6, rot^[m] k = rep k := by decide +kernel

/-- There are five fixed cuts. -/
theorem rep_cases : ∀ k : Fin 15, rep k = 0 ∨ rep k = 6 ∨ rep k = 5 ∨ rep k = 10 ∨ rep k = 7 := by
  decide

/-- **The five chord diagrams with three chords.** Every linear diagram with three chords closes
up to three chords side by side, three parallel chords, a crossed pair with a chord beside it,
the chain or the triangle. -/
theorem mk_cases (D : LinearChordDiagram) (hD : D.degree = 3) :
    ChordDiagram.mk D = .mk petals ∨ ChordDiagram.mk D = .mk nestIsolated ∨
      ChordDiagram.mk D = .mk crossIsolated ∨ ChordDiagram.mk D = .mk chain ∨
      ChordDiagram.mk D = .mk triangle := by
  obtain ⟨k, rfl⟩ := exists_eq_dia D hD
  obtain ⟨m, -, hm⟩ := exists_iterate_rot k
  have h := mk_dia_iterate_rot k m
  rw [hm] at h
  rcases rep_cases k with e | e | e | e | e <;> rw [e] at h
  exacts [Or.inl h.symm, Or.inr (Or.inl h.symm), Or.inr (Or.inr (Or.inl h.symm)),
    Or.inr (Or.inr (Or.inr (Or.inl h.symm))), Or.inr (Or.inr (Or.inr (Or.inr h.symm)))]

/-- The number of pairs of crossing chords, for the partner map `p` of a linear diagram with at
most three chords: the pairs of endpoints `i < j` with `j < p i < p j`. -/
def crossCount (p : ℕ → ℕ) : ℕ :=
  ((Finset.range 6 ×ˢ Finset.range 6).filter fun x => x.1 < x.2 ∧ x.2 < p x.1 ∧ p x.1 < p x.2).card

/-- Shifting the endpoints of one of the fifteen diagrams keeps the number of crossings. -/
theorem crossCount_dia_rot : ∀ k : Fin 15,
    crossCount (dia (rot k)).pair = crossCount (dia k).pair := by
  decide +kernel

/-- Cutting the circle elsewhere does not change the number of crossings. -/
theorem crossCount_eq_of_isRotation {D E : LinearChordDiagram} (h : IsCutShift D E)
    (hD : D.degree = 3) : crossCount E.pair = crossCount D.pair := by
  obtain ⟨k, rfl⟩ := exists_eq_dia D hD
  rw [eq_dia_rot h]
  exact crossCount_dia_rot k

/-- The number of pairs of crossing chords of a chord diagram with three chords; `0` on the chord
diagrams of the other orders. -/
def crossings : ChordDiagram → ℕ :=
  Quot.lift (fun D => if D.degree = 3 then crossCount D.pair else 0) fun D E h => by
    by_cases hD : D.degree = 3
    · rw [if_pos hD, if_pos (h.1.trans hD), crossCount_eq_of_isRotation h hD]
    · rw [if_neg hD, if_neg fun hE => hD (h.1.symm.trans hE)]

/-- The number of crossings of the closure of a linear diagram with three chords. -/
theorem crossings_mk {D : LinearChordDiagram} (hD : D.degree = 3) :
    crossings (.mk D) = crossCount D.pair := if_pos hD

/-- Three chords side by side do not cross. -/
theorem crossings_petals : crossings (.mk petals) = 0 := by decide +kernel

/-- Three parallel chords do not cross. -/
theorem crossings_nestIsolated : crossings (.mk nestIsolated) = 0 := by decide +kernel

/-- The crossed pair with a chord beside it has one crossing. -/
theorem crossings_crossIsolated : crossings (.mk crossIsolated) = 1 := by decide +kernel

/-- The chain has two crossings. -/
theorem crossings_chain : crossings (.mk chain) = 2 := by decide +kernel

/-- The triangle has three crossings. -/
theorem crossings_triangle : crossings (.mk triangle) = 3 := by decide +kernel

/-- The partner map of the second diagram of a four-term quadruple: the endpoints `a - 1` and
`a` of `p` change places. -/
def swapAt (p : ℕ → ℕ) (a : ℕ) : ℕ → ℕ :=
  fun i => Equiv.swap (a - 1) a (p (Equiv.swap (a - 1) a i))

/-- The partner map of the third diagram of a four-term quadruple: the endpoint `a - 1` of `p`
moves to the place `b - 1`. -/
def moveTo (p : ℕ → ℕ) (a b : ℕ) : ℕ → ℕ :=
  fun i => (fun j => if j = a - 1 then b - 1 else if a ≤ j ∧ j < b then j - 1 else j)
    (p (if i = b - 1 then a - 1 else if a - 1 ≤ i ∧ i < b - 1 then i + 1 else i))

/-- The numbers of crossings `c₁, c₂, c₃, c₄` of the diagrams of a four-term quadruple of order
three: either they cancel in the relator, or the quadruple is made of two chains, the triangle
and the crossed pair with a chord beside it. -/
def CrossPattern (c₁ c₂ c₃ c₄ : ℕ) : Prop :=
  c₂ = c₃ ∧ c₄ = c₁ ∨ c₁ = 2 ∧ c₃ = 2 ∧ (c₂ = 1 ∧ c₄ = 3 ∨ c₂ = 3 ∧ c₄ = 1) ∨
    c₂ = 2 ∧ c₄ = 2 ∧ (c₁ = 1 ∧ c₃ = 3 ∨ c₁ = 3 ∧ c₃ = 1)

/-- The pattern is decidable. -/
instance (c₁ c₂ c₃ c₄ : ℕ) : Decidable (CrossPattern c₁ c₂ c₃ c₄) :=
  inferInstanceAs (Decidable (c₂ = c₃ ∧ c₄ = c₁ ∨
    c₁ = 2 ∧ c₃ = 2 ∧ (c₂ = 1 ∧ c₄ = 3 ∨ c₂ = 3 ∧ c₄ = 1) ∨
    c₂ = 2 ∧ c₄ = 2 ∧ (c₁ = 1 ∧ c₃ = 3 ∨ c₁ = 3 ∧ c₃ = 1)))

/-- The pattern holds for each of the fifteen diagrams and each place `a` of a chord `{a, b}`,
`0 < a < b`, with the partner maps that the definition of a four-term quadruple prescribes. -/
theorem crossCount_fourTerm_table : ∀ k : Fin 15, ∀ a < 6, 0 < a → a < (dia k).pair a →
    CrossPattern (crossCount (dia k).pair) (crossCount (swapAt (dia k).pair a))
      (crossCount (moveTo (dia k).pair a ((dia k).pair a)))
      (crossCount (swapAt (moveTo (dia k).pair a ((dia k).pair a)) ((dia k).pair a))) := by
  decide +kernel

/-- The numbers of crossings of the diagrams of a four-term quadruple of order three. -/
theorem crossCount_fourTerm {D₁ D₂ D₃ D₄ : LinearChordDiagram} (h : IsFourTerm D₁ D₂ D₃ D₄)
    (hD : D₁.degree = 3) :
    CrossPattern (crossCount D₁.pair) (crossCount D₂.pair) (crossCount D₃.pair)
      (crossCount D₄.pair) := by
  obtain ⟨k, rfl⟩ := exists_eq_dia D₁ hD
  obtain ⟨-, -, -, a, b, ha, hab, hb, h2, h3, h4⟩ := h
  have ha6 : a < 6 := by
    by_contra hge
    have := ((dia k).pair_eq_self a).2 (show 2 * 3 ≤ a by omega)
    omega
  subst hb
  have e2 : D₂.pair = swapAt (dia k).pair a := funext h2
  have e3 : D₃.pair = moveTo (dia k).pair a ((dia k).pair a) := funext h3
  have e4 : D₄.pair = swapAt D₃.pair ((dia k).pair a) := funext h4
  rw [e4, e3, e2]
  exact crossCount_fourTerm_table k a ha6 ha hab

/-- **The four-term relations of order three in terms of crossings.** A function `g` of the
number of crossings with `g 1 + g 3 = g 2 + g 2` takes values with alternating sum zero on every
four-term quadruple of linear diagrams with three chords. -/
theorem crossings_fourTerm {A : Type*} [AddCommGroup A] (g : ℕ → A) (hg : g 1 + g 3 = g 2 + g 2)
    {D₁ D₂ D₃ D₄ : LinearChordDiagram} (h : IsFourTerm D₁ D₂ D₃ D₄) (hD : D₁.degree = 3) :
    g (crossings (.mk D₂)) - g (crossings (.mk D₁)) + g (crossings (.mk D₄)) -
      g (crossings (.mk D₃)) = 0 := by
  rw [crossings_mk hD, crossings_mk (h.1.trans hD), crossings_mk (h.2.1.trans hD),
    crossings_mk (h.2.2.1.trans hD)]
  have h3 : g 3 = g 2 + g 2 - g 1 := by rw [← hg]; abel
  rcases crossCount_fourTerm h hD with ⟨e1, e2⟩ | ⟨e1, e2, ⟨e3, e4⟩ | ⟨e3, e4⟩⟩ |
    ⟨e1, e2, ⟨e3, e4⟩ | ⟨e3, e4⟩⟩
  · rw [e1, e2]; abel
  all_goals rw [e1, e2, e3, e4, h3]; abel

/-- For linear diagrams with three chords the conditions of a four-term quadruple need only be
checked at the six endpoints. -/
theorem isFourTerm_of_forall_lt_six {D₁ D₂ D₃ D₄ : LinearChordDiagram} (h₁ : D₁.degree = 3)
    (h₂ : D₂.degree = 3) (h₃ : D₃.degree = 3) (h₄ : D₄.degree = 3) {a : ℕ} (ha : 0 < a)
    (hab : a < D₁.pair a) (e₂ : ∀ i < 6, D₂.pair i = swapAt D₁.pair a i)
    (e₃ : ∀ i < 6, D₃.pair i = moveTo D₁.pair a (D₁.pair a) i)
    (e₄ : ∀ i < 6, D₄.pair i = swapAt D₃.pair (D₁.pair a) i) : IsFourTerm D₁ D₂ D₃ D₄ := by
  have ha6 : a < 6 := by
    by_contra hge
    have := (D₁.pair_eq_self a).2 (by omega)
    omega
  have hb6 := pair_lt_six h₁ ha6
  have out : ∀ {D : LinearChordDiagram}, D.degree = 3 → ∀ {i : ℕ}, 6 ≤ i → D.pair i = i :=
    fun {D} hD {i} hi => (D.pair_eq_self i).2 (by omega)
  refine ⟨h₂.trans h₁.symm, h₃.trans h₁.symm, h₄.trans h₁.symm, a, D₁.pair a, ha, hab, rfl,
    fun i => ?_, fun i => ?_, fun i => ?_⟩ <;> rcases Nat.lt_or_ge i 6 with hi | hi
  · exact e₂ i hi
  · have hs : Equiv.swap (a - 1) a i = i := Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)
    rw [out h₂ hi, hs, out h₁ hi, hs]
  · exact e₃ i hi
  · rw [out h₃ hi, if_neg (by omega), if_neg (by omega), out h₁ hi]
    simp only
    rw [if_neg (by omega), if_neg (by omega)]
  · exact e₄ i hi
  · have hs : Equiv.swap (D₁.pair a - 1) (D₁.pair a) i = i :=
      Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)
    rw [out h₄ hi, hs, out h₃ hi, hs]

/-- A four-term quadruple of order three, with the chord `{1, 3}` fixed and the endpoint `0`
moving: the chain, the triangle, the chain again (cut elsewhere) and the crossed pair with a
chord beside it. -/
theorem isFourTerm_chain : IsFourTerm chain triangle chainRotated crossIsolated :=
  isFourTerm_of_forall_lt_six rfl rfl rfl rfl (a := 1) (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

/-- A four-term quadruple of order three, with the chord `{2, 3}` fixed and the endpoint `1`
moving: three chords side by side, twice the crossed pair with a chord beside it, and three
parallel chords. -/
theorem isFourTerm_petals :
    IsFourTerm petals crossIsolatedRotated crossIsolatedRotated nestIsolated :=
  isFourTerm_of_forall_lt_six rfl rfl rfl rfl (a := 2) (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

/-- `chain` is `chainRotated` cut one endpoint later. -/
theorem isRotation_chainRotated : IsCutShift chainRotated chain := isRotation_dia 8

end ChordDiagramOrderThree
