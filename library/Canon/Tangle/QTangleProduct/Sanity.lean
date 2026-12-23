/-
Tests of `TangleB.QDiagram.IsProduct`, the product of q-tangle diagrams: a cap on top of a cup,
a change of parentheses on top of three strands, a crossing on top of the opposite crossing; two
q-tangle diagrams whose tangles can be stacked and whose words differ by their parentheses only,
which have no product; the product exists exactly when the words agree and the tangles can be
stacked; its general position, its words, its uniqueness, associativity, the units, the crossings
of its diagram and their signs; the q-tangle diagrams over a given tangle.
-/
import Canon.Tangle.QTangleProduct
import Canon.Tangle.Elementary
import Canon.Lemmas.NonAssocWord
import Canon.Lemmas.Tangle.ProductGeneric
import Canon.Lemmas.Tangle.ProductWords
import Canon.Lemmas.Tangle.ElementaryWords
import Canon.Lemmas.Tangle.WordExamples
import Canon.Lemmas.Tangle.MarkedExamples
import Canon.Lemmas.Tangle.FramedRound
import Canon.Lemmas.Tangle.IdentityLaw
import Canon.Lemmas.Tangle.CarrierReparam
import Canon.Lemmas.Tangle.DiagramExamples

namespace TangleB.QDiagramSanity

open NonAssocWord

variable {a c a₁ c₁ a₂ c₂ a₃ c₃ : ℕ}

/-! ### The q-tangle diagrams over a tangle -/

/-- The q-tangle diagram made of a tangle in generic position and two words over its
words of signs. -/
def ofTangle (T : TangleB a c) (u v : NonAssocWord Bool) (h : IsQDiagram T u v) : QDiagram a c :=
  ⟨(T, u, v), h⟩

/-- The two parenthesisations of a word of three letters are different. -/
theorem mul_mul_ne_mul_mul (x y z : Bool) : of x * of y * of z ≠ of x * (of y * of z) := by
  intro h
  have h' := WithOne.coe_injective h
  cases h'

/-- The tangle of a q-tangle diagram is in generic position, and its words of signs on the top
and on the bottom line are read off the two non-associative words by erasing the parentheses. -/
theorem words_of_qDiagram (D : QDiagram a c) :
    D.tangle.HasGenericProjection ∧
      FreeMonoid.toList (toFreeMonoid D.topParen) = D.tangle.topWord ∧
      FreeMonoid.toList (toFreeMonoid D.botParen) = D.tangle.botWord :=
  D.2

/-- A tangle underlies a q-tangle diagram exactly when it is in generic position, that is, when
it has a plane diagram. -/
theorem exists_tangle_eq_iff (T : TangleB a c) :
    (∃ D : QDiagram a c, D.tangle = T) ↔ T.HasGenericProjection := by
  constructor
  · rintro ⟨D, rfl⟩
    exact D.2.1
  · intro h
    obtain ⟨u, hu⟩ := exists_toList_toFreeMonoid_eq T.topWord
    obtain ⟨v, hv⟩ := exists_toList_toFreeMonoid_eq T.botWord
    exact ⟨ofTangle T u v ⟨h, hu, hv⟩, rfl⟩

/-- The strand with a cusp, whose projection is not generic, underlies no q-tangle diagram. -/
theorem not_exists_tangle_eq_cuspTangle : ¬ ∃ D : QDiagram 1 0, D.tangle = cuspTangle := by
  rintro ⟨D, hD⟩
  have h := D.2.1
  have hD' : D.1.1 = cuspTangle := hD
  rw [hD'] at h
  refine h.1 (cuspTangle.arc 0 (1 / 2), deriv (cuspTangle.arc 0) (1 / 2))
    (Or.inl ⟨0, 1 / 2, ⟨by norm_num, by norm_num⟩, rfl⟩) ?_
  show proj (deriv cuspArc (1 / 2)) = 0
  rw [deriv_cuspArc_half]
  rfl

/-- The words of a q-tangle diagram over a cap: the cap has no end point on the top line, so the
top word is the empty word, and the bottom word has the two letters `+ -` of its end points. -/
theorem paren_of_tangle_eq_cap (D : QDiagram 1 0)
    (hD : D.tangle = halfCircleCap 2 1 1 (1 / 2) false (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)) :
    D.topParen = 1 ∧ FreeMonoid.toList (toFreeMonoid D.botParen) = [true, false] := by
  obtain ⟨-, ht, hb⟩ := D.2
  have hD' : D.1.1 = halfCircleCap 2 1 1 (1 / 2) false (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) := hD
  rw [hD', topWord_halfCircleCap] at ht
  rw [hD', botWord_halfCircleCap] at hb
  exact ⟨eq_one_of_toList_toFreeMonoid_eq_nil ht, hb⟩

/-- The words are data: three parallel strands directed downwards carry the parenthesisations
`((+ +) +)` and `(+ (+ +))` on their top line, in two different q-tangle diagrams over the same
tangle. -/
theorem exists_topParen_ne :
    ∃ D D' : QDiagram 3 0, D.tangle = strands [true, true, true] ∧
      D'.tangle = strands [true, true, true] ∧ D.topParen = of true * of true * of true ∧
      D'.topParen = of true * (of true * of true) ∧ D.botParen = D'.botParen ∧ D ≠ D' := by
  have hg := hasGenericProjection_strands [true, true, true]
  refine ⟨ofTangle (strands [true, true, true]) (of true * of true * of true)
      (of true * of true * of true) ⟨hg, (strands_topWord _).symm, (strands_botWord _).symm⟩,
    ofTangle (strands [true, true, true]) (of true * (of true * of true))
      (of true * of true * of true) ⟨hg, (strands_topWord _).symm, (strands_botWord _).symm⟩,
    rfl, rfl, rfl, rfl, rfl, fun h => ?_⟩
  exact mul_mul_ne_mul_mul true true true (congrArg QDiagram.topParen h)

/-! ### Products: examples -/

/-- A product of the tangles of two q-tangle diagrams whose words match, with the top
word of the first and the bottom word of the second, is a q-tangle diagram and a product of the
two. -/
theorem exists_isProduct_of_tangle {m n : ℕ} (D₁ : QDiagram a₁ c₁) (D₂ : QDiagram a₂ c₂)
    (hw : D₁.botParen = D₂.topParen) {T : TangleB m n}
    (hT : TangleB.IsProduct D₁.tangle D₂.tangle T) :
    ∃ D : QDiagram m n, D.tangle = T ∧ D₁.IsProduct D₂ D :=
  ⟨ofTangle T D₁.topParen D₂.botParen
      ⟨hT.hasGenericProjection D₁.2.1 D₂.2.1, D₁.2.2.1.trans hT.topWord_eq.symm,
        D₂.2.2.2.trans hT.botWord_eq.symm⟩,
    rfl, hw, hT, rfl, rfl⟩

/-- A closed circle as a product.  The upper half circle, with the empty word on its top line
and the word `(+ -)` on its bottom line, on top of the lower half circle, with the word `(+ -)`
on its top line and the empty word on its bottom line, is the round circle with empty words. -/
theorem exists_isProduct_cap_cup :
    ∃ (D₁ D₂ : QDiagram 1 0) (D : QDiagram 0 1),
      D₁.tangle = halfCircleCap 2 1 1 (1 / 2) false (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) ∧
      D₁.topParen = 1 ∧ D₁.botParen = of true * of false ∧
      D₂.tangle = halfCircleCup 2 1 1 (1 / 2) true (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) ∧
      D₂.topParen = of true * of false ∧ D₂.botParen = 1 ∧
      D₁.IsProduct D₂ D ∧ D.topParen = 1 ∧ D.botParen = 1 ∧
      D.tangle = roundCircle 2 (1 + 1) 1 1 (1 / 2) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) := by
  have hg := hasGenericProjection_roundCircle 2 (1 + 1) 1 1 (1 / 2) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have hP := isProduct_halfCircles
  obtain ⟨D, hD, hprod⟩ := exists_isProduct_of_tangle
    (ofTangle _ 1 (of true * of false)
      ⟨hP.hasGenericProjection_left hg, by rw [topWord_halfCircleCap]; rfl,
        by rw [botWord_halfCircleCap]; rfl⟩)
    (ofTangle _ (of true * of false) 1
      ⟨hP.hasGenericProjection_right hg, by rw [topWord_halfCircleCup]; rfl,
        by rw [botWord_halfCircleCup]; rfl⟩) rfl hP
  exact ⟨_, _, D, rfl, rfl, rfl, rfl, rfl, rfl, hprod, hprod.2.2.1, hprod.2.2.2, hD⟩

/-- A change of parentheses as a product.  Three parallel strands directed downwards with the
word `(+ (+ +))` on the top line and `((+ +) +)` on the bottom line, on top of the same strands
with the word `((+ +) +)` on both lines, have a product; it carries `(+ (+ +))` on the top line
and `((+ +) +)` on the bottom line and its tangle is isotopic to the three strands; and it is not
a product of the two factors in the other order. -/
theorem exists_isProduct_reparenthesize :
    ∃ D₁ D₂ D : QDiagram 3 0,
      D₁.tangle = strands [true, true, true] ∧ D₂.tangle = strands [true, true, true] ∧
      D₁.topParen = of true * (of true * of true) ∧
      D₁.botParen = of true * of true * of true ∧
      D₂.topParen = of true * of true * of true ∧
      D₂.botParen = of true * of true * of true ∧
      D₁.IsProduct D₂ D ∧ D.topParen = of true * (of true * of true) ∧
      D.botParen = of true * of true * of true ∧
      D.tangle.IsotopicB (strands [true, true, true]) ∧ ¬ D₂.IsProduct D₁ D := by
  have hg := hasGenericProjection_strands [true, true, true]
  obtain ⟨T, hT, hiso⟩ := exists_isProduct_strands_isotopic [true, true, true]
  obtain ⟨D, hD, hprod⟩ := exists_isProduct_of_tangle
    (ofTangle (strands [true, true, true]) (of true * (of true * of true))
      (of true * of true * of true) ⟨hg, (strands_topWord _).symm, (strands_botWord _).symm⟩)
    (ofTangle (strands [true, true, true]) (of true * of true * of true)
      (of true * of true * of true) ⟨hg, (strands_topWord _).symm, (strands_botWord _).symm⟩)
    rfl hT
  refine ⟨_, _, D, rfl, rfl, rfl, rfl, rfl, rfl, hprod, hprod.2.2.1, hprod.2.2.2, ?_, fun h => ?_⟩
  · rw [hD]
    exact hiso
  · exact mul_mul_ne_mul_mul true true true h.1

/-- The words must agree with their parentheses.  Three parallel strands directed downwards
with the word `((+ +) +)` on the bottom line and the same strands with the word `(+ (+ +))` on
the top line are q-tangle diagrams whose tangles have a product and whose words have the same
signs, but they have no product, with any numbers of components. -/
theorem exists_not_isProduct_of_paren_ne :
    ∃ D₁ D₂ : QDiagram 3 0,
      D₁.tangle = strands [true, true, true] ∧ D₂.tangle = strands [true, true, true] ∧
      D₁.botParen = of true * of true * of true ∧
      D₂.topParen = of true * (of true * of true) ∧
      (∃ T : TangleB 3 0, TangleB.IsProduct D₁.tangle D₂.tangle T) ∧
      ∀ (m n : ℕ) (D : QDiagram m n), ¬ D₁.IsProduct D₂ D := by
  have hg := hasGenericProjection_strands [true, true, true]
  obtain ⟨T, hT, -⟩ := exists_isProduct_strands_isotopic [true, true, true]
  exact ⟨ofTangle (strands [true, true, true]) (of true * of true * of true)
      (of true * of true * of true) ⟨hg, (strands_topWord _).symm, (strands_botWord _).symm⟩,
    ofTangle (strands [true, true, true]) (of true * (of true * of true))
      (of true * of true * of true) ⟨hg, (strands_topWord _).symm, (strands_botWord _).symm⟩,
    rfl, rfl, rfl, rfl, ⟨T, hT⟩, fun m n D h => mul_mul_ne_mul_mul true true true h.1⟩

/-- A crossing on top of the opposite crossing.  The crossing `X₊` or `X₋` of two strands
directed upwards, with the word `(- -)` on both lines, has a product with the opposite crossing
with the same words; the product carries `(- -)` on both lines, and its tangle is isotopic to
two vertical strands. -/
theorem exists_isProduct_crossings (pos : Bool) :
    ∃ D₁ D₂ D : QDiagram 2 0,
      D₁.tangle = crossing pos true true ∧ D₂.tangle = crossing (!pos) true true ∧
      D₁.topParen = of false * of false ∧ D₁.botParen = of false * of false ∧
      D₂.topParen = of false * of false ∧ D₂.botParen = of false * of false ∧
      D₁.IsProduct D₂ D ∧ D.topParen = of false * of false ∧
      D.botParen = of false * of false ∧ D.tangle.IsotopicB (strands [false, false]) := by
  obtain ⟨D, hD, hprod⟩ := exists_isProduct_of_tangle
    (ofTangle (crossing pos true true) (of false * of false) (of false * of false)
      ⟨hasGenericProjection_crossing_directed pos true true,
        (crossing_topWord pos true true).symm, (crossing_botWord pos true true).symm⟩)
    (ofTangle (crossing (!pos) true true) (of false * of false) (of false * of false)
      ⟨hasGenericProjection_crossing_directed (!pos) true true,
        (crossing_topWord (!pos) true true).symm, (crossing_botWord (!pos) true true).symm⟩)
    rfl (isProduct_doubleCrossing pos)
  refine ⟨_, _, D, rfl, rfl, rfl, rfl, rfl, rfl, hprod, hprod.2.2.1, hprod.2.2.2, ?_⟩
  rw [hD]
  exact isotopic_doubleCrossing pos

/-! ### Products: properties -/

/-- Two q-tangle diagrams have a product exactly when the word on the bottom line of the first
is the word on the top line of the second, with its parentheses, and the tangle of the first can
be put on top of the tangle of the second: the stacked tangle is then in generic position and
carries the words of the product. -/
theorem exists_isProduct_iff (D₁ : QDiagram a₁ c₁) (D₂ : QDiagram a₂ c₂) :
    (∃ (m n : ℕ) (D : QDiagram m n), D₁.IsProduct D₂ D) ↔
      D₁.botParen = D₂.topParen ∧
        ∃ (m n : ℕ) (T : TangleB m n), TangleB.IsProduct D₁.tangle D₂.tangle T := by
  constructor
  · rintro ⟨m, n, D, hw, hT, -⟩
    exact ⟨hw, m, n, D.tangle, hT⟩
  · rintro ⟨hw, m, n, T, hT⟩
    obtain ⟨D, -, hD⟩ := exists_isProduct_of_tangle D₁ D₂ hw hT
    exact ⟨m, n, D, hD⟩

/-- A product of q-tangle diagrams is a product of tangle diagrams: the tangles of the two factors
and the tangle of the product are in generic position, so that each of the three has a plane
diagram. -/
theorem isProduct_hasGenericProjection {m n : ℕ} {D₁ : QDiagram a₁ c₁} {D₂ : QDiagram a₂ c₂}
    {D : QDiagram m n} (_h : D₁.IsProduct D₂ D) :
    D₁.tangle.HasGenericProjection ∧ D₂.tangle.HasGenericProjection ∧
      D.tangle.HasGenericProjection :=
  ⟨D₁.2.1, D₂.2.1, D.2.1⟩

/-- The words of a product: on the top line it has the signs of the first factor, on the bottom
line those of the second, and the signs of the two factors agree on the line where they are
joined. -/
theorem isProduct_words {m n : ℕ} {D₁ : QDiagram a₁ c₁} {D₂ : QDiagram a₂ c₂} {D : QDiagram m n}
    (h : D₁.IsProduct D₂ D) :
    FreeMonoid.toList (toFreeMonoid D.topParen) = D₁.tangle.topWord ∧
      FreeMonoid.toList (toFreeMonoid D.botParen) = D₂.tangle.botWord ∧
      D₁.tangle.botWord = D₂.tangle.topWord :=
  ⟨D.2.2.1.trans h.2.1.topWord_eq, D.2.2.2.trans h.2.1.botWord_eq, h.2.1.botWord_eq_topWord⟩

/-- The product is unique: two products of the same factors, with the same numbers of
components, carry the same words, and their tangles are reparametrisations of each other. -/
theorem isProduct_unique {m n : ℕ} {D₁ : QDiagram a₁ c₁} {D₂ : QDiagram a₂ c₂}
    {D D' : QDiagram m n} (h : D₁.IsProduct D₂ D) (h' : D₁.IsProduct D₂ D') :
    D.topParen = D'.topParen ∧ D.botParen = D'.botParen ∧ D.tangle.IsReparam D'.tangle := by
  obtain ⟨hw, hh, hc⟩ := h.2.1.unique h'.2.1
  exact ⟨h.2.2.1.trans h'.2.2.1.symm, h.2.2.2.trans h'.2.2.2.symm,
    isReparam_of_orientedCarrier_eq hw hh hc⟩

/-- The product depends on the q-tangle diagrams only: a q-tangle diagram with the words of a
product whose tangle is a reparametrisation of the tangle of the product is a product of the same
factors. -/
theorem isProduct_of_isReparam {m n : ℕ} {D₁ : QDiagram a₁ c₁} {D₂ : QDiagram a₂ c₂}
    {D D' : QDiagram m n} (h : D₁.IsProduct D₂ D) (ht : D'.topParen = D.topParen)
    (hb : D'.botParen = D.botParen) (hr : D.tangle.IsReparam D'.tangle) : D₁.IsProduct D₂ D' :=
  ⟨h.1, (isProduct_congr (IsReparam.refl _) (IsReparam.refl _) hr).1 h.2.1, ht.trans h.2.2.1,
    hb.trans h.2.2.2⟩

/-- The product is associative. -/
theorem isProduct_assoc {a₁₂ c₁₂ a₂₃ c₂₃ m n : ℕ} {D₁ : QDiagram a₁ c₁} {D₂ : QDiagram a₂ c₂}
    {D₃ : QDiagram a₃ c₃} {D₁₂ : QDiagram a₁₂ c₁₂} {D₂₃ : QDiagram a₂₃ c₂₃} {D : QDiagram m n}
    (h₁₂ : D₁.IsProduct D₂ D₁₂) (h₂₃ : D₂.IsProduct D₃ D₂₃) :
    D₁₂.IsProduct D₃ D ↔ D₁.IsProduct D₂₃ D := by
  constructor
  · rintro ⟨-, hT, ht, hb⟩
    exact ⟨h₁₂.1.trans h₂₃.2.2.1.symm, (h₁₂.2.1.assoc h₂₃.2.1).1 hT, ht.trans h₁₂.2.2.1,
      hb.trans h₂₃.2.2.2.symm⟩
  · rintro ⟨-, hT, ht, hb⟩
    exact ⟨h₁₂.2.2.2.trans h₂₃.1, (h₁₂.2.1.assoc h₂₃.2.1).2 hT, ht.trans h₁₂.2.2.1.symm,
      hb.trans h₂₃.2.2.2⟩

/-- Parallel strands with the same word on both lines are units of the product, up to isotopy:
a product with such a q-tangle diagram, put under or on top of a q-tangle diagram `D`, carries
the words of `D`, and its tangle is isotopic to the tangle of `D`. -/
theorem isProduct_strands {w : List Bool} {D P : QDiagram a c} {E : QDiagram w.length 0}
    (hE : E.tangle = strands w) (hw : E.topParen = E.botParen) :
    (D.IsProduct E P → P.topParen = D.topParen ∧ P.botParen = D.botParen ∧
        P.tangle.IsotopicB D.tangle) ∧
      (E.IsProduct D P → P.topParen = D.topParen ∧ P.botParen = D.botParen ∧
        P.tangle.IsotopicB D.tangle) := by
  constructor
  · rintro ⟨h1, hT, ht, hb⟩
    rw [hE] at hT
    exact ⟨ht, hb.trans (hw.symm.trans h1.symm), hT.isotopic_of_strands_right⟩
  · rintro ⟨h1, hT, ht, hb⟩
    rw [hE] at hT
    exact ⟨ht.trans (hw.trans h1), hb, hT.isotopic_of_strands_left⟩

/-- The diagram of a product is the diagram of the first factor on top of the diagram of the
second: its crossings are the crossings of the second factor and the crossings of the first
factor moved up by the height of the second, and each of them keeps its sign. -/
theorem isProduct_crossings {m n : ℕ} {D₁ : QDiagram a₁ c₁} {D₂ : QDiagram a₂ c₂}
    {D : QDiagram m n} (h : D₁.IsProduct D₂ D) :
    D.tangle.crossings = D₂.tangle.crossings ∪
        (fun x : ℝ × ℝ => (x.1, x.2 + D₂.tangle.height)) '' D₁.tangle.crossings ∧
      ∀ x : ℝ × ℝ, D.tangle.IsPositiveCrossing x ↔ D₂.tangle.IsPositiveCrossing x ∨
        D₁.tangle.IsPositiveCrossing (x.1, x.2 - D₂.tangle.height) :=
  ⟨h.2.1.crossings_eq, h.2.1.isPositiveCrossing_iff⟩

/-! ### The strand on top of itself -/

/-- A non-associative word over the sequence of one letter `x` is the letter `x`. -/
theorem eq_of_of_toList_toFreeMonoid_eq {α : Type*} {w : NonAssocWord α} {x : α}
    (h : FreeMonoid.toList (toFreeMonoid w) = [x]) : w = of x := by
  revert h
  refine WithOne.cases_on w (fun h => ?_) fun m h => ?_
  · rw [toList_toFreeMonoid_one] at h
    cases h
  · cases m with
    | of y =>
      have hy : [y] = [x] := h
      rw [List.singleton_inj.1 hy]
      rfl
    | mul u v =>
      have h : FreeMonoid.toList (toFreeMonoid
          ((u : WithOne (FreeMagma α)) * (v : WithOne (FreeMagma α)))) = [x] := h
      rw [toList_toFreeMonoid_mul] at h
      rcases List.append_eq_singleton_iff.1 h with ⟨hu, -⟩ | ⟨-, hv⟩
      · exact absurd (eq_one_of_toList_toFreeMonoid_eq_nil hu) WithOne.coe_ne_one
      · exact absurd (eq_one_of_toList_toFreeMonoid_eq_nil hv) WithOne.coe_ne_one

/-- The strand `strands [true]` runs down from the height `1` to the height `0`, every q-tangle
diagram over it carries the word `(+)` on both lines, and the strand on top of itself has a
product for `TangleB.QDiagram.IsProduct`, of height `2`, with the word `(+)` on both lines and
isotopic to the strand. -/
theorem exists_isProduct_strand :
    (∀ i t, ((strands [true]).arc i t).2.2 = 1 - t) ∧
      (∀ D : QDiagram 1 0, D.tangle = strands [true] →
        D.topParen = of true ∧ D.botParen = of true) ∧
      ∃ D₁ D₂ D : QDiagram 1 0, D₁.tangle = strands [true] ∧ D₂.tangle = strands [true] ∧
        D₁.IsProduct D₂ D ∧ D.tangle.height = 2 ∧ D.topParen = of true ∧
        D.botParen = of true ∧ D.tangle.IsotopicB (strands [true]) := by
  refine ⟨fun i t => ?_, fun D hD => ?_, ?_⟩
  · fin_cases i
    exact one_mul _
  · obtain ⟨-, ht, hb⟩ := D.2
    have hD' : D.1.1 = strands [true] := hD
    rw [hD', strands_topWord] at ht
    rw [hD', strands_botWord] at hb
    exact ⟨eq_of_of_toList_toFreeMonoid_eq ht, eq_of_of_toList_toFreeMonoid_eq hb⟩
  · have hg := hasGenericProjection_strands [true]
    obtain ⟨T, hT, hiso⟩ := exists_isProduct_strands_isotopic [true]
    obtain ⟨D, hD, hprod⟩ := exists_isProduct_of_tangle
      (ofTangle (strands [true]) (of true) (of true)
        ⟨hg, (strands_topWord _).symm, (strands_botWord _).symm⟩)
      (ofTangle (strands [true]) (of true) (of true)
        ⟨hg, (strands_topWord _).symm, (strands_botWord _).symm⟩)
      rfl hT
    refine ⟨_, _, D, rfl, rfl, hprod, ?_, hprod.2.2.1, hprod.2.2.2, ?_⟩
    · rw [hprod.2.1.2.2.1]
      show (1 : ℝ) + 1 = 2
      norm_num
    · rw [hD]
      exact hiso

end TangleB.QDiagramSanity
