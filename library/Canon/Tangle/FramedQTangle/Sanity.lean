import Canon.Tangle.FramedQTangle
import Canon.Tangle.FramedElementary
import Canon.Tangle.EndWord.Sanity
import Canon.Tangle.Parenthesized.Sanity
import Canon.Tangle.QTangleProduct
import Canon.Lemmas.Tangle.ElementaryWords

/-!
# Tests for framed q-tangles

Parallel strands with a parenthesisation of their word, two different parenthesisations of three
strands, the cap with the empty word on top; the words are constrained by the signs and by the
number of end points, a closed tangle carries the empty words only, and every framed tangle
underlies a framed q-tangle.  Framed q-tangles are compared with q-tangle diagrams and with
parenthesized tangles.
-/

namespace FramedParenthesizedTangleBSanity

open NonAssocWord

variable {a c : ℕ}

/-- Erasing parentheses keeps the number of letters. -/
theorem length_toList_toFreeMonoid (w : NonAssocWord Bool) :
    (FreeMonoid.toList (toFreeMonoid w)).length = w.length := by
  refine WithOne.cases_on w rfl fun m => ?_
  show (FreeMonoid.toList (FreeMagma.lift FreeMonoid.of m)).length = m.length
  induction m with
  | ih1 x => rfl
  | ih2 x y hx hy =>
    rw [map_mul, FreeMonoid.toList_mul, List.length_append, hx, hy]
    rfl

/-- The left-normed word of a sequence has that sequence of letters. -/
theorem toFreeMonoid_standard (s : FreeMonoid Bool) : toFreeMonoid (standard s) = s := by
  have key : ∀ (l : List Bool) (w : NonAssocWord Bool),
      toFreeMonoid (l.foldl (fun w x => w * of x) w) = toFreeMonoid w * FreeMonoid.ofList l := by
    intro l
    induction l with
    | nil => intro w; exact (mul_one _).symm
    | cons x l ih =>
      intro w
      rw [List.foldl_cons, ih, map_mul, mul_assoc]
      rfl
  exact (key _ 1).trans (one_mul _)

/-- Two parallel strands, the left one directed downwards and the right one upwards, with the
word `(+ -)` on both boundary lines, form a framed q-tangle. -/
theorem exists_strands_two :
    ∃ T : FramedParenthesizedTangleB 2 0,
      T.toFramedTangleB = FramedTangleB.strands [true, false] ∧
        T.topParen = of true * of false ∧ T.botParen = of true * of false :=
  ⟨⟨FramedTangleB.strands [true, false], of true * of false, of true * of false,
    (TangleB.strands_topWord _).symm, (TangleB.strands_botWord _).symm⟩, rfl, rfl, rfl⟩

/-- The words are data: three parallel strands directed downwards carry the two
parenthesisations `((+ +) +)` and `(+ (+ +))` of their top word, and these give different framed
q-tangles on the same framed tangle. -/
theorem exists_strands_three_ne :
    ∃ T T' : FramedParenthesizedTangleB 3 0,
      T.toFramedTangleB = FramedTangleB.strands [true, true, true] ∧
        T'.toFramedTangleB = FramedTangleB.strands [true, true, true] ∧
        T.topParen = of true * of true * of true ∧
        T'.topParen = of true * (of true * of true) ∧ T ≠ T' :=
  ⟨⟨FramedTangleB.strands [true, true, true], of true * of true * of true,
      of true * of true * of true, (TangleB.strands_topWord _).symm,
      (TangleB.strands_botWord _).symm⟩,
    ⟨FramedTangleB.strands [true, true, true], of true * (of true * of true),
      of true * of true * of true, (TangleB.strands_topWord _).symm,
      (TangleB.strands_botWord _).symm⟩, rfl, rfl, rfl, rfl, fun h => by
      have h' : of true * of true * of true = of true * (of true * of true) :=
        congrArg FramedParenthesizedTangleB.topParen h
      have h'' := WithOne.coe_injective h'
      cases h''⟩

/-- The words of a single strand directed downwards are forced: both are the one-letter word
`+`. -/
theorem topParen_of_strands_true (T : FramedParenthesizedTangleB 1 0)
    (h : T.toFramedTangleB = FramedTangleB.strands [true]) :
    T.topParen = of true ∧ T.botParen = of true := by
  have key : ∀ w : NonAssocWord Bool, FreeMonoid.toList (toFreeMonoid w) = [true] →
      w = of true := by
    intro w hw
    have hl := length_toList_toFreeMonoid w
    rw [hw] at hl
    revert hw hl
    refine WithOne.cases_on w (fun _ hl => absurd hl (by decide)) fun m hw hl => ?_
    cases m with
    | of x =>
      have hx : [x] = [true] := hw
      rw [List.singleton_inj.1 hx]
      rfl
    | mul x y =>
      have h2 : (x * y).length = 1 := hl.symm
      have hx := x.length_pos
      have hy := y.length_pos
      have h3 : (x * y).length = x.length + y.length := rfl
      omega
  have ht := T.toList_topParen
  have hb := T.toList_botParen
  rw [h] at ht hb
  exact ⟨key _ (ht.trans (TangleB.strands_topWord _)), key _ (hb.trans (TangleB.strands_botWord _))⟩

/-- The signs are read from left to right: in every framed q-tangle on two parallel strands, the
left one directed downwards and the right one upwards, both words are `(+ -)`; the word `(- +)`
with the two letters exchanged does not occur. -/
theorem topParen_of_strands_true_false (T : FramedParenthesizedTangleB 2 0)
    (h : T.toFramedTangleB = FramedTangleB.strands [true, false]) :
    T.topParen = of true * of false ∧ T.botParen = of true * of false := by
  have one : ∀ m : FreeMagma Bool, m.length = 1 → ∃ x, m = FreeMagma.of x := by
    intro m hm
    cases m with
    | of x => exact ⟨x, rfl⟩
    | mul x y =>
      have hx := x.length_pos
      have hy := y.length_pos
      have h2 : (x * y).length = 1 := hm
      have h3 : (x * y).length = x.length + y.length := rfl
      omega
  have key : ∀ w : NonAssocWord Bool, FreeMonoid.toList (toFreeMonoid w) = [true, false] →
      w = of true * of false := by
    intro w hw
    have hl := length_toList_toFreeMonoid w
    rw [hw] at hl
    revert hw hl
    refine WithOne.cases_on w (fun _ hl => absurd hl (by decide)) fun m hw hl => ?_
    cases m with
    | of x =>
      have h1 : [true, false].length = 1 := hl
      exact absurd h1 (by decide)
    | mul x y =>
      have hx := x.length_pos
      have hy := y.length_pos
      have h3 : (x * y).length = x.length + y.length := rfl
      have h2 : (x * y).length = 2 := hl.symm
      obtain ⟨u, rfl⟩ := one x (by omega)
      obtain ⟨v, rfl⟩ := one y (by omega)
      have huv : [u, v] = [true, false] := hw
      obtain ⟨rfl, rfl⟩ : u = true ∧ v = false := by simpa using huv
      rfl
  have ht := T.toList_topParen
  have hb := T.toList_botParen
  rw [h] at ht hb
  exact ⟨key _ (ht.trans (TangleB.strands_topWord _)), key _ (hb.trans (TangleB.strands_botWord _))⟩

/-- The number of letters of the two words together is the number of end points, two for each
interval component. -/
theorem length_topParen_add_length_botParen (T : FramedParenthesizedTangleB a c) :
    T.topParen.length + T.botParen.length = 2 * a := by
  rw [← length_toList_toFreeMonoid, ← length_toList_toFreeMonoid, T.toList_topParen,
    T.toList_botParen]
  exact TangleB.EndWordSanity.length_words T.toTangleB

/-- A framed q-tangle without interval components carries the empty word on both lines. -/
theorem words_of_no_arcs (T : FramedParenthesizedTangleB 0 c) :
    T.topParen = 1 ∧ T.botParen = 1 := by
  have h := length_topParen_add_length_botParen T
  have key : ∀ w : NonAssocWord Bool, w.length = 0 → w = 1 := by
    intro w hw
    revert hw
    refine WithOne.cases_on w (fun _ => rfl) fun m hw => ?_
    have hm := m.length_pos
    have : m.length = 0 := hw
    omega
  exact ⟨key _ (by omega), key _ (by omega)⟩

/-- The framed cap has both end points on the bottom line: in every framed q-tangle on it the
top word is empty and the bottom word has two letters. -/
theorem topParen_of_cap (T : FramedParenthesizedTangleB 1 0) (r : Bool)
    (h : T.toFramedTangleB = FramedTangleB.cap r) :
    T.topParen = 1 ∧ T.botParen.length = 2 := by
  have ht := T.toList_topParen
  rw [h] at ht
  have ht' : FreeMonoid.toList (toFreeMonoid T.topParen) = [] :=
    ht.trans (TangleB.cap_topWord r)
  have hl := length_toList_toFreeMonoid T.topParen
  rw [ht'] at hl
  have h2 := length_topParen_add_length_botParen T
  have h0 : T.topParen.length = 0 := hl.symm
  refine ⟨?_, by omega⟩
  revert h0
  refine WithOne.cases_on T.topParen (fun _ => rfl) fun m h0 => ?_
  have hm := m.length_pos
  have : m.length = 0 := h0
  omega

/-- Every framed tangle underlies a framed q-tangle, for instance with the left-normed
parenthesisations of its two sequences of signs. -/
theorem exists_toFramedTangleB_eq (F : FramedTangleB a c) :
    ∃ T : FramedParenthesizedTangleB a c, T.toFramedTangleB = F :=
  ⟨⟨F, standard (FreeMonoid.ofList F.topWord), standard (FreeMonoid.ofList F.botWord),
    congrArg FreeMonoid.toList (toFreeMonoid_standard _),
    congrArg FreeMonoid.toList (toFreeMonoid_standard _)⟩, rfl⟩

/-- The two notions of the page: over a framed tangle in generic position, the framed q-tangles
correspond to the q-tangle diagrams on its tangle diagram, with the same words. -/
theorem exists_equiv_qDiagram (F : FramedTangleB a c) (hF : F.toTangleB.HasGenericProjection) :
    ∃ e : {T : FramedParenthesizedTangleB a c // T.toFramedTangleB = F} ≃
        {D : TangleB.QDiagram a c // D.tangle = F.toTangleB},
      ∀ T, (e T).1.topParen = T.1.topParen ∧ (e T).1.botParen = T.1.botParen := by
  refine ⟨⟨fun T => ⟨⟨(F.toTangleB, T.1.topParen, T.1.botParen), hF, ?_, ?_⟩, rfl⟩,
    fun D => ⟨⟨F, D.1.topParen, D.1.botParen, ?_, ?_⟩, rfl⟩, ?_, ?_⟩, fun T => ⟨rfl, rfl⟩⟩
  · exact T.1.toList_topParen.trans (congrArg (fun F => F.toTangleB.topWord) T.2)
  · exact T.1.toList_botParen.trans (congrArg (fun F => F.toTangleB.botWord) T.2)
  · exact D.1.2.2.1.trans (congrArg TangleB.topWord D.2)
  · exact D.1.2.2.2.trans (congrArg TangleB.botWord D.2)
  · rintro ⟨T, rfl⟩
    rfl
  · rintro ⟨⟨⟨T, u, v⟩, hD⟩, rfl : T = F.toTangleB⟩
    rfl

/-- Replacing all letters of a product by one letter keeps the length. -/
theorem length_map_unit (m : FreeMagma Bool) :
    (FreeMagma.map (fun _ => ()) m).length = m.length := by
  induction m with
  | ih1 _ => rfl
  | ih2 x y hx hy => exact congrArg₂ (· + ·) hx hy

/-- A monomial in one variable and a sequence of as many signs belong to exactly one
product of signs. -/
theorem existsUnique_magma (m : FreeMagma Unit) (l : List Bool) (h : l.length = m.length) :
    ∃! v : FreeMagma Bool, FreeMagma.map (fun _ => ()) v = m ∧
      FreeMonoid.toList (FreeMagma.lift FreeMonoid.of v) = l := by
  induction m generalizing l with
  | ih1 x =>
    obtain ⟨b, rfl⟩ := List.length_eq_one_iff.1 h
    refine ⟨FreeMagma.of b, ⟨rfl, rfl⟩, ?_⟩
    rintro (y | ⟨y, z⟩) ⟨h1, h2⟩
    · exact congrArg FreeMagma.of (List.singleton_inj.1 h2)
    · cases h1
  | ih2 x y hx hy =>
    have hl : l.length = x.length + y.length := h
    obtain ⟨u, ⟨hu, hu'⟩, hu''⟩ := hx (l.take x.length) (by simp [hl])
    obtain ⟨v, ⟨hv, hv'⟩, hv''⟩ := hy (l.drop x.length) (by simp [hl])
    refine ⟨u * v, ⟨by rw [map_mul, hu, hv], ?_⟩, ?_⟩
    · rw [map_mul, FreeMonoid.toList_mul, hu', hv', List.take_append_drop]
    · rintro (b | ⟨p, q⟩) ⟨h1, h2⟩
      · cases h1
      · injection h1 with hp hq
        have hlen : (FreeMonoid.toList (FreeMagma.lift FreeMonoid.of p)).length = x.length :=
          (length_toList_toFreeMonoid p).trans ((length_map_unit p).symm.trans
            (congrArg FreeMagma.length hp))
        have h3 := List.append_inj (h2.trans (l.take_append_drop x.length).symm)
          (hlen.trans (by simp [hl]))
        exact congrArg₂ FreeMagma.mul (hu'' p ⟨hp, h3.1⟩) (hv'' q ⟨hq, h3.2⟩)

/-- The same for words, the empty word included. -/
theorem existsUnique_word (w : NonAssocWord Unit) (l : List Bool) (h : l.length = w.length) :
    ∃! v : NonAssocWord Bool, WithOne.map (FreeMagma.map fun _ => ()) v = w ∧
      FreeMonoid.toList (toFreeMonoid v) = l := by
  revert h
  refine WithOne.cases_on w (fun h => ?_) fun m h => ?_
  · obtain rfl := List.length_eq_zero_iff.1 h
    refine ⟨1, ⟨rfl, rfl⟩, fun v => WithOne.cases_on v (fun _ => rfl) fun m hm => ?_⟩
    cases hm.1
  · obtain ⟨v, ⟨h1, h2⟩, h3⟩ := existsUnique_magma m l h
    refine ⟨v, ⟨congrArg _ h1, h2⟩, fun v' => WithOne.cases_on v' (fun h' => ?_) fun m' h' => ?_⟩
    · cases h'.1
    · exact congrArg _ (h3 m' ⟨WithOne.coe_injective h'.1, h'.2⟩)

/-- Parenthesized tangles have words in one letter.  Over a framed tangle each parenthesized
tangle comes from exactly one framed q-tangle: the signs of the letters are those of the tangle. -/
theorem existsUnique_of_parenthesizedTangleB (F : FramedTangleB a c) (P : ParenthesizedTangleB a c)
    (h : P.tangle = Quot.mk _ F.toTangleB) :
    ∃! T : FramedParenthesizedTangleB a c, T.toFramedTangleB = F ∧
      WithOne.map (FreeMagma.map fun _ => ()) T.topParen = P.upper ∧
      WithOne.map (FreeMagma.map fun _ => ()) T.botParen = P.lower := by
  obtain ⟨hu, hl⟩ := ParenthesizedTangleBSanity.length_upper_lower P F.toTangleB h.symm
  obtain ⟨u, ⟨hu1, hu2⟩, hu3⟩ := existsUnique_word P.upper F.topWord hu.symm
  obtain ⟨v, ⟨hv1, hv2⟩, hv3⟩ := existsUnique_word P.lower F.botWord hl.symm
  refine ⟨⟨F, u, v, hu2, hv2⟩, ⟨rfl, hu1, hv1⟩, ?_⟩
  rintro ⟨F', u', v', h1, h2⟩ ⟨rfl, h3, h4⟩
  obtain rfl := hu3 u' ⟨h3, h1⟩
  obtain rfl := hv3 v' ⟨h4, h2⟩
  rfl

end FramedParenthesizedTangleBSanity
