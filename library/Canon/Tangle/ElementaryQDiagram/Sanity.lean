/-
Tests of the elementary q-tangle diagrams: the crossing, the cup, the cap and three strands with
their words, and a crossing in a strip of another height and width; the four families exist for
every word with a marked subword and with any directions of the strings; the numbers of
components, the words of signs and the crossings, and the sign of the crossing when all strings
are directed downwards; the place of the marked subword; a q-tangle diagram is in at most one
family; the diagrams without crossing and with equal words, among them a single strand, are not
elementary; the relation to the elementary tangle diagrams; a rescaling of the strip keeps a
standard drawing; the family, the sign, the place and the words determine the tangle of a
standard drawing up to isotopy; a diagram equivalent to an elementary one, in particular one with
other depths over the same plane picture, is elementary; what all elementary diagrams have in
common; three slanted strands, an elementary diagram that is not a standard drawing.
-/
import Canon.Tangle.ElementaryQDiagram
import Canon.Tangle.ElementaryDiagram.Sanity
import Canon.Tangle.DiagramEquivalence.Sanity
import Canon.Lemmas.NonAssocWordSubst
import Canon.Lemmas.Tangle.ElementaryDiagramWords
import Canon.Lemmas.Tangle.RescaleCrossingSign
import Canon.Lemmas.Tangle.DiagramEquivalenceInvariants
import Canon.Lemmas.Tangle.BendFamily
import Canon.Lemmas.Tangle.CircleShift
import Canon.Lemmas.Tangle.MapImage

namespace TangleB.ElementaryQDiagramSanity

open NonAssocWord QDiagram

variable {a c : ℕ}

/-! ### Words -/

/-- The q-tangle diagram made of a tangle in generic position and two words over its
words of signs. -/
def ofTangle (T : TangleB a c) (u v : NonAssocWord Bool) (h : IsQDiagram T u v) : QDiagram a c :=
  ⟨(T, u, v), h⟩

/-- The letters of a tree, from left to right. -/
def leaves (t : FreeMagma Bool) : List Bool :=
  FreeMonoid.toList (toFreeMonoid ((t : WithOne (FreeMagma Bool)) : NonAssocWord Bool))

/-- A tree has as many letters as leaves. -/
theorem length_leaves (t : FreeMagma Bool) : (leaves t).length = t.length :=
  length_toList_toFreeMonoid_coe t

/-- The letters of a tree with a word in the place of the leaf `i`. -/
theorem toList_substAt (u : NonAssocWord Bool) (t : FreeMagma Bool) {i : ℕ} (hi : i < t.length) :
    FreeMonoid.toList (toFreeMonoid (substAt u t i)) =
      (leaves t).take i ++ FreeMonoid.toList (toFreeMonoid u) ++ (leaves t).drop (i + 1) :=
  toList_toFreeMonoid_substAt u t hi

/-- The two parenthesisations of three non-empty words are different. -/
theorem mul_mul_ne (w₁ w₂ w₃ : FreeMagma Bool) :
    ((w₁ * w₂ * w₃ : FreeMagma Bool) : NonAssocWord Bool) ≠
      ((w₁ * (w₂ * w₃) : FreeMagma Bool) : WithOne (FreeMagma Bool)) := by
  intro h
  have h' : w₁ * w₂ * w₃ = w₁ * (w₂ * w₃) := WithOne.coe_injective h
  injection h' with h1 h2
  have hl : w₁.length + w₂.length = w₁.length := congrArg FreeMagma.length h1
  have := freeMagma_length_pos w₂
  omega

/-- A word with one letter is that letter. -/
theorem eq_of_of_toList_eq {w : NonAssocWord Bool} {x : Bool}
    (h : FreeMonoid.toList (toFreeMonoid w) = [x]) : w = of x := by
  revert h
  refine WithOne.cases_on w ?_ fun m => ?_
  · intro h
    rw [toList_toFreeMonoid_one] at h
    exact absurd h (List.cons_ne_nil _ _).symm
  · intro h
    have hl := length_toList_toFreeMonoid_coe m
    rw [h] at hl
    induction m with
    | ih1 y =>
      have e : [y] = [x] := h
      rw [(List.cons.inj e).1]
      rfl
    | ih2 p q _ _ =>
      have e : (p * q).length = p.length + q.length := rfl
      have := freeMagma_length_pos p
      have := freeMagma_length_pos q
      simp only [List.length_cons, List.length_nil] at hl
      omega

/-! ### The standard model of the trivial diagram -/

/-- The vertical strands of a non-empty word are the standard model of the trivial diagram over
that word. -/
theorem isStrandsDiagram_strands {l : List Bool} (hl : l ≠ []) : IsStrandsDiagram l (strands l) :=
  ⟨strands_width_of_ne_nil hl, rfl, rfl⟩

/-- The standard model of the trivial diagram over a word has one string for each letter and no
closed component; both its lines carry the word, and it has no crossing. There is no model over
the empty word. -/
theorem isStrandsDiagram_invariants {l : List Bool} {T : TangleB a c} (h : IsStrandsDiagram l T) :
    l ≠ [] ∧ a = l.length ∧ c = 0 ∧ T.topWord = l ∧ T.botWord = l ∧ T.crossings = ∅ := by
  obtain ⟨ha, hc, ht, hb, hx, -⟩ := words_of_orientedCarrier_eq_strands h.1 h.2.1 h.2.2
  refine ⟨?_, ha, hc, ht, hb, hx⟩
  rintro rfl
  have hw := T.width_pos
  rw [h.1] at hw
  simp at hw

/-! ### The models -/

/-- A standard drawing of one of the four families is elementary. -/
theorem isElementary_of_standard {D : QDiagram a c} {t : FreeMagma Bool} {i : ℕ}
    (h : (∃ pos : Bool, D.IsX pos t i) ∨ D.IsY t i ∨ D.IsYInv t i ∨
      ∃ (pos : Bool) (w₁ w₂ w₃ : FreeMagma Bool), D.IsT pos w₁ w₂ w₃ t i) : D.IsElementary :=
  ⟨t, i, D, h, DiagramEquivalent.refl D.2.1, rfl, rfl⟩

/-- The crossing alone is the diagram `X^±_{(x y),(x y)}`: its strings are those of the two
letters, and the letters on the bottom line are those on the top line exchanged. With both
strings directed downwards the words are `(+ +)` on both lines. -/
theorem exists_isX_crossing (pos up₀ up₁ : Bool) :
    ∃ D : QDiagram 2 0, D.tangle = crossing pos up₀ up₁ ∧ D.IsX pos (FreeMagma.of true) 0 ∧
      D.topParen = of (!up₁) * of (!up₀) ∧ D.botParen = of (!up₀) * of (!up₁) ∧
      D.IsElementary := by
  have hD : IsQDiagram (crossing pos up₀ up₁) (of (!up₁) * of (!up₀)) (of (!up₀) * of (!up₁)) :=
    ⟨hasGenericProjection_crossing pos up₀ up₁, by rw [crossing_topWord]; rfl,
      by rw [crossing_botWord]; rfl⟩
  have hX : (ofTangle _ _ _ hD).IsX pos (FreeMagma.of true) 0 :=
    ⟨⟨_, IsRescaling.refl _, ElementaryDiagramSanity.crossing_isXDiagram pos up₀ up₁⟩,
      !up₁, !up₀, rfl, rfl⟩
  exact ⟨ofTangle _ _ _ hD, rfl, hX, rfl, rfl, isElementary_of_standard (Or.inl ⟨pos, hX⟩)⟩

/-- A crossing drawn in a strip of height `s` and width `2 r` underlies the diagram
`X^±_{(x y),(x y)}` as well, with the same words; it is not a standard model when `s ≠ 1`. -/
theorem exists_isX_scaleBox_crossing (pos up₀ up₁ : Bool) {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    ∃ D : QDiagram 2 0, D.tangle = (crossing pos up₀ up₁).scaleBox r s hr hs ∧
      D.tangle.height = s ∧ D.tangle.width = 2 * r ∧ D.IsX pos (FreeMagma.of true) 0 ∧
      D.topParen = of (!up₁) * of (!up₀) ∧ D.botParen = of (!up₀) * of (!up₁) ∧
      D.IsElementary := by
  have hR := isRescaling_scaleBox (crossing pos up₀ up₁) r s hr hs
  have hD : IsQDiagram ((crossing pos up₀ up₁).scaleBox r s hr hs) (of (!up₁) * of (!up₀))
      (of (!up₀) * of (!up₁)) :=
    ⟨hR.hasGenericProjection (hasGenericProjection_crossing pos up₀ up₁),
      by rw [← hR.topWord_eq, crossing_topWord]; rfl,
      by rw [← hR.botWord_eq, crossing_botWord]; rfl⟩
  have hX : (ofTangle _ _ _ hD).IsX pos (FreeMagma.of true) 0 :=
    ⟨⟨_, hR, ElementaryDiagramSanity.crossing_isXDiagram pos up₀ up₁⟩, !up₁, !up₀, rfl, rfl⟩
  refine ⟨ofTangle _ _ _ hD, rfl, ?_, ?_, hX, rfl, rfl, isElementary_of_standard (Or.inl ⟨pos, hX⟩)⟩
  · show ((crossing pos up₀ up₁).scaleBox r s hr hs).height = s
    rw [scaleBox_height]
    exact mul_one s
  · show ((crossing pos up₀ up₁).scaleBox r s hr hs).width = 2 * r
    rw [scaleBox_width]
    exact mul_comm r 2

/-- The cup alone is the diagram `Y_{(x x̄),(x x̄)}`: the top line carries the two opposite
letters of its ends and the bottom line the empty word. -/
theorem exists_isY_cup (d : Bool) :
    ∃ D : QDiagram 1 0, D.tangle = cup d ∧ D.IsY (FreeMagma.of true) 0 ∧
      D.topParen = of d * of (!d) ∧ D.botParen = 1 ∧ D.IsElementary := by
  have hD : IsQDiagram (cup d) (of d * of (!d)) 1 :=
    ⟨(hasGenericProjection_cup d).1, by rw [cup_topWord]; rfl,
      by rw [cup_botWord, toList_toFreeMonoid_one]⟩
  have hY : (ofTangle _ _ _ hD).IsY (FreeMagma.of true) 0 :=
    ⟨⟨_, IsRescaling.refl _, ElementaryDiagramSanity.cup_isUDiagram d⟩, d, rfl, rfl⟩
  exact ⟨ofTangle _ _ _ hD, rfl, hY, rfl, rfl, isElementary_of_standard (Or.inr (Or.inl hY))⟩

/-- The cap alone is the diagram `Y⁻¹_{(x̄ x),(x̄ x)}`: the bottom line carries the two opposite
letters of its ends and the top line the empty word. -/
theorem exists_isYInv_cap (d : Bool) :
    ∃ D : QDiagram 1 0, D.tangle = cap d ∧ D.IsYInv (FreeMagma.of true) 0 ∧
      D.botParen = of (!d) * of d ∧ D.topParen = 1 ∧ D.IsElementary := by
  have hD : IsQDiagram (cap d) 1 (of (!d) * of d) :=
    ⟨(hasGenericProjection_cap d).1, by rw [cap_topWord, toList_toFreeMonoid_one],
      by rw [cap_botWord]; rfl⟩
  have hV : (ofTangle _ _ _ hD).IsYInv (FreeMagma.of true) 0 :=
    ⟨⟨_, IsRescaling.refl _, ElementaryDiagramSanity.cap_isVDiagram d⟩, !d,
      by rw [Bool.not_not]; rfl, rfl⟩
  exact ⟨ofTangle _ _ _ hD, rfl, hV, rfl, rfl,
    isElementary_of_standard (Or.inr (Or.inr (Or.inl hV)))⟩

/-- Three vertical strands are the diagram `T⁺_{x,y,z,((x y) z)}` when the bottom line carries
`((x y) z)` and the top line `(x (y z))`, and the diagram `T⁻_{x,y,z,((x y) z)}` when the two
words are exchanged. -/
theorem exists_isT_strands (x y z : Bool) :
    (∃ D : QDiagram 3 0, D.tangle = strands [x, y, z] ∧
      D.IsT true (FreeMagma.of x) (FreeMagma.of y) (FreeMagma.of z) (FreeMagma.of true) 0 ∧
      D.botParen = of x * of y * of z ∧ D.topParen = of x * (of y * of z) ∧ D.IsElementary) ∧
    ∃ D : QDiagram 3 0, D.tangle = strands [x, y, z] ∧
      D.IsT false (FreeMagma.of x) (FreeMagma.of y) (FreeMagma.of z) (FreeMagma.of true) 0 ∧
      D.topParen = of x * of y * of z ∧ D.botParen = of x * (of y * of z) ∧ D.IsElementary := by
  have hg := hasGenericProjection_strands [x, y, z]
  have hs := isStrandsDiagram_strands (l := [x, y, z]) (List.cons_ne_nil _ _)
  have hD : IsQDiagram (strands [x, y, z]) (of x * (of y * of z)) (of x * of y * of z) :=
    ⟨hg, (strands_topWord _).symm, (strands_botWord _).symm⟩
  have hD' : IsQDiagram (strands [x, y, z]) (of x * of y * of z) (of x * (of y * of z)) :=
    ⟨hg, (strands_topWord _).symm, (strands_botWord _).symm⟩
  have hT : (ofTangle _ _ _ hD).IsT true (FreeMagma.of x) (FreeMagma.of y) (FreeMagma.of z)
      (FreeMagma.of true) 0 := ⟨Nat.one_pos, ⟨_, _, IsRescaling.refl _, hs⟩, rfl, rfl⟩
  have hT' : (ofTangle _ _ _ hD').IsT false (FreeMagma.of x) (FreeMagma.of y) (FreeMagma.of z)
      (FreeMagma.of true) 0 := ⟨Nat.one_pos, ⟨_, _, IsRescaling.refl _, hs⟩, rfl, rfl⟩
  exact ⟨⟨ofTangle _ _ _ hD, rfl, hT, rfl, rfl, isElementary_of_standard
      (Or.inr (Or.inr (Or.inr ⟨true, _, _, _, hT⟩)))⟩,
    ⟨ofTangle _ _ _ hD', rfl, hT', rfl, rfl, isElementary_of_standard
      (Or.inr (Or.inr (Or.inr ⟨false, _, _, _, hT'⟩)))⟩⟩

/-- Three vertical strands in the strip of height `1` are themselves the standard model of the
trivial diagram over their word, and they underlie an elementary q-tangle diagram. -/
theorem exists_isElementary_isStrandsDiagram_strands (x y z : Bool) :
    ∃ D : QDiagram 3 0, D.tangle = strands [x, y, z] ∧ D.IsElementary ∧
      IsStrandsDiagram [x, y, z] D.tangle := by
  obtain ⟨⟨D, hD, -, -, -, hE⟩, -⟩ := exists_isT_strands x y z
  refine ⟨D, hD, hE, ?_⟩
  rw [hD]
  exact isStrandsDiagram_strands (List.cons_ne_nil _ _)

/-! ### The families exist for every word with a marked subword -/

/-- The letters before and after the leaf `i` of a tree. -/
theorem length_take_drop (t : FreeMagma Bool) {i : ℕ} (hi : i < t.length) :
    ((leaves t).take i).length = i ∧
      ((leaves t).take i).length + 1 + ((leaves t).drop (i + 1)).length = t.length := by
  have := length_leaves t
  rw [List.length_take, List.length_drop]
  omega

/-- For every tree `t`, every leaf `i` of it, every sign of the crossing and all directions `x`
and `y` of the two strings that cross, the diagram `X^±_{w,v}` exists, with `v = (x y)` on the
top line in the place of the leaf. -/
theorem exists_isX (pos x y : Bool) (t : FreeMagma Bool) {i : ℕ} (hi : i < t.length) :
    ∃ (a c : ℕ) (D : QDiagram a c), D.IsX pos t i ∧ D.topParen = substAt (of x * of y) t i ∧
      D.botParen = substAt (of y * of x) t i ∧ D.IsElementary := by
  obtain ⟨h1, h2⟩ := length_take_drop t hi
  obtain ⟨_, _, T, rfl, rfl, hw, hh, ho, ht, hb, -, -, hg⟩ :=
    exists_between_strands ((leaves t).take i) ((leaves t).drop (i + 1))
      (crossing pos (!y) (!x)) rfl
  rw [crossing_topWord, Bool.not_not, Bool.not_not] at ht
  rw [crossing_botWord, Bool.not_not, Bool.not_not] at hb
  have hD : IsQDiagram T (substAt (of x * of y) t i) (substAt (of y * of x) t i) :=
    ⟨hg (hasGenericProjection_crossing pos _ _), by rw [toList_substAt _ t hi, ht]; rfl,
      by rw [toList_substAt _ t hi, hb]; rfl⟩
  have hX : (ofTangle _ _ _ hD).IsX pos t i :=
    ⟨⟨_, IsRescaling.refl _, _, _, !y, !x, by rw [h1], by omega, hw, hh, ho⟩, x, y, rfl, rfl⟩
  exact ⟨_, _, ofTangle _ _ _ hD, hX, rfl, rfl, isElementary_of_standard (Or.inl ⟨pos, hX⟩)⟩

/-- For every tree `t`, every leaf `i` of it and both directions of the string that turns, the
diagrams `Y_{w,v}` and `Y⁻¹_{w,v}` exist, with `v = (x x̄)` in the place of the leaf. -/
theorem exists_isY_isYInv (x : Bool) (t : FreeMagma Bool) {i : ℕ} (hi : i < t.length) :
    (∃ (a c : ℕ) (D : QDiagram a c), D.IsY t i ∧ D.topParen = substAt (of x * of (!x)) t i ∧
      D.botParen = substAt 1 t i ∧ D.IsElementary) ∧
    ∃ (a c : ℕ) (D : QDiagram a c), D.IsYInv t i ∧ D.botParen = substAt (of x * of (!x)) t i ∧
      D.topParen = substAt 1 t i ∧ D.IsElementary := by
  obtain ⟨h1, h2⟩ := length_take_drop t hi
  constructor
  · obtain ⟨_, _, T, rfl, rfl, hw, hh, ho, ht, hb, -, -, hg⟩ :=
      exists_between_strands ((leaves t).take i) ((leaves t).drop (i + 1)) (cup x) rfl
    rw [cup_topWord] at ht
    rw [cup_botWord] at hb
    have hD : IsQDiagram T (substAt (of x * of (!x)) t i) (substAt 1 t i) :=
      ⟨hg (hasGenericProjection_cup x).1, by rw [toList_substAt _ t hi, ht]; rfl,
        by rw [toList_substAt _ t hi, hb, toList_toFreeMonoid_one]⟩
    have hY : (ofTangle _ _ _ hD).IsY t i :=
      ⟨⟨_, IsRescaling.refl _, _, _, x, by rw [h1], by omega, hw, hh, ho⟩, x, rfl, rfl⟩
    exact ⟨_, _, ofTangle _ _ _ hD, hY, rfl, rfl, isElementary_of_standard (Or.inr (Or.inl hY))⟩
  · obtain ⟨_, _, T, rfl, rfl, hw, hh, ho, ht, hb, -, -, hg⟩ :=
      exists_between_strands ((leaves t).take i) ((leaves t).drop (i + 1)) (cap (!x)) rfl
    rw [cap_topWord] at ht
    rw [cap_botWord, Bool.not_not] at hb
    have hD : IsQDiagram T (substAt 1 t i) (substAt (of x * of (!x)) t i) :=
      ⟨hg (hasGenericProjection_cap _).1,
        by rw [toList_substAt _ t hi, ht, toList_toFreeMonoid_one],
        by rw [toList_substAt _ t hi, hb]; rfl⟩
    have hV : (ofTangle _ _ _ hD).IsYInv t i :=
      ⟨⟨_, IsRescaling.refl _, _, _, !x, by rw [h1], by omega, hw, hh, ho⟩, x, rfl, rfl⟩
    exact ⟨_, _, ofTangle _ _ _ hD, hV, rfl, rfl,
      isElementary_of_standard (Or.inr (Or.inr (Or.inl hV)))⟩

/-- For all non-empty words `w₁`, `w₂`, `w₃`, with any signs, every tree `t` and every leaf `i`
of it, the diagrams `T⁺_{w₁,w₂,w₃,w}` and `T⁻_{w₁,w₂,w₃,w}` exist, with `((w₁ w₂) w₃)` in the
place of the leaf; the two differ by the exchange of their words. -/
theorem exists_isT (w₁ w₂ w₃ t : FreeMagma Bool) {i : ℕ} (hi : i < t.length) :
    (∃ (a c : ℕ) (D : QDiagram a c), D.IsT true w₁ w₂ w₃ t i ∧ D.IsElementary ∧
      D.botParen = substAt ((w₁ * w₂ * w₃ : FreeMagma Bool) : WithOne (FreeMagma Bool)) t i) ∧
    ∃ (a c : ℕ) (D : QDiagram a c), D.IsT false w₁ w₂ w₃ t i ∧ D.IsElementary ∧
      D.topParen = substAt ((w₁ * w₂ * w₃ : FreeMagma Bool) : WithOne (FreeMagma Bool)) t i := by
  set A : NonAssocWord Bool := ((w₁ * w₂ * w₃ : FreeMagma Bool) : WithOne (FreeMagma Bool))
    with hA
  set B : NonAssocWord Bool := ((w₁ * (w₂ * w₃) : FreeMagma Bool) : WithOne (FreeMagma Bool))
    with hB
  have hAB' : toFreeMonoid B = toFreeMonoid A := by
    have eA : A = (w₁ : WithOne (FreeMagma Bool)) * (w₂ : WithOne (FreeMagma Bool)) *
        (w₃ : WithOne (FreeMagma Bool)) := rfl
    have eB : B = (w₁ : WithOne (FreeMagma Bool)) * ((w₂ : WithOne (FreeMagma Bool)) *
        (w₃ : WithOne (FreeMagma Bool))) := rfl
    rw [eA, eB, map_mul, map_mul, map_mul, map_mul, mul_assoc]
  have hAB : FreeMonoid.toList (toFreeMonoid B) = FreeMonoid.toList (toFreeMonoid A) :=
    congrArg FreeMonoid.toList hAB'
  set l : List Bool := FreeMonoid.toList (toFreeMonoid (substAt A t i)) with hl
  have hlB : FreeMonoid.toList (toFreeMonoid (substAt B t i)) = l := by
    rw [hl, toList_substAt _ t hi, toList_substAt _ t hi, hAB]
  have hne : l ≠ [] := by
    intro h0
    have h3 := congrArg List.length h0
    rw [hl, toList_substAt _ t hi, hA, List.length_append, List.length_append,
      length_toList_toFreeMonoid_coe] at h3
    have := freeMagma_length_pos (w₁ * w₂ * w₃)
    simp only [List.length_nil] at h3
    omega
  have hg := hasGenericProjection_strands l
  have hs := isStrandsDiagram_strands hne
  have hD : IsQDiagram (strands l) (substAt B t i) (substAt A t i) :=
    ⟨hg, hlB.trans (strands_topWord l).symm, (strands_botWord l).symm⟩
  have hD' : IsQDiagram (strands l) (substAt A t i) (substAt B t i) :=
    ⟨hg, (strands_topWord l).symm, hlB.trans (strands_botWord l).symm⟩
  have hT : (ofTangle _ _ _ hD).IsT true w₁ w₂ w₃ t i :=
    ⟨hi, ⟨_, _, IsRescaling.refl _, hs⟩, rfl, rfl⟩
  have hT' : (ofTangle _ _ _ hD').IsT false w₁ w₂ w₃ t i :=
    ⟨hi, ⟨_, _, IsRescaling.refl _, hs⟩, rfl, rfl⟩
  exact ⟨⟨_, _, ofTangle _ _ _ hD, hT,
      isElementary_of_standard (Or.inr (Or.inr (Or.inr ⟨true, _, _, _, hT⟩))), rfl⟩,
    ⟨_, _, ofTangle _ _ _ hD', hT',
      isElementary_of_standard (Or.inr (Or.inr (Or.inr ⟨false, _, _, _, hT'⟩))), rfl⟩⟩

/-! ### Components, words and the crossing -/

variable {D : QDiagram a c} {t : FreeMagma Bool} {i : ℕ}

/-- The words of signs of the tangle of a q-tangle diagram are read off its two
non-associative words. -/
theorem words_eq (D : QDiagram a c) :
    D.tangle.topWord = FreeMonoid.toList (toFreeMonoid D.topParen) ∧
      D.tangle.botWord = FreeMonoid.toList (toFreeMonoid D.botParen) :=
  ⟨D.2.2.1.symm, D.2.2.2.symm⟩

/-- A diagram of one of the families with a crossing, a cup or a cap is elementary, and its
marked place `i` is the place of a leaf of the tree, as it is by definition in the fourth
family. -/
theorem lt_length_of_isX_isY_isYInv
    (h : (∃ pos : Bool, D.IsX pos t i) ∨ D.IsY t i ∨ D.IsYInv t i) :
    D.IsElementary ∧ i < t.length := by
  refine ⟨isElementary_of_standard (h.imp_right fun h' => h'.imp_right Or.inl), ?_⟩
  rcases h with ⟨pos, ⟨M, -, l, r, u₀, u₁, hk, hn, -⟩, -⟩ | ⟨⟨M, -, l, r, d, hk, hn, -⟩, -⟩ |
    ⟨⟨M, -, l, r, d, hk, hn, -⟩, -⟩ <;> omega

/-- The diagram `X^±_{w,v}` is elementary. It has one string for each letter of `w` and no
closed component, and exactly one crossing. The letters of the two strings of `v` are exchanged
between the two lines, and the other letters are those of the tree. -/
theorem isX_invariants {pos : Bool} (h : D.IsX pos t i) :
    D.IsElementary ∧ a = t.length + 1 ∧ c = 0 ∧ (∃ p : ℝ × ℝ, D.tangle.crossings = {p}) ∧
      ∃ x y : Bool, D.tangle.topWord = (leaves t).take i ++ [x, y] ++ (leaves t).drop (i + 1) ∧
        D.tangle.botWord = (leaves t).take i ++ [y, x] ++ (leaves t).drop (i + 1) := by
  refine ⟨isElementary_of_standard (Or.inl ⟨pos, h⟩), ?_⟩
  have hi := (lt_length_of_isX_isY_isYInv (Or.inl ⟨pos, h⟩)).2
  obtain ⟨⟨M, ⟨f, g, hr⟩, hX⟩, x, y, ht, hb⟩ := h
  obtain ⟨l, r, x', y', hk, hn, ha, hc, -⟩ := hX.words
  refine ⟨by omega, hc, ⟨(f ((i + 1 : ℕ) : ℝ), g (1 / 2)), ?_⟩, x, y, ?_, ?_⟩
  · rw [hr.crossings_eq, ElementaryDiagramSanity.crossings_X hX, Set.image_singleton]
  · rw [(words_eq D).1, ht, toList_substAt _ t hi]; rfl
  · rw [(words_eq D).2, hb, toList_substAt _ t hi]; rfl

/-- When all strings are directed downwards, that is, when the words are words in the symbol
`+`, the crossing of the elementary diagram `X⁺_{w,v}` is positive and that of `X⁻_{w,v}` is
not, in a strip of any height and with the strings at any distances. -/
theorem isPositiveCrossing_of_isX {pos : Bool} (h : D.IsX pos t i)
    (hd : ∀ b ∈ D.tangle.botWord, b = true) {p : ℝ × ℝ} (hp : p ∈ D.tangle.crossings) :
    D.IsElementary ∧ (D.tangle.IsPositiveCrossing p ↔ pos = true) := by
  refine ⟨isElementary_of_standard (Or.inl ⟨pos, h⟩), ?_⟩
  have hi := (lt_length_of_isX_isY_isYInv (Or.inl ⟨pos, h⟩)).2
  obtain ⟨h1, -⟩ := length_take_drop t hi
  obtain ⟨-, -, -, -, x, y, -, hb⟩ := isX_invariants h
  have hx : x = true := hd x (by rw [hb]; simp)
  have hy : y = true := hd y (by rw [hb]; simp)
  obtain ⟨⟨M, ⟨f, g, hr⟩, hM⟩, -⟩ := h
  have hbM : M.botWord = D.tangle.botWord := IsRescaling.botWord_eq ⟨f, g, hr⟩
  rw [hr.crossings_eq, ElementaryDiagramSanity.crossings_X hM, Set.image_singleton,
    Set.mem_singleton_iff] at hp
  rw [hp, hr.isPositiveCrossing_iff]
  refine ElementaryDiagramSanity.isPositiveCrossing_of_downwards hM ?_ ?_
  · rw [hbM, hb, hx, hy, List.append_assoc, Nat.add_sub_cancel,
      List.getElem?_append_right (by rw [h1]), h1, Nat.sub_self]
    rfl
  · rw [hbM, hb, hx, hy, List.append_assoc,
      List.getElem?_append_right (by rw [h1]; omega), h1, Nat.add_sub_cancel_left]
    rfl

/-- The diagram `Y_{w,v}` is elementary. It has one string less than `w` has letters and no
closed component, and no crossing. The top line carries two opposite letters at the places of
`v`; without them it is the bottom line, which is two letters shorter. -/
theorem isY_invariants (h : D.IsY t i) :
    D.IsElementary ∧ a = t.length ∧ c = 0 ∧ D.tangle.crossings = ∅ ∧
      D.tangle.topWord.length = D.tangle.botWord.length + 2 ∧
      ∃ x : Bool, D.tangle.topWord = (leaves t).take i ++ [x, !x] ++ (leaves t).drop (i + 1) ∧
        D.tangle.botWord = (leaves t).take i ++ (leaves t).drop (i + 1) := by
  refine ⟨isElementary_of_standard (Or.inr (Or.inl h)), ?_⟩
  have hi := (lt_length_of_isX_isY_isYInv (Or.inr (Or.inl h))).2
  obtain ⟨⟨M, ⟨f, g, hr⟩, hU⟩, x, ht, hb⟩ := h
  obtain ⟨l, r, d, hk, hn, ha, hc, -⟩ := hU.words
  have e1 : D.tangle.topWord = (leaves t).take i ++ [x, !x] ++ (leaves t).drop (i + 1) := by
    rw [(words_eq D).1, ht, toList_substAt _ t hi]; rfl
  have e2 : D.tangle.botWord = (leaves t).take i ++ (leaves t).drop (i + 1) := by
    rw [(words_eq D).2, hb, toList_substAt _ t hi, toList_toFreeMonoid_one, List.append_nil]
  refine ⟨by omega, hc, ?_, ?_, x, e1, e2⟩
  · rw [hr.crossings_eq, ElementaryDiagramSanity.crossings_U_V (Or.inl hU), Set.image_empty]
  · rw [e1, e2]
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega

/-- The diagram `Y⁻¹_{w,v}` is elementary. It has one string less than `w` has letters and no
closed component, and no crossing. The bottom line carries two opposite letters at the places
of `v`; without them it is the top line, which is two letters shorter. -/
theorem isYInv_invariants (h : D.IsYInv t i) :
    D.IsElementary ∧ a = t.length ∧ c = 0 ∧ D.tangle.crossings = ∅ ∧
      D.tangle.botWord.length = D.tangle.topWord.length + 2 ∧
      ∃ x : Bool, D.tangle.botWord = (leaves t).take i ++ [x, !x] ++ (leaves t).drop (i + 1) ∧
        D.tangle.topWord = (leaves t).take i ++ (leaves t).drop (i + 1) := by
  refine ⟨isElementary_of_standard (Or.inr (Or.inr (Or.inl h))), ?_⟩
  have hi := (lt_length_of_isX_isY_isYInv (Or.inr (Or.inr h))).2
  obtain ⟨⟨M, ⟨f, g, hr⟩, hV⟩, x, hb, ht⟩ := h
  obtain ⟨l, r, d, hk, hn, ha, hc, -⟩ := hV.words
  have e1 : D.tangle.botWord = (leaves t).take i ++ [x, !x] ++ (leaves t).drop (i + 1) := by
    rw [(words_eq D).2, hb, toList_substAt _ t hi]; rfl
  have e2 : D.tangle.topWord = (leaves t).take i ++ (leaves t).drop (i + 1) := by
    rw [(words_eq D).1, ht, toList_substAt _ t hi, toList_toFreeMonoid_one, List.append_nil]
  refine ⟨by omega, hc, ?_, ?_, x, e1, e2⟩
  · rw [hr.crossings_eq, ElementaryDiagramSanity.crossings_U_V (Or.inr hV), Set.image_empty]
  · rw [e1, e2]
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega

/-- The diagram `T^±_{w₁,w₂,w₃,w}` is elementary. It has one string for each letter of `w` and
no closed component, and no crossing. Its two lines carry the same signs, and its two words are
different: they differ by the place of one pair of parentheses. -/
theorem isT_invariants {pos : Bool} {w₁ w₂ w₃ : FreeMagma Bool} (h : D.IsT pos w₁ w₂ w₃ t i) :
    D.IsElementary ∧ a + 1 = t.length + w₁.length + w₂.length + w₃.length ∧ c = 0 ∧
      D.tangle.crossings = ∅ ∧ D.tangle.topWord = D.tangle.botWord ∧
      D.topParen ≠ D.botParen := by
  refine ⟨isElementary_of_standard (Or.inr (Or.inr (Or.inr ⟨pos, w₁, w₂, w₃, h⟩))), ?_⟩
  obtain ⟨hi, ⟨l, M, hM, hs⟩, h1, h2⟩ := h
  obtain ⟨-, ha, hc, ht, hb, hx⟩ := isStrandsDiagram_invariants hs
  rw [hM.topWord_eq] at ht
  rw [hM.botWord_eq] at hb
  obtain ⟨f, g, hr⟩ := hM
  obtain ⟨k1, k2⟩ := length_take_drop t hi
  have hlen : l.length + 1 = t.length + w₁.length + w₂.length + w₃.length := by
    have e : FreeMonoid.toList (toFreeMonoid (substAt
        ((w₁ * w₂ * w₃ : FreeMagma Bool) : WithOne (FreeMagma Bool)) t i)) = l := by
      cases pos
      · rw [← ht, (words_eq D).1]; exact congrArg _ (congrArg _ h1.symm)
      · rw [← hb, (words_eq D).2]; exact congrArg _ (congrArg _ h1.symm)
    have e' := congrArg List.length e
    rw [toList_substAt _ t hi, List.length_append, List.length_append,
      length_toList_toFreeMonoid_coe] at e'
    have e3 : (w₁ * w₂ * w₃).length = w₁.length + w₂.length + w₃.length := rfl
    omega
  refine ⟨by omega, hc, ?_, ht.trans hb.symm, fun hne => ?_⟩
  · rw [hr.crossings_eq, hx, Set.image_empty]
  refine mul_mul_ne w₁ w₂ w₃ (substAt_injective t hi ?_)
  cases pos
  · exact h1.symm.trans (hne.trans h2)
  · exact h1.symm.trans (hne.symm.trans h2)

/-! ### What is not elementary, and the four families apart -/

/-- A diagram without crossing and with the same word on both lines, such as the unit of the
product of q-tangle diagrams, is not elementary: equivalent tangle diagrams have the same
number of crossings, a diagram `X^±` has one, the two words of `Y` and of `Y⁻¹` have different
lengths, and in `T^±` the two words differ. -/
theorem not_isElementary_of_topParen_eq_botParen (hc : D.tangle.crossings = ∅)
    (hw : D.topParen = D.botParen) : ¬ D.IsElementary := by
  rintro ⟨t, i, E, hE, he, ht, hb⟩
  have hcE : E.tangle.crossings = ∅ := he.crossings_eq_empty_iff.2 hc
  have hwE : E.topParen = E.botParen := by rw [← ht, ← hb, hw]
  have hl : E.tangle.topWord.length = E.tangle.botWord.length := by
    rw [(words_eq E).1, (words_eq E).2, hwE]
  rcases hE with ⟨pos, hX⟩ | hY | hV | ⟨pos, w₁, w₂, w₃, hT⟩
  · obtain ⟨p, hp⟩ := (isX_invariants hX).2.2.2.1
    rw [hcE] at hp
    exact Set.singleton_ne_empty _ hp.symm
  · have h1 := (isY_invariants hY).2.2.2.2.1
    omega
  · have h1 := (isYInv_invariants hV).2.2.2.2.1
    omega
  · exact (isT_invariants hT).2.2.2.2.2 hwE

/-- A single vertical strand underlies no elementary q-tangle diagram. -/
theorem not_isElementary_strand (x : Bool) (D : QDiagram 1 0) (hD : D.tangle = strands [x]) :
    ¬ D.IsElementary := by
  have ht : D.topParen = of x := eq_of_of_toList_eq (by rw [← (words_eq D).1, hD, strands_topWord])
  have hb : D.botParen = of x := eq_of_of_toList_eq (by rw [← (words_eq D).2, hD, strands_botWord])
  refine not_isElementary_of_topParen_eq_botParen ?_ (ht.trans hb.symm)
  rw [hD]
  exact crossings_strands_eq_empty [x]

/-- The elementary diagrams `T⁺_{w₁,w₂,w₃,w}` and `T⁻_{w₁,w₂,w₃,w}` are different: a q-tangle
diagram is not both. -/
theorem not_isT_false_of_isT_true {w₁ w₂ w₃ : FreeMagma Bool} (h : D.IsT true w₁ w₂ w₃ t i) :
    D.IsElementary ∧ ¬ D.IsT false w₁ w₂ w₃ t i :=
  ⟨(isT_invariants h).1, fun h' =>
    mul_mul_ne w₁ w₂ w₃ (substAt_injective t h.1 (h.2.2.1.symm.trans h'.2.2.2))⟩

/-- An elementary q-tangle diagram belongs to exactly one of the four families: a diagram of
one family is elementary and is in no other family, for any other word and marked place. -/
theorem families_disjoint {pos pos' : Bool} {t' : FreeMagma Bool} {i' : ℕ}
    {w₁ w₂ w₃ : FreeMagma Bool} :
    (D.IsX pos t i →
        D.IsElementary ∧ ¬ D.IsY t' i' ∧ ¬ D.IsYInv t' i' ∧ ¬ D.IsT pos' w₁ w₂ w₃ t' i') ∧
      (D.IsY t i → D.IsElementary ∧ ¬ D.IsYInv t' i' ∧ ¬ D.IsT pos' w₁ w₂ w₃ t' i') ∧
      (D.IsYInv t i → D.IsElementary ∧ ¬ D.IsT pos' w₁ w₂ w₃ t' i') := by
  have key : ∀ {pos : Bool} {t : FreeMagma Bool} {i : ℕ}, D.IsX pos t i →
      D.tangle.crossings ≠ ∅ := by
    intro pos t i hX
    obtain ⟨p, hp⟩ := (isX_invariants hX).2.2.2.1
    rw [hp]
    exact Set.singleton_ne_empty _
  refine ⟨fun hX => ⟨(isX_invariants hX).1, fun h => ?_, fun h => ?_, fun h => ?_⟩,
    fun hY => ⟨(isY_invariants hY).1, fun h => ?_, fun h => ?_⟩,
    fun hV => ⟨(isYInv_invariants hV).1, fun h => ?_⟩⟩
  · exact key hX (isY_invariants h).2.2.2.1
  · exact key hX (isYInv_invariants h).2.2.2.1
  · exact key hX (isT_invariants h).2.2.2.1
  · have h1 := (isY_invariants hY).2.2.2.2.1
    have h2 := (isYInv_invariants h).2.2.2.2.1
    omega
  · have h1 := (isY_invariants hY).2.2.2.2.1
    rw [(isT_invariants h).2.2.2.2.1] at h1
    omega
  · have h1 := (isYInv_invariants hV).2.2.2.2.1
    rw [(isT_invariants h).2.2.2.2.1] at h1
    omega

/-! ### The elementary tangle diagrams -/

/-- The tangle diagram of an elementary q-tangle diagram is equivalent to an elementary tangle
diagram or to a rescaled diagram of vertical strands. -/
theorem isElementaryDiagram_or_isStrandsDiagram (h : D.IsElementary) :
    ∃ T : TangleB a c, T.DiagramEquivalent D.tangle ∧ (T.IsElementaryDiagram ∨
      ∃ (l : List Bool) (M : TangleB a c), M.IsRescaling T ∧ IsStrandsDiagram l M) := by
  obtain ⟨t, i, E, ⟨pos, ⟨M, hM, hX⟩, -⟩ | ⟨⟨M, hM, hU⟩, -⟩ | ⟨⟨M, hM, hV⟩, -⟩ |
    ⟨pos, w₁, w₂, w₃, hT⟩, he, -, -⟩ := h
  · exact ⟨_, he, Or.inl
      (ElementaryDiagramSanity.isElementaryDiagram_of_model_rescaling hM (Or.inl ⟨pos, hX⟩))⟩
  · exact ⟨_, he, Or.inl
      (ElementaryDiagramSanity.isElementaryDiagram_of_model_rescaling hM (Or.inr (Or.inl hU)))⟩
  · exact ⟨_, he, Or.inl
      (ElementaryDiagramSanity.isElementaryDiagram_of_model_rescaling hM (Or.inr (Or.inr hV)))⟩
  · exact ⟨_, he, Or.inr hT.2.1⟩

/-- A q-tangle diagram whose tangle is the image of a standard drawing of one of the four
families under a rescaling of strips, with the same two words, is a standard drawing of the
same diagram, and so it is elementary: the strip may have any height and the strings may stand
at any distances. -/
theorem isElementary_of_isRescaling {D' : QDiagram a c}
    (h : (∃ pos : Bool, D.IsX pos t i) ∨ D.IsY t i ∨ D.IsYInv t i ∨
      ∃ (pos : Bool) (w₁ w₂ w₃ : FreeMagma Bool), D.IsT pos w₁ w₂ w₃ t i)
    (hr : D.tangle.IsRescaling D'.tangle) (ht : D'.topParen = D.topParen)
    (hb : D'.botParen = D.botParen) :
    D'.IsElementary ∧ ((∃ pos : Bool, D'.IsX pos t i) ∨ D'.IsY t i ∨ D'.IsYInv t i ∨
      ∃ (pos : Bool) (w₁ w₂ w₃ : FreeMagma Bool), D'.IsT pos w₁ w₂ w₃ t i) := by
  suffices h' : (∃ pos : Bool, D'.IsX pos t i) ∨ D'.IsY t i ∨ D'.IsYInv t i ∨
      ∃ (pos : Bool) (w₁ w₂ w₃ : FreeMagma Bool), D'.IsT pos w₁ w₂ w₃ t i from
    ⟨isElementary_of_standard h', h'⟩
  obtain ⟨pos, ⟨M, hM, hX⟩, hw⟩ | ⟨⟨M, hM, hU⟩, hw⟩ | ⟨⟨M, hM, hV⟩, hw⟩ |
    ⟨pos, w₁, w₂, w₃, hi, ⟨l, M, hM, hs⟩, h1, h2⟩ := h
  · exact Or.inl ⟨pos, ⟨M, hM.trans hr, hX⟩, by rw [ht, hb]; exact hw⟩
  · exact Or.inr (Or.inl ⟨⟨M, hM.trans hr, hU⟩, by rw [ht, hb]; exact hw⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨⟨M, hM.trans hr, hV⟩, by rw [ht, hb]; exact hw⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨pos, w₁, w₂, w₃, hi, ⟨l, M, hM.trans hr, hs⟩,
      by rw [ht, hb]; exact h1, by rw [ht, hb]; exact h2⟩))

/-- Every non-empty word of signs is the word of letters of a tree. -/
theorem exists_leaves_eq {l : List Bool} (hl : l ≠ []) : ∃ t : FreeMagma Bool, leaves t = l := by
  obtain ⟨w, hw⟩ := exists_toList_toFreeMonoid_eq l
  revert hw
  refine WithOne.cases_on w ?_ fun m => ?_
  · intro hw
    rw [toList_toFreeMonoid_one] at hw
    exact absurd hw.symm hl
  · exact fun hw => ⟨m, hw⟩

/-- Every standard model of an elementary tangle diagram is the tangle diagram of an elementary
q-tangle diagram: its words of signs can be given parentheses so that the two letters of the
crossing, of the cup or of the cap stand together. -/
theorem exists_isElementary_of_model {T : TangleB a c} {k n : ℕ}
    (h : (∃ pos : Bool, TangleB.IsXDiagram pos k n T) ∨ TangleB.IsUDiagram k n T ∨
      TangleB.IsVDiagram k n T) :
    ∃ D : QDiagram a c, D.tangle = T ∧ D.IsElementary := by
  rcases h with ⟨pos, hX⟩ | hU | hV
  · obtain ⟨l, r, x, y, hk, hn, -, -, ht, hb, hg⟩ := hX.words
    obtain ⟨t, hlt⟩ := exists_leaves_eq (l := l ++ [true] ++ r) (by simp)
    have hlen : t.length = l.length + 1 + r.length := by
      rw [← length_leaves, hlt]; simp; omega
    have hi : l.length < t.length := by omega
    have hD : IsQDiagram T (substAt (of x * of y) t l.length) (substAt (of y * of x) t l.length) :=
      ⟨hg, by rw [toList_substAt _ t hi, hlt, ht]; simp [toList_toFreeMonoid_of],
        by rw [toList_substAt _ t hi, hlt, hb]; simp [toList_toFreeMonoid_of]⟩
    have hX' : TangleB.IsXDiagram pos (l.length + 1) (t.length + 1) T := by
      have e2 : t.length + 1 = n := by omega
      rw [hk, e2]
      exact hX
    exact ⟨ofTangle T _ _ hD, rfl, isElementary_of_standard (t := t) (i := l.length)
      (Or.inl ⟨pos, ⟨T, IsRescaling.refl T, hX'⟩, x, y, rfl, rfl⟩)⟩
  · have hg : T.HasGenericProjection := by
      obtain ⟨l, r, d, -, -, hb⟩ := hU
      exact (between_strands_invariants l r _ rfl hb.1 hb.2.1 hb.2.2).2.2.2.2.2.2
        (hasGenericProjection_cup d).1
    obtain ⟨l, r, d, hk, hn, -, -, ht, hb⟩ := hU.words
    obtain ⟨t, hlt⟩ := exists_leaves_eq (l := l ++ [true] ++ r) (by simp)
    have hlen : t.length = l.length + 1 + r.length := by
      rw [← length_leaves, hlt]; simp; omega
    have hi : l.length < t.length := by omega
    have hD : IsQDiagram T (substAt (of d * of (!d)) t l.length) (substAt 1 t l.length) :=
      ⟨hg, by rw [toList_substAt _ t hi, hlt, ht]; simp [toList_toFreeMonoid_of],
        by rw [toList_substAt _ t hi, hlt, hb, toList_toFreeMonoid_one]; simp⟩
    have hU' : TangleB.IsUDiagram (l.length + 1) (t.length + 1) T := by
      have e2 : t.length + 1 = n := by omega
      rw [hk, e2]
      exact hU
    exact ⟨ofTangle T _ _ hD, rfl, isElementary_of_standard (t := t) (i := l.length)
      (Or.inr (Or.inl ⟨⟨T, IsRescaling.refl T, hU'⟩, d, rfl, rfl⟩))⟩
  · have hg : T.HasGenericProjection := by
      obtain ⟨l, r, d, -, -, hb⟩ := hV
      exact (between_strands_invariants l r _ rfl hb.1 hb.2.1 hb.2.2).2.2.2.2.2.2
        (hasGenericProjection_cap d).1
    obtain ⟨l, r, d, hk, hn, -, -, hb, ht⟩ := hV.words
    obtain ⟨t, hlt⟩ := exists_leaves_eq (l := l ++ [true] ++ r) (by simp)
    have hlen : t.length = l.length + 1 + r.length := by
      rw [← length_leaves, hlt]; simp; omega
    have hi : l.length < t.length := by omega
    have hD : IsQDiagram T (substAt 1 t l.length) (substAt (of d * of (!d)) t l.length) :=
      ⟨hg, by rw [toList_substAt _ t hi, hlt, ht, toList_toFreeMonoid_one]; simp,
        by rw [toList_substAt _ t hi, hlt, hb]; simp [toList_toFreeMonoid_of]⟩
    have hV' : TangleB.IsVDiagram (l.length + 1) (t.length + 1) T := by
      have e2 : t.length + 1 = n := by omega
      rw [hk, e2]
      exact hV
    exact ⟨ofTangle T _ _ hD, rfl, isElementary_of_standard (t := t) (i := l.length)
      (Or.inr (Or.inr (Or.inl ⟨⟨T, IsRescaling.refl T, hV'⟩, d, rfl, rfl⟩)))⟩

/-! ### The isotopy class of a standard drawing

The standard models and the strip of the standard drawings are a choice of the definition. Up
to isotopy of tangles this choice leaves nothing open: the family, the sign, the place and the
words determine the tangle of a standard drawing up to isotopy. -/

variable {D' : QDiagram a c}

/-- Two words that agree after two letters are put in at places of equal length have the
same letters before, at and after that place. -/
theorem append_pair_append_inj {l l' r r' : List Bool} {x y x' y' : Bool}
    (hl : l.length = l'.length) (h : l ++ [x, y] ++ r = l' ++ [x', y'] ++ r') :
    l = l' ∧ x = x' ∧ y = y' ∧ r = r' := by
  rw [List.append_assoc, List.append_assoc] at h
  obtain ⟨h₁, h₂⟩ := List.append_inj h hl
  simp only [List.cons_append, List.nil_append, List.cons.injEq] at h₂
  exact ⟨h₁, h₂.1, h₂.2.1, h₂.2.2⟩

/-- The model and the strip of a diagram `X^±_{w,v}` do not matter up to isotopy: two such
diagrams of the same sign at the same place that carry the same word on the top line are
isotopic tangles. -/
theorem isotopicB_of_isX {pos : Bool} (h : D.IsX pos t i) (h' : D'.IsX pos t i)
    (hw : D.topParen = D'.topParen) :
    D.IsElementary ∧ D'.IsElementary ∧ D.tangle.IsotopicB D'.tangle := by
  refine ⟨isElementary_of_standard (Or.inl ⟨pos, h⟩),
    isElementary_of_standard (Or.inl ⟨pos, h'⟩), ?_⟩
  obtain ⟨⟨M, hr, l, r, u₀, u₁, hk, hn, hb⟩, -⟩ := h
  obtain ⟨⟨M', hr', l', r', u₀', u₁', hk', hn', hb'⟩, -⟩ := h'
  obtain ⟨-, -, ht, -⟩ := between_strands_invariants l r _ rfl hb.1 hb.2.1 hb.2.2
  obtain ⟨-, -, ht', -⟩ := between_strands_invariants l' r' _ rfl hb'.1 hb'.2.1 hb'.2.2
  rw [crossing_topWord] at ht ht'
  have e : l ++ [!u₁, !u₀] ++ r = l' ++ [!u₁', !u₀'] ++ r' := by
    rw [← ht, ← ht', hr.topWord_eq, hr'.topWord_eq, (words_eq D).1, (words_eq D').1, hw]
  obtain ⟨rfl, h₁, h₀, rfl⟩ := append_pair_append_inj (by omega) e
  obtain rfl : u₁ = u₁' := by simpa using h₁
  obtain rfl : u₀ = u₀' := by simpa using h₀
  exact hr.isotopic.symm.trans ((isReparam_of_orientedCarrier_eq (hb.1.trans hb'.1.symm)
    (hb.2.1.trans hb'.2.1.symm) (hb.2.2.trans hb'.2.2.symm)).fixedEndIsotopic.isotopic.trans
      hr'.isotopic)

/-- Two diagrams `Y_{w,v}` at the same place that carry the same word on the top line are
isotopic tangles. -/
theorem isotopicB_of_isY (h : D.IsY t i) (h' : D'.IsY t i) (hw : D.topParen = D'.topParen) :
    D.IsElementary ∧ D'.IsElementary ∧ D.tangle.IsotopicB D'.tangle := by
  refine ⟨isElementary_of_standard (Or.inr (Or.inl h)),
    isElementary_of_standard (Or.inr (Or.inl h')), ?_⟩
  obtain ⟨⟨M, hr, l, r, d, hk, hn, hb⟩, -⟩ := h
  obtain ⟨⟨M', hr', l', r', d', hk', hn', hb'⟩, -⟩ := h'
  obtain ⟨-, -, ht, -⟩ := between_strands_invariants l r _ rfl hb.1 hb.2.1 hb.2.2
  obtain ⟨-, -, ht', -⟩ := between_strands_invariants l' r' _ rfl hb'.1 hb'.2.1 hb'.2.2
  rw [cup_topWord] at ht ht'
  have e : l ++ [d, !d] ++ r = l' ++ [d', !d'] ++ r' := by
    rw [← ht, ← ht', hr.topWord_eq, hr'.topWord_eq, (words_eq D).1, (words_eq D').1, hw]
  obtain ⟨rfl, rfl, -, rfl⟩ := append_pair_append_inj (by omega) e
  exact hr.isotopic.symm.trans ((isReparam_of_orientedCarrier_eq (hb.1.trans hb'.1.symm)
    (hb.2.1.trans hb'.2.1.symm) (hb.2.2.trans hb'.2.2.symm)).fixedEndIsotopic.isotopic.trans
      hr'.isotopic)

/-- Two diagrams `Y⁻¹_{w,v}` at the same place that carry the same word on the bottom line are
isotopic tangles. -/
theorem isotopicB_of_isYInv (h : D.IsYInv t i) (h' : D'.IsYInv t i)
    (hw : D.botParen = D'.botParen) :
    D.IsElementary ∧ D'.IsElementary ∧ D.tangle.IsotopicB D'.tangle := by
  refine ⟨isElementary_of_standard (Or.inr (Or.inr (Or.inl h))),
    isElementary_of_standard (Or.inr (Or.inr (Or.inl h'))), ?_⟩
  obtain ⟨⟨M, hr, l, r, d, hk, hn, hb⟩, -⟩ := h
  obtain ⟨⟨M', hr', l', r', d', hk', hn', hb'⟩, -⟩ := h'
  obtain ⟨-, -, -, ht, -⟩ := between_strands_invariants l r _ rfl hb.1 hb.2.1 hb.2.2
  obtain ⟨-, -, -, ht', -⟩ := between_strands_invariants l' r' _ rfl hb'.1 hb'.2.1 hb'.2.2
  rw [cap_botWord] at ht ht'
  have e : l ++ [!d, d] ++ r = l' ++ [!d', d'] ++ r' := by
    rw [← ht, ← ht', hr.botWord_eq, hr'.botWord_eq, (words_eq D).2, (words_eq D').2, hw]
  obtain ⟨rfl, -, rfl, rfl⟩ := append_pair_append_inj (by omega) e
  exact hr.isotopic.symm.trans ((isReparam_of_orientedCarrier_eq (hb.1.trans hb'.1.symm)
    (hb.2.1.trans hb'.2.1.symm) (hb.2.2.trans hb'.2.2.symm)).fixedEndIsotopic.isotopic.trans
      hr'.isotopic)

/-- Two diagrams `T^±_{w₁,w₂,w₃,w}` of the same sign for the same words are isotopic tangles. -/
theorem isotopicB_of_isT {pos : Bool} {w₁ w₂ w₃ : FreeMagma Bool}
    (h : D.IsT pos w₁ w₂ w₃ t i) (h' : D'.IsT pos w₁ w₂ w₃ t i) :
    D.IsElementary ∧ D'.IsElementary ∧ D.tangle.IsotopicB D'.tangle := by
  refine ⟨isElementary_of_standard (Or.inr (Or.inr (Or.inr ⟨pos, w₁, w₂, w₃, h⟩))),
    isElementary_of_standard (Or.inr (Or.inr (Or.inr ⟨pos, w₁, w₂, w₃, h'⟩))), ?_⟩
  obtain ⟨-, ⟨l, M, hr, hs⟩, h1, h2⟩ := h
  obtain ⟨-, ⟨l', M', hr', hs'⟩, h1', h2'⟩ := h'
  obtain ⟨-, -, ht, hb, -⟩ := words_of_orientedCarrier_eq_strands hs.1 hs.2.1 hs.2.2
  obtain ⟨-, -, ht', hb', -⟩ := words_of_orientedCarrier_eq_strands hs'.1 hs'.2.1 hs'.2.2
  have e : l = l' := by
    cases pos
    · have e1 : D.topParen = D'.topParen := by simpa using h1.trans h1'.symm
      rw [← ht, ← ht', hr.topWord_eq, hr'.topWord_eq, (words_eq D).1, (words_eq D').1, e1]
    · have e1 : D.botParen = D'.botParen := by simpa using h1.trans h1'.symm
      rw [← hb, ← hb', hr.botWord_eq, hr'.botWord_eq, (words_eq D).2, (words_eq D').2, e1]
  subst e
  exact hr.isotopic.symm.trans ((isReparam_of_orientedCarrier_eq (hs.1.trans hs'.1.symm)
    (hs.2.1.trans hs'.2.1.symm) (hs.2.2.trans hs'.2.2.symm)).fixedEndIsotopic.isotopic.trans
      hr'.isotopic)

/-! ### Equivalent tangle diagrams

Tangle diagrams are regarded up to equivalence: whether a q-tangle diagram is elementary depends
only on the class of its tangle diagram and on its two words. -/

/-- A q-tangle diagram with the two words of an elementary q-tangle diagram `D` and a tangle
diagram equivalent to that of `D` is elementary. So an isotopy of the plane that maps every
horizontal line to itself, or a rescaling of the plane, leads from an elementary diagram to an
elementary diagram. -/
theorem isElementary_of_diagramEquivalent (h : D.IsElementary)
    (he : D.tangle.DiagramEquivalent D'.tangle) (ht : D'.topParen = D.topParen)
    (hb : D'.botParen = D.botParen) : D'.IsElementary := by
  obtain ⟨t, i, E, hE, hED, ht', hb'⟩ := h
  exact ⟨t, i, E, hE, hED.trans he, ht.trans ht', hb.trans hb'⟩

/-- The depths of the tangle that records the diagram do not matter. Let `D` be elementary, and
let `D'` carry the same two words in a strip of the same height, its points lying over the same
points of the plane as those of `D` at the same parameters, at any depths, with the same one of
two points over a point of the plane in front. Then `D'` is elementary. -/
theorem isElementary_of_proj_eq {D D' : QDiagram a 0} (h : D.IsElementary)
    (hh : D'.tangle.height = D.tangle.height)
    (hp : ∀ i, ∀ s ∈ Set.Icc (0 : ℝ) 1, proj (D'.tangle.arc i s) = proj (D.tangle.arc i s))
    (hf : ∀ i j, ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ s' ∈ Set.Icc (0 : ℝ) 1,
      (InFront (D.tangle.arc i s) (D.tangle.arc j s') ↔
        InFront (D'.tangle.arc i s) (D'.tangle.arc j s')))
    (ht : D'.topParen = D.topParen) (hb : D'.botParen = D.botParen) : D'.IsElementary := by
  refine isElementary_of_diagramEquivalent h (DiagramEquivalent.of_move (Or.inl
    (isLevelMove_of_covers D.2.1 D'.2.1 hh (IsReparam.refl D'.tangle) ?_))) ht hb
  rintro m (⟨i, s, hs, rfl⟩ | ⟨j, -, -⟩) m' (⟨i', s', hs', rfl⟩ | ⟨j', -, -⟩)
  · exact ⟨hp i s hs, hf i i' s hs s' hs'⟩
  · exact j'.elim0
  · exact j.elim0
  · exact j.elim0

/-- What all elementary q-tangle diagrams have in common, however they are drawn: no closed
component and at most one crossing. With a crossing, the two lines carry equally many letters;
without one, the two words are different. -/
theorem isElementary_invariants (h : D.IsElementary) :
    c = 0 ∧ ((∃ p : ℝ × ℝ, D.tangle.crossings = {p}) ∧
        D.tangle.topWord.length = D.tangle.botWord.length ∨
      D.tangle.crossings = ∅ ∧ D.topParen ≠ D.botParen) := by
  obtain ⟨t, i, E, hE, he, ht, hb⟩ := h
  rcases hE with ⟨pos, hX⟩ | hY | hV | ⟨pos, w₁, w₂, w₃, hT⟩
  · obtain ⟨-, -, hc, ⟨p, hp⟩, x, y, h1, h2⟩ := isX_invariants hX
    refine ⟨hc, Or.inl ⟨Set.encard_eq_one.1 ?_, ?_⟩⟩
    · rw [← he.encard_crossings_eq, hp, Set.encard_singleton]
    · rw [← he.topWord_eq, ← he.botWord_eq, h1, h2]
      simp
  · obtain ⟨-, -, hc, hx, hl, -⟩ := isY_invariants hY
    refine ⟨hc, Or.inr ⟨he.crossings_eq_empty_iff.1 hx, fun hw => ?_⟩⟩
    have e : E.topParen = E.botParen := by rw [← ht, ← hb, hw]
    rw [(words_eq E).1, (words_eq E).2, e] at hl
    omega
  · obtain ⟨-, -, hc, hx, hl, -⟩ := isYInv_invariants hV
    refine ⟨hc, Or.inr ⟨he.crossings_eq_empty_iff.1 hx, fun hw => ?_⟩⟩
    have e : E.topParen = E.botParen := by rw [← ht, ← hb, hw]
    rw [(words_eq E).1, (words_eq E).2, e] at hl
    omega
  · obtain ⟨-, -, hc, hx, -, hne⟩ := isT_invariants hT
    exact ⟨hc, Or.inr ⟨he.crossings_eq_empty_iff.1 hx, fun hw => hne (by rw [← ht, ← hb, hw])⟩⟩

/-- The only crossing of a diagram is positive exactly when the diagram has a positive
crossing. -/
theorem isPositiveCrossing_iff_nonempty {T : TangleB a c} {p : ℝ × ℝ} (hp : T.crossings = {p}) :
    T.IsPositiveCrossing p ↔ {x | T.IsPositiveCrossing x}.Nonempty :=
  ⟨fun h => ⟨p, h⟩, fun ⟨x, hx⟩ => by
    have hxp : x = p := by simpa [hp] using hx.mem_crossings'
    exact hxp ▸ hx⟩

/-- The sign of the crossing does not depend on the drawing. Let `E` be a standard drawing of
`X⁺_{w,v}` or of `X⁻_{w,v}` with all strings directed downwards, and let `D` carry the two words
of `E` on a tangle diagram equivalent to that of `E`. Then `D` is elementary and has exactly one
crossing, which is positive for `X⁺_{w,v}` and not positive for `X⁻_{w,v}`. -/
theorem isPositiveCrossing_of_diagramEquivalent_isX {E : QDiagram a c} {pos : Bool}
    (hX : E.IsX pos t i) (hd : ∀ b ∈ E.tangle.botWord, b = true)
    (he : E.tangle.DiagramEquivalent D.tangle) (ht : D.topParen = E.topParen)
    (hb : D.botParen = E.botParen) :
    D.IsElementary ∧
      ∃ p : ℝ × ℝ, D.tangle.crossings = {p} ∧ (D.tangle.IsPositiveCrossing p ↔ pos = true) := by
  refine ⟨⟨t, i, E, Or.inl ⟨pos, hX⟩, he, ht, hb⟩, ?_⟩
  obtain ⟨-, -, -, ⟨q, hq⟩, -⟩ := isX_invariants hX
  obtain ⟨p, hp⟩ : ∃ p, D.tangle.crossings = {p} :=
    Set.encard_eq_one.1 (by rw [← he.encard_crossings_eq, hq, Set.encard_singleton])
  have hsign := (isPositiveCrossing_of_isX hX hd (p := q) (by rw [hq]; rfl)).2
  refine ⟨p, hp, ?_⟩
  rw [isPositiveCrossing_iff_nonempty hp, ← hsign, isPositiveCrossing_iff_nonempty hq,
    ← Set.image_nonempty (f := fun x : ℝ × ℝ => x.2 / D.tangle.height),
    ← DiagramEquivalenceSanity.image_positive_eq he, Set.image_nonempty]

/-! ### A drawing that is not standard

Not every elementary q-tangle diagram is a standard drawing: the strings of `T^±` need not be
vertical lines. -/

/-- The map of space over an injective map of the plane keeps the relation of lying in
front. -/
theorem inFront_planarMap_iff {ψ : ℝ × ℝ → ℝ × ℝ} (hψ : Function.Injective ψ)
    (p q : ℝ × ℝ × ℝ) : InFront (planarMap ψ p) (planarMap ψ q) ↔ InFront p q :=
  ⟨fun h => ⟨hψ h.1, h.2⟩, fun h => ⟨congrArg ψ h.1, h.2⟩⟩

/-- Three slanted parallel strands, obtained from three vertical strands by moving the point
`(x, y, t)` to `(x + t, y, t)`, with the word `(x (y z))` on the top line and `((x y) z)` on the
bottom line, are an elementary q-tangle diagram, the diagram `T⁺_{x,y,z,((x y) z)}` drawn with
slanted strings: the shear of the plane maps every horizontal line to itself. They are not a
standard drawing of any of the four families. -/
theorem exists_isElementary_slanted_strands (x y z : Bool) :
    ∃ D : QDiagram 3 0,
      (∀ i s, D.tangle.arc i s =
        (((strands [x, y, z]).arc i s).1 + ((strands [x, y, z]).arc i s).2.2,
          ((strands [x, y, z]).arc i s).2.1, ((strands [x, y, z]).arc i s).2.2)) ∧
      D.botParen = of x * of y * of z ∧ D.topParen = of x * (of y * of z) ∧ D.IsElementary ∧
      ¬ ∃ (t : FreeMagma Bool) (i : ℕ), (∃ pos : Bool, D.IsX pos t i) ∨ D.IsY t i ∨
        D.IsYInv t i ∨ ∃ (pos : Bool) (w₁ w₂ w₃ : FreeMagma Bool), D.IsT pos w₁ w₂ w₃ t i := by
  obtain ⟨⟨D₀, hD₀, -, hb₀, ht₀, hE₀⟩, -⟩ := exists_isT_strands x y z
  have hw : (strands [x, y, z]).width = 3 := by
    rw [strands_width_of_ne_nil (List.cons_ne_nil _ _)]
    norm_num
  have hgT := hasGenericProjection_strands [x, y, z]
  obtain ⟨L, hL⟩ : ∃ L : ℝ × ℝ →L[ℝ] ℝ × ℝ, ∀ p, L p = (p.1 + p.2, p.2) :=
    ⟨(ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ).prod
      (ContinuousLinearMap.snd ℝ ℝ ℝ), fun p => rfl⟩
  have hinj : Function.Injective L := by
    intro p q h
    rw [hL, hL] at h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    exact Prod.ext (by linarith) h2
  have hdet : det2 (L (1, 0)) (L (0, 1)) = 1 := by
    rw [hL, hL]
    simp [det2]
  obtain ⟨S, hS⟩ : ∃ S : TangleB 3 0, S.height = 1 ∧
      ∀ i s, S.arc i s = planarMap L ((strands [x, y, z]).arc i s) :=
    ⟨(strands [x, y, z]).planarImage L 4 1 (by norm_num) one_pos L.contDiff hinj.injOn
      (fun p _ => by rw [L.hasFDerivAt.fderiv, hdet]; exact one_ne_zero)
      (fun p hp => by
        rw [hw] at hp
        obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hp
        have h4' : p.2 < 1 := h4
        rw [hL]
        exact ⟨⟨by show 0 < p.1 + p.2; linarith, by show p.1 + p.2 < 4; linarith⟩, h3, h4'⟩)
      (fun u hu v hv => by
        rw [hw] at hu
        rw [hL]
        rcases hv with rfl | rfl
        · exact ⟨⟨by simpa using hu.1, by simp; linarith [hu.2]⟩, Or.inl rfl⟩
        · exact ⟨⟨by show 0 < u + 1; linarith [hu.1], by show u + 1 < 4; linarith [hu.2]⟩,
            Or.inr rfl⟩), rfl, fun i s => rfl⟩
  obtain ⟨hSh, hSa⟩ := hS
  have hmove : (strands [x, y, z]).IsPlaneMove S L :=
    ⟨fun i t _ => hSa i t, fun j => j.elim0, hinj.injOn,
      fun p _ => ⟨L, L.hasFDerivAt, by rw [hdet]; exact one_pos⟩⟩
  have hgS : S.HasGenericProjection := hmove.hasGenericProjection hgT
  have hcov : Covers (fun p : ℝ × ℝ => (p.1 + 1 * p.2, p.2)) (strands [x, y, z]) S := by
    have key : ∀ m ∈ (strands [x, y, z]).matchedPoints S, m.2 = planarMap L m.1 := by
      rintro m (⟨i, t, ht, rfl⟩ | ⟨j, -, -⟩)
      · exact hSa i t
      · exact j.elim0
    intro m hm m' hm'
    rw [key m hm, key m' hm']
    refine ⟨?_, (inFront_planarMap_iff hinj _ _).symm⟩
    show L (proj m.1) = ((proj m.1).1 + 1 * (proj m.1).2, (proj m.1).2)
    rw [hL, one_mul]
  have hlm : (strands [x, y, z]).IsLevelMove S :=
    ⟨hSh, fun s p => p.1 + s * p.2,
      ⟨by fun_prop, fun p => by simp, fun s _ t => isIncrDiffeo_add_const (s * t)⟩,
      hgT, hgS, S, IsReparam.refl S, hcov⟩
  have hwords := words_eq_of_move (Or.inl hlm)
  have hDS : IsQDiagram S (of x * (of y * of z)) (of x * of y * of z) :=
    ⟨hgS, by rw [← hwords.1, strands_topWord]; rfl, by rw [← hwords.2, strands_botWord]; rfl⟩
  have hE : (ofTangle S _ _ hDS).IsElementary :=
    isElementary_of_diagramEquivalent hE₀
      (by rw [hD₀]; exact DiagramEquivalent.of_move (Or.inl hlm)) ht₀.symm hb₀.symm
  refine ⟨ofTangle S _ _ hDS, fun i s => ?_, rfl, rfl, hE, ?_⟩
  · show S.arc i s = _
    rw [hSa]
    show ((L (proj _)).1, _, (L (proj _)).2) = _
    rw [hL]
    rfl
  have e1 : S.topWord = [x, y, z] := by rw [← hwords.1, strands_topWord]
  have e2 : S.botWord = [x, y, z] := by rw [← hwords.2, strands_botWord]
  rintro ⟨t, i, ⟨pos, hX⟩ | hY | hV | ⟨pos, w₁, w₂, w₃, hT⟩⟩
  · obtain ⟨p, hp⟩ := (isX_invariants hX).2.2.2.1
    have hp' : S.crossings = {p} := hp
    rw [hmove.crossings_eq, crossings_strands_eq_empty, Set.image_empty] at hp'
    exact Set.singleton_ne_empty _ hp'.symm
  · have h1 : S.topWord.length = S.botWord.length + 2 := (isY_invariants hY).2.2.2.2.1
    rw [e1, e2] at h1
    simp at h1
  · have h1 : S.botWord.length = S.topWord.length + 2 := (isYInv_invariants hV).2.2.2.2.1
    rw [e1, e2] at h1
    simp at h1
  · obtain ⟨-, ⟨l, M, ⟨f, g, hr⟩, hs⟩, -, -⟩ := hT
    have hcar : M.carrier = (strands l).carrier := by
      rw [← image_fst_orientedCarrier, hs.2.2, image_fst_orientedCarrier]
    have hF : ∀ s ∈ Set.Icc (0 : ℝ) 1, (S.arc 0 s).1 ∈
        Set.range (fun j : Fin l.length => f (1 / 2 + ((j : ℕ) : ℝ))) := by
      intro s hs'
      have h1 : S.arc 0 s = (f (M.arc 0 s).1, (M.arc 0 s).2.1, g (M.arc 0 s).2.2) :=
        hr.2.2.2.2.2.2.1 0 s
      have h2 : M.arc 0 s ∈ (strands l).carrier := hcar ▸ arc_mem_carrier M 0 hs'
      rcases h2 with h2 | h2
      · obtain ⟨_, ⟨j, rfl⟩, t', -, h3⟩ := h2
        exact ⟨j, by rw [h1, ← h3]; rfl⟩
      · obtain ⟨_, ⟨j, rfl⟩, -⟩ := h2
        exact j.elim0
    have hx : ∀ s, (S.arc 0 s).1 = 1 / 2 + (if x then 1 - s else s) := by
      intro s
      rw [hSa]
      show (L (proj _)).1 = _
      rw [hL]
      cases x <;> simp [strands, proj, Curve.strand]
    have hinjOn : Set.InjOn (fun s => (S.arc 0 s).1) (Set.Icc (0 : ℝ) 1) := by
      intro s _ s' _ h
      simp only [hx] at h
      cases x <;> simp at h <;> linarith
    exact ((Set.Icc_infinite zero_lt_one).image hinjOn)
      ((Set.finite_range _).subset (Set.image_subset_iff.2 hF))

/-! ### The marked letters form a subword -/

/-- A tree with two letters is the product of two letters. -/
theorem exists_eq_of_mul_of_of_length_eq_two {t : FreeMagma Bool} (h : t.length = 2) :
    ∃ x y : Bool, t = FreeMagma.of x * FreeMagma.of y := by
  have one : ∀ s : FreeMagma Bool, s.length = 1 → ∃ x : Bool, s = FreeMagma.of x := by
    intro s hs
    cases s with
    | of x => exact ⟨x, rfl⟩
    | mul p q =>
      have e : (p * q).length = p.length + q.length := rfl
      have := freeMagma_length_pos p
      have := freeMagma_length_pos q
      change (p * q).length = 1 at hs
      omega
  cases t with
  | of x =>
    change (1 : ℕ) = 2 at h
    omega
  | mul p q =>
    have e : (p * q).length = p.length + q.length := rfl
    have hp := freeMagma_length_pos p
    have hq := freeMagma_length_pos q
    change (p * q).length = 2 at h
    obtain ⟨x, rfl⟩ := one p (by omega)
    obtain ⟨y, rfl⟩ := one q (by omega)
    exact ⟨x, y, rfl⟩

/-- The word `((+ +) -)` has only one subword of two letters, at the first place: if it
is a tree of two letters with `(x y)` in the place of the leaf `i`, then `i = 0`, both `x` and
`y` are `+` and the second letter of the tree is `-`. -/
theorem substAt_eq_true_true_false {t : FreeMagma Bool} {i : ℕ} (hi : i < t.length) {x y : Bool}
    (h : substAt (of x * of y) t i = of true * of true * of false) :
    t.length = 2 ∧ i = 0 ∧ x = true ∧ y = true ∧
      ∃ a : Bool, t = FreeMagma.of a * FreeMagma.of false := by
  have hl := congrArg (fun w => (FreeMonoid.toList (toFreeMonoid w)).length) h
  obtain ⟨k1, k2⟩ := length_take_drop t hi
  have e3 : (FreeMonoid.toList (toFreeMonoid (of true * of true * of false :
      NonAssocWord Bool))).length = 3 := rfl
  have e2 : (FreeMonoid.toList (toFreeMonoid (of x * of y : NonAssocWord Bool))).length = 2 := rfl
  simp only [toList_substAt _ t hi, List.length_append, k1, e2, e3] at hl
  have ht : t.length = 2 := by omega
  obtain ⟨a, b, rfl⟩ := exists_eq_of_mul_of_of_length_eq_two ht
  have hi' : i < 2 := hi
  interval_cases i
  · have key : ∀ b x y : Bool, FreeMagma.of x * FreeMagma.of y * FreeMagma.of b =
        FreeMagma.of true * FreeMagma.of true * FreeMagma.of false →
        x = true ∧ y = true ∧ b = false := by decide
    obtain ⟨rfl, rfl, rfl⟩ := key b x y (WithOne.coe_injective h)
    exact ⟨rfl, rfl, rfl, rfl, a, rfl⟩
  · have key : ∀ a x y : Bool, FreeMagma.of a * (FreeMagma.of x * FreeMagma.of y) ≠
        FreeMagma.of true * FreeMagma.of true * FreeMagma.of false := by decide
    exact absurd (WithOne.coe_injective h) (key a x y)

/-- The two strings that cross are those of a subword of `w`. Take the diagram `X⁺_{w,v}` for
`w = (+ (+ -))` and `v = (+ -)`, in which the second and the third string cross, and put on its
two lines the words `((+ +) -)` and `((+ -) +)`, which have the same letters with other
parentheses. The second and the third letter of `((+ +) -)` do not form a subword, and the
q-tangle diagram so obtained is not elementary, although its tangle diagram is that of an
elementary one. -/
theorem not_isElementary_crossing_off_subword :
    ∃ (a c : ℕ) (E D : QDiagram a c), E.IsX true (FreeMagma.of true * FreeMagma.of true) 1 ∧
      E.topParen = of true * (of true * of false) ∧ E.botParen = of true * (of false * of true) ∧
      E.IsElementary ∧ D.tangle = E.tangle ∧ D.topParen = of true * of true * of false ∧
      D.botParen = of true * of false * of true ∧ ¬ D.IsElementary := by
  obtain ⟨a, c, E, hX, ht, hb, hE⟩ :=
    exists_isX true true false (FreeMagma.of true * FreeMagma.of true) (i := 1) (by decide)
  have hD : IsQDiagram E.tangle (of true * of true * of false) (of true * of false * of true) :=
    ⟨E.2.1, by rw [(words_eq E).1, ht]; rfl, by rw [(words_eq E).2, hb]; rfl⟩
  refine ⟨a, c, E, ofTangle E.tangle _ _ hD, hX, ht, hb, hE, rfl, rfl, rfl, ?_⟩
  rintro ⟨t, i, E', hE', -, ht', hb'⟩
  have ht'' : E'.topParen = of true * of true * of false := ht'.symm
  have hb'' : E'.botParen = of true * of false * of true := hb'.symm
  have wt : E'.tangle.topWord = [true, true, false] := by rw [(words_eq E').1, ht'']; rfl
  have wb : E'.tangle.botWord = [true, false, true] := by rw [(words_eq E').2, hb'']; rfl
  rcases hE' with ⟨pos, hX'⟩ | hY | hV | ⟨pos, w₁, w₂, w₃, hT⟩
  · have hi := (lt_length_of_isX_isY_isYInv (Or.inl ⟨pos, hX'⟩)).2
    obtain ⟨-, x, y, h1, h2⟩ := hX'
    obtain ⟨-, rfl, rfl, rfl, a', rfl⟩ := substAt_eq_true_true_false hi (h1.symm.trans ht'')
    have e : FreeMagma.of true * FreeMagma.of true * FreeMagma.of false =
        FreeMagma.of true * FreeMagma.of false * FreeMagma.of true :=
      WithOne.coe_injective (h2.symm.trans hb'')
    exact absurd e (by decide)
  · have h1 := (isY_invariants hY).2.2.2.2.1
    rw [wt, wb] at h1
    simp at h1
  · have h1 := (isYInv_invariants hV).2.2.2.2.1
    rw [wt, wb] at h1
    simp at h1
  · have h1 := (isT_invariants hT).2.2.2.2.1
    rw [wt, wb] at h1
    simp at h1

/-- Likewise the two end points that a cup joins are those of a subword of `w`. Take the diagram
`Y_{w,v}` for `w = (+ (+ -))` and `v = (+ -)`, in which a cup joins the second and the third
point of the top line, and put the word `((+ +) -)` on its top line, keeping `+` on the bottom
line. The q-tangle diagram so obtained is not elementary. -/
theorem not_isElementary_cup_off_subword :
    ∃ (a c : ℕ) (E D : QDiagram a c), E.IsY (FreeMagma.of true * FreeMagma.of true) 1 ∧
      E.topParen = of true * (of true * of false) ∧ E.botParen = of true ∧ E.IsElementary ∧
      D.tangle = E.tangle ∧ D.topParen = of true * of true * of false ∧ D.botParen = of true ∧
      ¬ D.IsElementary := by
  obtain ⟨a, c, E, hY, ht, hb, hE⟩ :=
    (exists_isY_isYInv true (FreeMagma.of true * FreeMagma.of true) (i := 1) (by decide)).1
  have hD : IsQDiagram E.tangle (of true * of true * of false) (of true) :=
    ⟨E.2.1, by rw [(words_eq E).1, ht]; rfl, by rw [(words_eq E).2, hb]; rfl⟩
  refine ⟨a, c, E, ofTangle E.tangle _ _ hD, hY, ht, hb, hE, rfl, rfl, rfl, ?_⟩
  rintro ⟨t, i, E', hE', -, ht', hb'⟩
  have ht'' : E'.topParen = of true * of true * of false := ht'.symm
  have hb'' : E'.botParen = of true := hb'.symm
  have wt : E'.tangle.topWord = [true, true, false] := by rw [(words_eq E').1, ht'']; rfl
  have wb : E'.tangle.botWord = [true] := by rw [(words_eq E').2, hb'']; rfl
  rcases hE' with ⟨pos, hX'⟩ | hY' | hV | ⟨pos, w₁, w₂, w₃, hT⟩
  · obtain ⟨-, -, -, -, x, y, h1, h2⟩ := isX_invariants hX'
    have e1 := congrArg List.length h1
    have e2 := congrArg List.length h2
    rw [wt] at e1
    rw [wb] at e2
    simp at e1 e2
    omega
  · have hi := (lt_length_of_isX_isY_isYInv (Or.inr (Or.inl hY'))).2
    obtain ⟨-, x, h1, -⟩ := hY'
    obtain ⟨-, -, rfl, hx, -⟩ := substAt_eq_true_true_false hi (h1.symm.trans ht'')
    exact absurd hx (by decide)
  · have h1 := (isYInv_invariants hV).2.2.2.2.1
    rw [wt, wb] at h1
    simp at h1
  · have h1 := (isT_invariants hT).2.2.2.2.1
    rw [wt, wb] at h1
    simp at h1

end TangleB.ElementaryQDiagramSanity
