/-
Tests for the moves of marked knot diagrams.
-/
import Canon.BorderedKnot.KauffmanState.Sanity
import Canon.Lemmas.Diagram.SlicedColouring
import Canon.Lemmas.Diagram.StripTangleMoves
import Canon.Lemmas.Links2.ThreeColouring
import Canon.Published2.BridgeMove

/-!
# Tests for the moves of marked knot diagrams

* The moves do not change the number of colourings with three colours, so no sequence of them joins
  the circle to the trefoil.
* Bridge moves keep the number of crossings.  Bridge moves and pointed Reidemeister moves keep the
  marked minimum with its direction, and a crossing above the marked minimum turns it round.
* Examples of the moves.  The closure of `σ₁` is joined to the circle.
-/

namespace Published2.BridgeMove.Sanity

open Diagram BorderedKnot Diagram.Sliced Relation ThreeColouring

/-! ### Colourings with three colours -/

theorem crossings {e e' : Elementary} (he : e.isCross) (he' : e'.isCross) (h : e ≠ e') :
    e = .crossPos ∧ e' = .crossNeg ∨ e = .crossNeg ∧ e' = .crossPos := by
  cases e <;> cases e' <;> simp_all [Elementary.isCross]

/-- The turn of a colour in another one, as a bijection. -/
theorem sum_reflect (x : ZMod 3) (g : ZMod 3 → ZMod 3 → ℤ) :
    ∑ i, g (2 * x - i) i = ∑ i, g i (2 * x - i) := by
  rw [← Equiv.sum_comp (Equiv.subLeft (2 * x))]
  simp

theorem isSame_bridgePicture {M M' : List (List Elementary)} (h : BridgePicture M M') :
    IsSame M M' := by
  cases h with
  | pair =>
    refine ⟨1, 1, rfl, by decide, fun f u hu => ?_⟩
    rcases u with _ | ⟨x, u⟩ <;> simp at hu
    simp [Weights.wordOp, rowOp_id, rowOp_max, rowOp_min, rowOp_nil]
  | pair' =>
    refine ⟨1, 1, rfl, by decide, fun f u hu => ?_⟩
    rcases u with _ | ⟨x, u⟩ <;> simp at hu
    simp [Weights.wordOp, rowOp_id, rowOp_max, rowOp_min, rowOp_nil]
  | tridentMax e e' he he' h =>
    rcases crossings he he' h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    all_goals
      refine ⟨3, 1, by decide, by decide, fun f u hu => ?_⟩
      rcases u with _ | ⟨x, u⟩ <;> simp at hu
      simp only [Weights.wordOp, rowOp_id, rowOp_max, rowOp_nil, rowOp_pos, rowOp_neg]
    exact sum_reflect x fun a b => f (a :: x :: b :: u)
  | tridentMin e e' he he' h =>
    rcases crossings he he' h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    all_goals
      refine ⟨1, 3, by decide, by decide, fun f u hu => ?_⟩
      rcases u with _ | ⟨x, _ | ⟨y, _ | ⟨z, u⟩⟩⟩ <;> simp at hu
      simp only [Weights.wordOp, rowOp_id, rowOp_min, rowOp_nil, rowOp_pos, rowOp_neg]
    · exact if_congr (by constructor <;> rintro rfl <;> ring) rfl rfl
    · split_ifs with h <;> simp [h]
  | commutation e e' j =>
    have he : ∀ (e : Elementary) b, simpleEnds [e] b = e.ends b := fun e b => by simp [simpleEnds]
    have he' : ∀ b, simpleEnds (List.replicate j .id ++ [e']) b = j + e'.ends b := fun b => by
      simp [simpleEnds, Weights.ends_pieces]
    have hl := colour.same_split_left [e] (List.replicate j .id ++ [e'])
    have hr := colour.same_split_right [e] (List.replicate j .id ++ [e'])
    rw [Weights.ends_append] at hl hr
    simp only [he, he'] at hl hr
    refine ⟨e.ends false + j + e'.ends false, e.ends true + j + e'.ends true, ?_, ?_,
      fun f u hu => ?_⟩
    · simp only [IsSliced, ends_pad, he]
      omega
    · simp only [IsSliced, ends_pad, he]
      omega
    · rw [add_assoc] at hu
      have := (hl f u hu).symm.trans (hr f u hu)
      simp only [pad, List.replicate_add, List.append_assoc, List.replicate_zero, List.append_nil,
        List.nil_append] at this ⊢
      exact this

theorem isSame_reidemeisterPicture {M M' : List (List Elementary)} (h : ReidemeisterPicture M M') :
    IsSame M M' := by
  cases h with
  | firstMax e he =>
    cases e <;> simp [Elementary.isCross] at he
    all_goals
      refine ⟨2, 0, by decide, by decide, fun f u _ => ?_⟩
      simp [Weights.wordOp, rowOp_max, rowOp_nil, rowOp_pos, rowOp_neg, two_mul]
  | firstMin e he =>
    cases e <;> simp [Elementary.isCross] at he
    all_goals
      refine ⟨0, 2, by decide, by decide, fun f u hu => ?_⟩
      rcases u with _ | ⟨x, _ | ⟨y, u⟩⟩ <;> simp at hu
      simp only [Weights.wordOp, rowOp_min, rowOp_nil, rowOp_pos, rowOp_neg]
      exact if_congr (by grind) rfl rfl
  | second e e' he he' h =>
    rcases crossings he he' h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    all_goals
      refine ⟨2, 2, by decide, by decide, fun f u hu => ?_⟩
      rcases u with _ | ⟨x, _ | ⟨y, u⟩⟩ <;> simp at hu
      simp [Weights.wordOp, rowOp_nil, rowOp_pos, rowOp_neg]
  | third e₁ e₂ e₃ h₁ h₂ h₃ h =>
    cases e₁ <;> simp [Elementary.isCross] at h₁ <;>
      cases e₂ <;> simp [Elementary.isCross] at h₂ <;>
      cases e₃ <;> simp [Elementary.isCross] at h₃ h
    all_goals
      refine ⟨3, 3, by decide, by decide, fun f u hu => ?_⟩
      rcases u with _ | ⟨x, _ | ⟨y, _ | ⟨z, u⟩⟩⟩ <;> simp at hu
      simp only [Weights.wordOp, rowOp_id, rowOp_nil, rowOp_pos, rowOp_neg]
      ring_nf

/-- A replacement by a picture with as many colourings does not change the number of colourings of a
diagram. -/
theorem wordOp_eq_of_isReplacement {M M' B : List (List Elementary)} {D D' : MarkedSlicedDiagram}
    (hM : M ≠ []) (h : IsSame M M') (hr : IsReplacement M M' B D D') (f : List (ZMod 3) → ℤ) :
    colour.wordOp D.word f [] = colour.wordOp D'.word f [] := by
  obtain ⟨b, t, hb, hb', h⟩ := h
  obtain ⟨A, l, r, h1, h2, -⟩ := hr
  have hD := D.closed.1
  rw [h1, List.append_assoc] at hD
  obtain ⟨m, hA, hMB⟩ := Weights.isSliced_split hD
  obtain ⟨s, M, rfl⟩ := List.exists_cons_of_ne_nil hM
  have hm : m = l + t + r := by
    have h3 := hMB.1
    have h4 := hb.1
    rw [ends_pad, h4] at h3
    exact h3.symm
  simp only [h1, h2, Weights.wordOp_append]
  refine colour.wordOp_congr hA fun z hz => ?_
  rw [colour.wordOp_map_pad hb l r _ (by simp at hz; omega),
    colour.wordOp_map_pad hb' l r _ (by simp at hz; omega)]
  refine Weights.under_congr l fun p q hpq hp => h _ _ ?_
  have := congrArg List.length hpq
  simp at this hz
  omega

variable {M M' B : List (List Elementary)} {D D' : MarkedSlicedDiagram}

theorem isReplacement_symm (h : IsReplacement M M' B D D') : IsReplacement M' M B D' D :=
  let ⟨A, l, r, h1, h2, h3, h4⟩ := h
  ⟨A, l, r, h2, h1, h3.symm, h4.symm⟩

/-- The moves can be undone. -/
theorem isMarkedMove_symm (h : IsMarkedMove D D') : IsMarkedMove D' D := by
  rcases h with ⟨M, M', B, hM, hB, h⟩ | ⟨M, M', B, hM, hB, h⟩ | ⟨e, he, h⟩
  · exact .inl ⟨M', M, B, hM.symm, hB, isReplacement_symm h⟩
  · exact .inr (.inl ⟨M', M, B, hM.symm, hB, isReplacement_symm h⟩)
  · exact .inr (.inr ⟨e, he, h.symm.imp isReplacement_symm isReplacement_symm⟩)

/-- The number of colourings of a diagram with three colours. -/
def colourings (D : MarkedSlicedDiagram) : ℤ :=
  colour.wordOp D.word (fun _ => 1) []

theorem colourings_eq_of_isReplacement (h : IsSame M M') (hM : M' ≠ [])
    (hr : IsReplacement M M' B D D' ∨ IsReplacement M M' B D' D) :
    colourings D = colourings D' := by
  rcases hr with hr | hr
  · exact (wordOp_eq_of_isReplacement hM h.symm (isReplacement_symm hr) _).symm
  · exact wordOp_eq_of_isReplacement hM h.symm (isReplacement_symm hr) _

/-- The moves do not change the number of colourings with three colours. -/
theorem colourings_eq_of_isMarkedMove (h : IsMarkedMove D D') : colourings D = colourings D' := by
  rcases h with ⟨M, M', B, hM | hM, -, h⟩ | ⟨M, M', B, hM | hM, -, h⟩ | ⟨e, he, h⟩
  · exact colourings_eq_of_isReplacement (isSame_bridgePicture hM) (by cases hM <;> simp) (.inl h)
  · exact colourings_eq_of_isReplacement (isSame_bridgePicture hM) (by cases hM <;> simp)
      (.inr (isReplacement_symm h))
  · exact colourings_eq_of_isReplacement (isSame_reidemeisterPicture hM) (by cases hM <;> simp)
      (.inl h)
  · exact colourings_eq_of_isReplacement (isSame_reidemeisterPicture hM) (by cases hM <;> simp)
      (.inr (isReplacement_symm h))
  · exact colourings_eq_of_isReplacement (isSame_reidemeisterPicture (.firstMin e he)) (by simp)
      (h.imp_right isReplacement_symm)

open KauffmanStateSanity

/-- Value.  The circle has three colourings and the trefoil nine. -/
theorem colourings_values : colourings circle = 3 ∧ colourings trefoil = 9 := by
  constructor <;>
    simp only [colourings, circle, trefoil, Sliced.Example.trefoil, Weights.wordOp, rowOp_max,
      rowOp_min, rowOp_nil, rowOp_pos, rowOp_id] <;> decide

/-- **No sequence of moves unknots the trefoil.** -/
theorem not_eqvGen_circle_trefoil : ¬ EqvGen IsMarkedMove circle trefoil := by
  have key : ∀ {D D'}, EqvGen IsMarkedMove D D' → colourings D = colourings D' := fun h => by
    induction h with
    | rel _ _ h => exact colourings_eq_of_isMarkedMove h
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  intro h
  have := key h
  rw [colourings_values.1, colourings_values.2] at this
  omega

/-! ### What the moves keep -/

/-- Bridge moves keep the number of crossings. -/
theorem crossingNumber_eq_of_isBridgeMove (h : IsBridgeMove D D') :
    crossingNumber D.word = crossingNumber D'.word := by
  obtain ⟨M, M', B, hM, -, A, l, r, h1, h2, -⟩ := h
  have key : ∀ {M M'}, BridgePicture M M' → crossingNumber M = crossingNumber M' := by
    intro M M' h
    cases h with
    | pair => decide
    | pair' => decide
    | tridentMax e e' he he' h => rcases crossings he he' h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
    | tridentMin e e' he he' h => rcases crossings he he' h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
    | commutation e e' j =>
      have h : Elementary.id.isCross = false := rfl
      simp [crossingNumber, pad, List.countP_replicate, List.countP_cons, h, add_comm]
  have hp : ∀ L, crossingNumber (L.map (pad l r)) = crossingNumber L := fun L =>
    crossingNumber_map_pad L l r
  simp only [h1, h2, crossingNumber_append, hp]
  rcases hM with hM | hM
  · rw [key hM]
  · rw [key hM]

/-- Bridge moves and pointed Reidemeister moves keep the marked minimum and the directions of its
two strands. -/
theorem minimum_eq (h : IsBridgeMove D D' ∨ IsPointedReidemeisterMove D D') :
    D.word.getLast? = D'.word.getLast? ∧
      D.dir.getD (D.word.length - 1) [] = D'.dir.getD (D'.word.length - 1) [] := by
  obtain ⟨M, M', B, hB, A, l, r, h1, h2, -, h3⟩ : ∃ M M' B, B ≠ [] ∧ IsReplacement M M' B D D' := by
    rcases h with ⟨M, M', B, -, h⟩ | ⟨M, M', B, -, h⟩ <;> exact ⟨M, M', B, h⟩
  refine ⟨by rw [h1, h2, List.getLast?_append_of_ne_nil _ hB,
    List.getLast?_append_of_ne_nil _ hB], ?_⟩
  have hB := List.length_pos_of_ne_nil hB
  have := congrArg (fun l => l.getD (B.length - 1) []) h3
  simp only [List.getD_eq_getElem?_getD, List.getElem?_drop] at this ⊢
  rw [h1, h2]
  convert this using 3 <;> simp <;> omega

/-! ### Examples -/

/-- The circle with another maximum on the left and another minimum on the right. -/
def bentLeft : MarkedSlicedDiagram :=
  ⟨[[.max], [.max, .id, .id], [.id, .min, .id], [.min]],
    [[], [true, false], [true, false, true, false], [true, false], []],
    by decide, by decide, by decide⟩

/-- The same curve with the two maxima at other heights. -/
def bentRight : MarkedSlicedDiagram :=
  ⟨[[.max], [.id, .id, .max], [.id, .min, .id], [.min]],
    [[], [true, false], [true, false, true, false], [true, false], []],
    by decide, by decide, by decide⟩

/-- The same curve with a curl. -/
def bentCurl : MarkedSlicedDiagram :=
  ⟨[[.max], [.max, .id, .id], [.id, .crossNeg, .id], [.id, .min, .id], [.min]],
    [[], [true, false], [true, false, true, false], [true, true, false, false], [true, false], []],
    by decide, by decide, by decide⟩

/-- Example.  Pair creation, the commutation of two maxima, and a trident move. -/
theorem isBridgeMove_examples :
    IsBridgeMove circle bentLeft ∧ IsBridgeMove bentLeft bentRight ∧
      IsBridgeMove curlDiagram bentCurl :=
  ⟨⟨_, _, [[.min]], .inl .pair, by simp, [[.max]], 0, 1, rfl, rfl, rfl, rfl⟩,
    ⟨_, _, [[.id, .min, .id], [.min]], .inr (.commutation .max .max 0), by simp, [], 0, 0,
      rfl, rfl, rfl, rfl⟩,
    ⟨_, _, [[.id, .min, .id], [.min]], .inl (.tridentMax .crossPos .crossNeg rfl rfl (by decide)),
      by simp, [[.max]], 0, 1, rfl, rfl, rfl, rfl⟩⟩

/-- Example.  The closure of `σ₁` is joined to the circle by moves away from the marked point. -/
theorem eqvGen_curl_circle :
    EqvGen (fun D D' => IsBridgeMove D D' ∨ IsPointedReidemeisterMove D D') curlDiagram circle :=
  .trans _ _ _ (.rel _ _ (.inl isBridgeMove_examples.2.2))
    (.trans _ bentLeft _
      (.rel _ _ (.inr ⟨_, _, [[.min]], .inr (.firstMin .crossNeg rfl), by simp,
        [[.max], [.max, .id, .id]], 1, 1, rfl, rfl, rfl, rfl⟩))
      (.symm _ _ (.rel _ _ (.inl isBridgeMove_examples.1))))

/-- The circle with a crossing above the marked minimum. -/
def turned : MarkedSlicedDiagram :=
  ⟨[[.max], [.crossPos], [.min]], [[], [true, false], [false, true], []],
    by decide, by decide, by decide⟩

/-- Example.  The marked minimum of the circle is turned round, which no bridge move and no pointed
Reidemeister move does.  So the circle is joined to the circle with the other direction. -/
theorem isMarkedMove_turned :
    IsMarkedMove circle turned ∧ ¬ IsBridgeMove circle turned ∧
      ¬ IsPointedReidemeisterMove circle turned ∧
      IsPointedReidemeisterMove circleReverse turned := by
  refine ⟨.inr (.inr ⟨.crossPos, rfl, .inl ⟨[[.max]], 0, 0, rfl, rfl, rfl, rfl⟩⟩),
    fun h => ?_, fun h => ?_,
    ⟨_, _, [[.min]], .inl (.firstMax .crossPos rfl), by simp, [], 0, 0, rfl, rfl, rfl, rfl⟩⟩
  · exact absurd (minimum_eq (.inl h)).2 (by decide)
  · exact absurd (minimum_eq (.inr h)).2 (by decide)

/-- Example.  The second Reidemeister move. -/
theorem isPointedReidemeisterMove_second : ∃ D, IsPointedReidemeisterMove bentLeft D ∧
    D.word = [[.max], [.max, .id, .id], [.id, .crossPos, .id], [.id, .crossNeg, .id],
      [.id, .min, .id], [.min]] :=
  ⟨⟨_, [[], [true, false], [true, false, true, false], [true, true, false, false],
      [true, false, true, false], [true, false], []], by decide, by decide, by decide⟩,
    ⟨_, _, [[.id, .min, .id], [.min]], .inl (.second .crossPos .crossNeg rfl rfl (by decide)),
      by simp, [[.max], [.max, .id, .id]], 1, 1, rfl, rfl, rfl, rfl⟩, rfl⟩

/-- Example.  The third Reidemeister move, in two diagrams with three crossings. -/
theorem isPointedReidemeisterMove_third : ∃ D D', IsPointedReidemeisterMove D D' ∧
    D.word = [[.max], [.max, .id, .id], [.crossPos, .id, .id], [.id, .crossPos, .id],
      [.crossPos, .id, .id], [.min, .id, .id], [.min]] ∧
    D'.word = [[.max], [.max, .id, .id], [.id, .crossPos, .id], [.crossPos, .id, .id],
      [.id, .crossPos, .id], [.min, .id, .id], [.min]] :=
  ⟨⟨_, [[], [true, false], [true, false, true, false], [false, true, true, false],
      [false, true, true, false], [true, false, true, false], [true, false], []],
      by decide, by decide, by decide⟩,
    ⟨_, [[], [true, false], [true, false, true, false], [true, true, false, false],
      [true, true, false, false], [true, false, true, false], [true, false], []],
      by decide, by decide, by decide⟩,
    ⟨_, _, [[.min, .id, .id], [.min]],
      .inl (.third .crossPos .crossPos .crossPos rfl rfl rfl (.inl rfl)), by simp,
      [[.max], [.max, .id, .id]], 0, 1, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩

end Published2.BridgeMove.Sanity
