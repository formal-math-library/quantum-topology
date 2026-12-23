/-
Tests of sliced diagrams turned upside down.
-/
import Canon.Published3.Tangle.UpsideDown
import Canon.Published3.Tangle.Writhe

/-!
# Tests of sliced diagrams upside down

* Turning a diagram upside down twice gives it back; vertical strands stay vertical strands, and in
  a composite the second diagram comes first.
* The writhe changes its sign.
* Isotopic diagrams without coupons are isotopic upside down, so the operation is defined on framed
  tangles.
* A cup becomes the cap with the same ends, and a positive crossing becomes a negative one.
-/

namespace Published3.UpsideDownSanity

universe u v

open Diagram.Layered

variable {I : Type u} {K : Type v} {bot top : K → List (TangleEnd I)}
  {s t r : List (TangleEnd I)}

/-- Turning an elementary tangle upside down twice gives it back. -/
theorem upsideDown_elementary (g : ElementaryTangle I K) :
    (ElementaryTangle.upsideDown (ElementaryTangle.upsideDown g)) = g := by
  rcases g with k | a | a | ⟨a, b, over⟩
  · rfl
  · exact congrArg Piece.cap (TangleEnd.flip_flip a)
  · exact congrArg Piece.cup (TangleEnd.flip_flip a)
  · exact congrArg (Piece.cross a b) (Bool.not_not over)

/-- Turning a diagram upside down twice gives it back. -/
theorem upsideDown_upsideDown (T : SlicedTangle bot top s t) : T.upsideDown.upsideDown = T := by
  have h (l : SimpleTangle I K) : SimpleTangle.upsideDown (SimpleTangle.upsideDown l) = l :=
    Prod.ext rfl (Prod.ext (upsideDown_elementary l.2.1) rfl)
  refine Subtype.ext ?_
  show ((((T.1.map SimpleTangle.upsideDown).reverse).map SimpleTangle.upsideDown).reverse) = T.1
  rw [List.map_reverse, List.reverse_reverse, List.map_map]
  exact (List.map_congr_left fun l _ => h l).trans (List.map_id T.1)

/-- Vertical strands upside down are vertical strands. -/
theorem upsideDown_id (s : List (TangleEnd I)) :
    (SlicedTangle.id s : SlicedTangle bot top s s).upsideDown = SlicedTangle.id s :=
  rfl

/-- A composite upside down is the composite in the opposite order. -/
theorem upsideDown_comp (T : SlicedTangle bot top s t) (T' : SlicedTangle bot top t r) :
    (T.comp T').upsideDown = T'.upsideDown.comp T.upsideDown := by
  refine Subtype.ext ?_
  show ((T.1 ++ T'.1).map SimpleTangle.upsideDown).reverse = _
  rw [List.map_append, List.reverse_append]
  rfl

/-- An elementary tangle has the opposite sign upside down. -/
theorem sign_upsideDown (g : ElementaryTangle I K) :
    ElementaryTangle.sign (ElementaryTangle.upsideDown g) = -ElementaryTangle.sign g := by
  rcases g with k | a | a | ⟨a, b, over⟩
  · rfl
  · rfl
  · rfl
  · show (if !over then (1 : ℤ) else -1) * (if b.2 = a.2 then 1 else -1) =
      -((if over then 1 else -1) * if a.2 = b.2 then 1 else -1)
    rw [if_congr (eq_comm (a := b.2)) rfl rfl]
    by_cases h : a.2 = b.2 <;> cases over <;> simp [h]

/-- **The writhe changes its sign.** -/
theorem writhe_upsideDown (T : SlicedTangle bot top s t) : T.upsideDown.writhe = -T.writhe := by
  show ((((T.1.map SimpleTangle.upsideDown).reverse).map
    fun l => ElementaryTangle.sign l.2.1).sum : ℤ) = _
  rw [List.map_reverse, List.sum_reverse, List.map_map, SlicedTangle.writhe]
  induction T.1 with
  | nil => rfl
  | cons l w ih =>
    rw [List.map_cons, List.sum_cons, ih, List.map_cons, List.sum_cons, neg_add]
    exact congrArg (· + _) (sign_upsideDown l.2.1)

/-! ### Elementary tangles -/

/-- A diagram made of one elementary tangle becomes the elementary tangle upside down. -/
theorem upsideDown_ofElementary (g : ElementaryTangle I K) :
    (SlicedTangle.ofElementary (bot := bot) (top := top) g).upsideDown.1 =
      (SlicedTangle.ofElementary (bot := top) (top := bot) (ElementaryTangle.upsideDown g)).1 :=
  rfl

/-- The cup whose left end points up becomes the cap whose left end points up. -/
theorem upsideDown_cup (i : I) :
    ElementaryTangle.upsideDown (Piece.cup (i, true) : ElementaryTangle I K) =
      Piece.cap (i, false) :=
  rfl

/-- A crossing of two rising strands in which the strand from the lower left passes over becomes one
in which it passes under. -/
theorem upsideDown_cross (i j : I) :
    ElementaryTangle.upsideDown (Piece.cross (i, true) (j, true) true : ElementaryTangle I K) =
      Piece.cross (j, true) (i, true) false :=
  rfl

/-! ### Isotopy -/

/-- A local move between words of simple tangles without coupons, both turned upside down, is a
local move again, perhaps in the other direction. -/
theorem move_upsideDown [IsEmpty K] {M M' : List (SimpleTangle I K)}
    (h : Move TangleEnd.flip bot top M M') :
    Move TangleEnd.flip top bot (M.map SimpleTangle.upsideDown).reverse
        (M'.map SimpleTangle.upsideDown).reverse ∨
      Move TangleEnd.flip top bot (M'.map SimpleTangle.upsideDown).reverse
        (M.map SimpleTangle.upsideDown).reverse := by
  rcases h with ⟨g, h, m, rfl, rfl⟩ | ⟨x, rfl, rfl⟩ | ⟨x, rfl, rfl⟩ | ⟨z, x, o, rfl, rfl⟩ |
    ⟨z, x, o, rfl, rfl⟩ | ⟨x, y, o, rfl, rfl⟩ | ⟨x, y, z, o, rfl, rfl⟩ | ⟨z, f, o, -, -⟩
  · refine .inr (.inl ⟨ElementaryTangle.upsideDown g, ElementaryTangle.upsideDown h, m, ?_, ?_⟩)
    · exact congrArg₂ (fun x y => [([], ElementaryTangle.upsideDown g, m ++ x),
        (y ++ m, ElementaryTangle.upsideDown h, [])])
        (ElementaryTangle.bottom_upsideDown top h).symm (ElementaryTangle.top_upsideDown bot g).symm
    · exact congrArg₂ (fun x y => [(y ++ m, ElementaryTangle.upsideDown h, []),
        ([], ElementaryTangle.upsideDown g, m ++ x)])
        (ElementaryTangle.top_upsideDown bot h).symm (ElementaryTangle.bottom_upsideDown top g).symm
  · refine .inl (.inr (.inr (.inl ⟨TangleEnd.flip x, ?_, rfl⟩)))
    rw [TangleEnd.flip_flip]
    rfl
  · refine .inl (.inr (.inl ⟨TangleEnd.flip x, rfl, rfl⟩))
  · refine .inr (.inr (.inr (.inr (.inr (.inl ⟨z, TangleEnd.flip x, o, ?_, ?_⟩)))))
    · rw [TangleEnd.flip_flip]
      cases o <;> rfl
    · rw [TangleEnd.flip_flip]
      rfl
  · refine .inr (.inr (.inr (.inr (.inl ⟨z, TangleEnd.flip x, o, ?_, ?_⟩))))
    · rw [TangleEnd.flip_flip]
      cases o <;> rfl
    · rw [TangleEnd.flip_flip]
      rfl
  · refine .inl (.inr (.inr (.inr (.inr (.inr (.inl ⟨x, y, o, ?_, rfl⟩))))))
    cases o <;> rfl
  · exact .inl (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨z, y, x, !o, rfl, rfl⟩)))))))
  · exact isEmptyElim f

/-- A word of simple tangles with further vertical strands beside it, turned upside down. -/
theorem upsideDown_whisker (p q : List (TangleEnd I)) (M : List (SimpleTangle I K)) :
    ((M.map (Layer.whisker p q)).map SimpleTangle.upsideDown).reverse =
      ((M.map SimpleTangle.upsideDown).reverse).map (Layer.whisker p q) := by
  rw [List.map_reverse, List.map_map, List.map_map]
  rfl

/-- **Isotopic diagrams without coupons are isotopic upside down.** -/
theorem isotopic_upsideDown [IsEmpty K] {T T' : SlicedTangle bot top s t}
    (h : RegularIsotopic T T') : RegularIsotopic T.upsideDown T'.upsideDown := by
  refine Relation.EqvGen.rec (fun T T' h => ?_) (fun T => .refl _) (fun _ _ _ h => .symm _ _ h)
    (fun _ _ _ _ _ h h' => .trans _ _ _ h h') h
  obtain ⟨B, C, M, M', p, q, hM, h1, h2⟩ := h
  have key : ∀ {S : SlicedTangle bot top s t} {N : List (SimpleTangle I K)},
      S.1 = B ++ N.map (Layer.whisker p q) ++ C → S.upsideDown.1 =
        (C.map SimpleTangle.upsideDown).reverse ++
          ((N.map SimpleTangle.upsideDown).reverse).map (Layer.whisker p q) ++
            (B.map SimpleTangle.upsideDown).reverse := by
    intro S N h
    show (S.1.map SimpleTangle.upsideDown).reverse = _
    rw [h, List.map_append, List.map_append, List.reverse_append, List.reverse_append,
      upsideDown_whisker, List.append_assoc]
  rcases move_upsideDown hM with hM | hM
  · exact .rel _ _ ⟨_, _, _, _, p, q, hM, key h1, key h2⟩
  · exact .symm _ _ (.rel _ _ ⟨_, _, _, _, p, q, hM, key h2, key h1⟩)

end Published3.UpsideDownSanity
