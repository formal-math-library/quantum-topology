/-
Tests for the reversal of components in sliced diagrams.
-/
import Canon.Published3.Tangle.Reorient
import Canon.Published3.Tangle.SlicedTangleOperations
import Canon.Published3.Tangle.Writhe

/-!
# Tests for the reversal of components

* Reversing no component changes nothing, and reversing the same components twice gives the diagram
  back.  Reversing `ε` and then `ε'` reverses the components that lie in exactly one of the two.
* The ends of the chosen colours change their directions and the other ends stay.
* A crossing changes its sign exactly if one of its two strands is reversed; the self-writhes stay.
* The Hopf link has writhe `2`; after the reversal of one component it has writhe `-2`, and after
  the reversal of both it has writhe `2`.
* Reversal respects composition and regular isotopy.
-/

namespace Published3.ReorientSanity

open Diagram.Layered

universe u v

variable {I : Type u} {K : Type v}

/-- An end of a chosen colour changes its direction and keeps its colour. -/
theorem reorient_of_true {ε : I → Bool} {i : I} (h : ε i = true) (up : Bool) :
    TangleEnd.reorient ε (i, up) = (i, !up) :=
  if_pos h

/-- An end of another colour stays. -/
theorem reorient_of_false {ε : I → Bool} {i : I} (h : ε i = false) (up : Bool) :
    TangleEnd.reorient ε (i, up) = (i, up) :=
  if_neg (by simp [h])

/-- Two reversals of an end, one after the other, reverse it if exactly one of them does. -/
theorem end_reorient_reorient (ε ε' : I → Bool) (e : TangleEnd I) :
    TangleEnd.reorient ε' (TangleEnd.reorient ε e) =
      TangleEnd.reorient (fun i => ε i ^^ ε' i) e := by
  obtain ⟨i, up⟩ := e
  cases h : ε i <;> cases h' : ε' i <;> simp [TangleEnd.reorient, TangleEnd.flip, h, h']

/-- Two reversals of a simple tangle. -/
theorem simple_reorient_reorient (ε ε' : I → Bool) (l : SimpleTangle I K) :
    SimpleTangle.reorient ε' (SimpleTangle.reorient ε l) =
      SimpleTangle.reorient (fun i => ε i ^^ ε' i) l := by
  obtain ⟨p, k | a | a | ⟨a, b, over⟩, q⟩ := l <;>
    simp [SimpleTangle.reorient, ElementaryTangle.reorient, end_reorient_reorient]

/-- Reversing no component of a simple tangle changes nothing. -/
theorem simple_reorient_false (l : SimpleTangle I K) :
    SimpleTangle.reorient (fun _ => false) l = l := by
  have h : TangleEnd.reorient (fun _ : I => false) = id := rfl
  simp [SimpleTangle.reorient, ElementaryTangle.reorient, h]

/-- A crossing changes its sign exactly if one of its two strands is reversed. -/
theorem sign_reorient (ε : I → Bool) (a b : TangleEnd I) (over : Bool) :
    ElementaryTangle.sign (ElementaryTangle.reorient ε (.cross a b over : ElementaryTangle I K)) =
      (if ε a.1 = ε b.1 then 1 else -1) *
        ElementaryTangle.sign (Piece.cross a b over : ElementaryTangle I K) := by
  obtain ⟨i, p⟩ := a
  obtain ⟨j, q⟩ := b
  cases h : ε i <;> cases h' : ε j <;> cases p <;> cases q <;> cases over <;>
    simp [ElementaryTangle.reorient, ElementaryTangle.sign, TangleEnd.reorient, TangleEnd.flip,
      Piece.cross, h, h']

variable [IsEmpty K] {bot top : K → List (TangleEnd I)} {s t r : List (TangleEnd I)}

/-- Reversing the components chosen by `ε`, and then those chosen by `ε'`, reverses the components
chosen by exactly one of the two. -/
theorem reorient_reorient (ε ε' : I → Bool) (T : SlicedTangle bot top [] []) :
    (T.reorient ε).reorient ε' = T.reorient fun i => ε i ^^ ε' i :=
  Subtype.ext (by simp [SlicedTangle.reorient, simple_reorient_reorient])

/-- Reversing no component changes nothing. -/
theorem reorient_false (T : SlicedTangle bot top [] []) : T.reorient (fun _ => false) = T :=
  Subtype.ext ((List.map_congr_left fun l _ => simple_reorient_false l).trans (List.map_id _))

/-- Reversing the same components twice gives the diagram back. -/
theorem reorient_self (ε : I → Bool) (T : SlicedTangle bot top [] []) :
    (T.reorient ε).reorient ε = T := by
  have h : (fun i => ε i ^^ ε i) = fun _ => false := funext fun i => Bool.xor_self (ε i)
  have h' (l : SimpleTangle I K) : SimpleTangle.reorient ε (SimpleTangle.reorient ε l) = l := by
    rw [simple_reorient_reorient, h, simple_reorient_false]
  exact Subtype.ext ((List.map_map ..).trans
    ((List.map_congr_left fun l _ => h' l).trans (List.map_id _)))

/-- Reversal respects composition. -/
theorem reorient_comp (ε : I → Bool) (T : SlicedTangle bot top s t)
    (T' : SlicedTangle bot top t r) :
    (T.comp T').reorient ε = (T.reorient ε).comp (T'.reorient ε) :=
  Subtype.ext (by simp [SlicedTangle.reorient, SlicedTangle.comp])

/-- The self-writhes do not depend on the orientations of the components. -/
theorem selfWrithe_reorient [DecidableEq I] (ε : I → Bool) (T : SlicedTangle bot top s t) (k : I) :
    (T.reorient ε).selfWrithe k = T.selfWrithe k := by
  have h (e : TangleEnd I) : (e.reorient ε).1 = e.1 := by
    unfold TangleEnd.reorient TangleEnd.flip
    split_ifs <;> rfl
  unfold SlicedTangle.selfWrithe SlicedTangle.reorient
  rw [List.map_map]
  congr 2
  funext ⟨p, g, q⟩
  obtain c | a | a | ⟨a, b, over⟩ := g
  · rfl
  · rfl
  · rfl
  · by_cases h' : a.1 = k ∧ b.1 = k
    · refine (if_pos (by simpa [h] using h')).trans (Eq.trans ?_ (if_pos h').symm)
      exact (sign_reorient ε a b over).trans (by simp [h'.1, h'.2, Piece.cross])
    · exact (if_neg (by simpa [h] using h')).trans (if_neg h').symm

/-- The Hopf link with two positive crossings and the components `false` and `true`. -/
def hopfLink : SlicedTangle (PEmpty.elim : PEmpty.{1} → List (TangleEnd Bool)) PEmpty.elim [] [] :=
  ⟨[([], .cup (false, true), []), ([(false, true)], .cup (true, true), [(false, false)]),
    ([], .cross (false, true) (true, true) true, [(true, false), (false, false)]),
    ([], .cross (true, true) (false, true) true, [(true, false), (false, false)]),
    ([(false, true)], .cap (true, false), [(false, false)]), ([], .cap (false, false), [])],
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

/-- The Hopf link with writhe `2` gets the writhe `-2` by the reversal of one component, and keeps
its writhe when both are reversed. -/
theorem writhe_hopfLink :
    hopfLink.writhe = 2 ∧ (hopfLink.reorient id).writhe = -2 ∧
      (hopfLink.reorient not).writhe = -2 ∧ (hopfLink.reorient fun _ => true).writhe = 2 := by
  decide

/-- The ends below an elementary tangle are reversed with it. -/
theorem map_dom (ε : I → Bool) (g : ElementaryTangle I K) :
    (g.dom TangleEnd.flip bot).map (TangleEnd.reorient ε) =
      Piece.dom TangleEnd.flip bot (g.reorient ε) := by
  obtain k | a | a | ⟨a, b, over⟩ := g
  · exact isEmptyElim k
  all_goals simp [Piece.dom, ElementaryTangle.reorient, TangleEnd.reorient_flip]

/-- The ends above an elementary tangle are reversed with it. -/
theorem map_cod (ε : I → Bool) (g : ElementaryTangle I K) :
    (g.cod TangleEnd.flip top).map (TangleEnd.reorient ε) =
      Piece.cod TangleEnd.flip top (g.reorient ε) := by
  obtain k | a | a | ⟨a, b, over⟩ := g
  · exact isEmptyElim k
  all_goals simp [Piece.cod, ElementaryTangle.reorient, TangleEnd.reorient_flip]

/-- A move of regular isotopy stays one when components are reversed. -/
theorem move_reorient (ε : I → Bool) {M M' : List (SimpleTangle I K)}
    (h : Move TangleEnd.flip bot top M M') :
    Move TangleEnd.flip bot top (M.map (SimpleTangle.reorient ε))
      (M'.map (SimpleTangle.reorient ε)) := by
  have hf := TangleEnd.reorient_flip ε
  rcases h with ⟨g, h, m, rfl, rfl⟩ | ⟨x, rfl, rfl⟩ | ⟨x, rfl, rfl⟩ | ⟨z, x, over, rfl, rfl⟩ |
    ⟨z, x, over, rfl, rfl⟩ | ⟨x, y, over, rfl, rfl⟩ | ⟨x, y, z, over, rfl, rfl⟩ | ⟨_, f, _⟩
  · refine .inl ⟨ElementaryTangle.reorient ε g, ElementaryTangle.reorient ε h,
      m.map (TangleEnd.reorient ε), ?_, ?_⟩ <;> simp [SimpleTangle.reorient, map_dom, map_cod]
  · exact .inr (.inl ⟨x.reorient ε, rfl, rfl⟩)
  · exact .inr (.inr (.inl ⟨x.reorient ε, by simp [SimpleTangle.reorient, ElementaryTangle.reorient,
      Piece.cup, Piece.cap, hf], rfl⟩))
  · refine .inr (.inr (.inr (.inl ⟨z.reorient ε, x.reorient ε, over, ?_, ?_⟩))) <;>
      simp [SimpleTangle.reorient, ElementaryTangle.reorient, Piece.cross, Piece.cap, hf]
  · refine .inr (.inr (.inr (.inr (.inl ⟨z.reorient ε, x.reorient ε, over, ?_, ?_⟩)))) <;>
      simp [SimpleTangle.reorient, ElementaryTangle.reorient, Piece.cross, Piece.cup, hf]
  · exact .inr (.inr (.inr (.inr (.inr (.inl ⟨x.reorient ε, y.reorient ε, over, rfl, rfl⟩)))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl
      ⟨x.reorient ε, y.reorient ε, z.reorient ε, over, rfl, rfl⟩))))))
  · exact isEmptyElim f

/-- Regularly isotopic diagrams stay so when the same components are reversed in both. -/
theorem regularIsotopic_reorient (ε : I → Bool) {T T' : SlicedTangle bot top s t}
    (h : RegularIsotopic T T') : RegularIsotopic (T.reorient ε) (T'.reorient ε) := by
  induction h with
  | rel T T' h =>
    obtain ⟨B, C, M, M', p, q, h, e, e'⟩ := h
    refine .rel _ _ ⟨B.map (SimpleTangle.reorient ε), C.map (SimpleTangle.reorient ε), _, _,
      p.map (TangleEnd.reorient ε), q.map (TangleEnd.reorient ε), move_reorient ε h, ?_, ?_⟩ <;>
      simp [SlicedTangle.reorient, e, e', SimpleTangle.reorient, Layer.whisker]
  | refl => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih ih' => exact .trans _ _ _ ih ih'

end Published3.ReorientSanity
