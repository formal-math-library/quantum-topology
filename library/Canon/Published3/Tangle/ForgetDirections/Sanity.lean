/-
Tests of the diagram without directions that underlies a diagram of a coloured tangle.
-/
import Canon.Published3.Tangle.ForgetDirections
import Canon.Published3.Tangle.SlicedTangleOperations

/-!
# Tests of forgetting the directions of a tangle

* The pieces: crossings of each kind, cups and caps.
* The result is a sliced diagram with the same numbers of end points, and the directions that were
  forgotten are an orientation of it.
* Only directions and colours are forgotten: a piece is determined by the underlying piece and by
  its ends.
* Stacking.
-/

namespace Published3

namespace ForgetDirectionsSanity

universe u v

open Diagram Diagram.Sliced Diagram.Layered

variable {I : Type u} {K : Type v} [IsEmpty K]

/-- The crossings with both strands directed upwards: the one in which the strand from the lower
left passes over is `crossPos`. -/
theorem forgetDirections_cross (a b : I) :
    ElementaryTangle.forgetDirections (K := K) (Piece.cross (a, true) (b, true) true) = .crossPos ∧
      ElementaryTangle.forgetDirections (K := K) (Piece.cross (a, true) (b, true) false) =
        .crossNeg :=
  ⟨rfl, rfl⟩

/-- The directions of the strands do not matter: the four arcs with one turning point. -/
theorem forgetDirections_arcs (a : I) (d : Bool) :
    ElementaryTangle.forgetDirections (K := K) (Piece.cap (a, d)) = .max ∧
      ElementaryTangle.forgetDirections (K := K) (Piece.cup (a, d)) = .min :=
  ⟨rfl, rfl⟩

/-- The vertical strands on the two sides stay on their sides. -/
theorem forgetDirections_simple (a b c : TangleEnd I) :
    SimpleTangle.forgetDirections (K := K) ([a, b], Piece.cap c, [a]) = [.id, .id, .max, .id] :=
  rfl

/-- Vertical strands on the left of a row, with the same directions above and below. -/
theorem orientedRow_replicate_append (p : List (TangleEnd I)) (r : List Elementary)
    (t b : List Bool) :
    orientedRow (List.replicate p.length .id ++ r) (p.map Prod.snd ++ t) (p.map Prod.snd ++ b) =
      orientedRow r t b := by
  induction p with
  | nil => rfl
  | cons x p ih => simpa [List.replicate_succ, orientedRow] using ih

/-- The directions at the ends of a simple tangle fit the underlying row. -/
theorem orientedRow_forgetDirections (bot top : K → List (TangleEnd I)) (l : SimpleTangle I K) :
    orientedRow l.forgetDirections ((l.top top).map Prod.snd) ((l.bottom bot).map Prod.snd) =
      true := by
  obtain ⟨p, g, q⟩ := l
  have h : orientedRow (List.replicate q.length .id) (q.map Prod.snd) (q.map Prod.snd) = true := by
    simpa [orientedRow] using orientedRow_replicate_append q [] [] []
  have hg : orientedRow ([ElementaryTangle.forgetDirections g] ++ List.replicate q.length .id)
      ((ElementaryTangle.top top g ++ q).map Prod.snd)
      ((ElementaryTangle.bottom bot g ++ q).map Prod.snd) = true := by
    rcases g with k | a | a | ⟨a, b, _ | _⟩
    · exact isEmptyElim k
    all_goals
      simp [ElementaryTangle.forgetDirections, ElementaryTangle.top, ElementaryTangle.bottom,
        Piece.dom, Piece.cod, TangleEnd.flip, orientedRow, h]
  simpa only [SimpleTangle.forgetDirections, SimpleTangle.top, SimpleTangle.bottom, pad,
    List.append_assoc, List.map_append] using
    (orientedRow_replicate_append p _ _ _).trans (by simpa only [List.map_append] using hg)

/-- Orientations of two words that agree on the line between them. -/
theorem isOrientation_append {w w' : List (List Elementary)} {o o' : List (List Bool)} {m : List Bool}
    (h : IsOrientation w (o ++ [m])) (h' : IsOrientation w' (m :: o')) :
    IsOrientation (w ++ w') (o ++ m :: o') := by
  induction w generalizing o with
  | nil =>
    rcases o with _ | ⟨a, _ | ⟨b, o⟩⟩
    · exact h'
    · exact h.elim
    · exact h.elim
  | cons s w ih =>
    rcases o with _ | ⟨a, _ | ⟨b, o⟩⟩
    · exact h.elim
    · exact ⟨h.1, ih (o := []) h.2⟩
    · exact ⟨h.1, ih (o := b :: o) h.2⟩

/-- **The forgotten directions are an orientation of the underlying diagram**: the directions of the
strands on the horizontal lines between the simple tangles, listed from the top line down. -/
theorem isOrientation_forgetDirections {bot top : K → List (TangleEnd I)} {s t : List (TangleEnd I)}
    (T : SlicedTangle bot top s t) :
    IsOrientation T.forgetDirections
      ((s :: T.1.map (SimpleTangle.top top)).map (List.map Prod.snd)).reverse := by
  obtain ⟨w, hw⟩ := T
  induction w generalizing s with
  | nil => trivial
  | cons l w ih =>
    obtain ⟨rfl, hw⟩ := hw
    have h := ih hw
    simp only [SlicedTangle.forgetDirections, List.map_cons, List.reverse_cons] at h ⊢
    rw [List.append_assoc]
    exact isOrientation_append h ⟨orientedRow_forgetDirections bot top l, trivial⟩

/-- The underlying row of a simple tangle has as many end points on each side as the simple tangle.
-/
theorem simpleEnds_forgetDirections (bot top : K → List (TangleEnd I)) (l : SimpleTangle I K) :
    simpleEnds l.forgetDirections true = (l.top top).length ∧
      simpleEnds l.forgetDirections false = (l.bottom bot).length := by
  obtain ⟨p, g, q⟩ := l
  rcases g with k | a | a | ⟨a, b, _ | _⟩
  · exact isEmptyElim k
  all_goals
    simp [SimpleTangle.forgetDirections, ElementaryTangle.forgetDirections, SimpleTangle.top,
      SimpleTangle.bottom, ElementaryTangle.top, ElementaryTangle.bottom, Piece.dom, Piece.cod, pad,
      simpleEnds, Elementary.ends]
  all_goals omega

/-- **The underlying diagram is a sliced diagram** with the same numbers of end points. -/
theorem isSliced_forgetDirections {bot top : K → List (TangleEnd I)} {s t : List (TangleEnd I)}
    (T : SlicedTangle bot top s t) : IsSliced T.forgetDirections s.length t.length := by
  obtain ⟨w, hw⟩ := T
  induction w generalizing s with
  | nil => exact congrArg List.length hw
  | cons l w ih =>
    obtain ⟨rfl, hw⟩ := hw
    have h := simpleEnds_forgetDirections bot top l
    have h' : IsSliced [l.forgetDirections] (Layer.dom TangleEnd.flip bot l).length
        (l.top top).length :=
      ⟨h.1, h.2.symm⟩
    simpa only [SlicedTangle.forgetDirections, List.map_cons, List.reverse_cons] using
      isSliced_stack (ih hw) h'

/-- Only colours and directions are forgotten: an elementary tangle is determined by the underlying
one together with its ends. -/
theorem eq_of_forgetDirections_eq {bot top : K → List (TangleEnd I)} {g h : ElementaryTangle I K}
    (e : g.forgetDirections = h.forgetDirections) (hb : g.bottom bot = h.bottom bot)
    (ht : g.top top = h.top top) : g = h := by
  rcases g with k | a | a | ⟨a, b, _ | _⟩ <;> rcases h with k | a' | a' | ⟨a', b', _ | _⟩ <;>
  first
  | exact isEmptyElim k
  | simp_all [ElementaryTangle.forgetDirections, ElementaryTangle.top, ElementaryTangle.bottom,
      Piece.dom, Piece.cod]

/-- The underlying diagram of a stack has the underlying diagram of the upper part first. -/
theorem forgetDirections_comp {bot top : K → List (TangleEnd I)} {s t r : List (TangleEnd I)}
    (T : SlicedTangle bot top s t) (T' : SlicedTangle bot top t r) :
    (T.comp T').forgetDirections = T'.forgetDirections ++ T.forgetDirections := by
  simp [SlicedTangle.forgetDirections, SlicedTangle.comp]

/-- A circle, in each of its two directions: a maximum above a minimum. -/
theorem forgetDirections_circle (a : I) (d : Bool) :
    SlicedTangle.forgetDirections (K := K) (bot := isEmptyElim) (top := isEmptyElim)
      (s := []) (t := [])
      ⟨[([], Piece.cup (a, d), []), ([], Piece.cap (a, !d), [])],
        rfl, by cases d <;> rfl, rfl⟩ = [[.max], [.min]] :=
  rfl

end ForgetDirectionsSanity

end Published3
