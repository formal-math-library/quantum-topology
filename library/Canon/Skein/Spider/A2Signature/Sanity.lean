/-
Checks of the signature of A2 webs.
-/
import Canon.Skein.Spider.A2Signature
import Mathlib.Data.ZMod.Basic

/-!
# The signature of A2 webs: examples and the grading modulo three

A vertex is a web from nothing to three equal signs, a cup to two opposite ones.  Every web keeps
the difference of the numbers of signs modulo three, so no web joins nothing to two equal signs.
-/

namespace Skein.A2.SignatureSanity

open PlanarWebSignature PresentedBicategory

/-- A source has three strands leaving it, a sink three entering it. -/
theorem vertex_web :
    signature.IsWeb [] [1, 1, 1] [([], .vertex 1, [])] ∧
      signature.IsWeb [] [-1, -1, -1] [([], .vertex (-1), [])] := by
  constructor <;> (repeat' constructor)

/-- A cup joins opposite signs. -/
theorem cup_web (e : ℤˣ) : signature.IsWeb [] [e, -e] [([], .cup e, [])] := by
  repeat' constructor

/-- No sign is its own dual: the strands are oriented. -/
theorem dual_ne (e : ℤˣ) : signature.dual e ≠ e := by
  rcases Int.units_eq_one_or e with rfl | rfl <;> decide

/-- A vertex has no first leg. -/
theorem turn_eq (e : signature.Vertex) : signature.turn e = e := rfl

/-- Three kinds of the six webs of the source with ends `+++---`, read along the top line: two
separate vertices, three nested arcs, and two vertices joined by an edge beside an arc. -/
theorem six_webs :
    signature.IsWeb [] [1, 1, 1, -1, -1, -1]
        [([], .vertex 1, []), ([1, 1, 1], .vertex (-1), [])] ∧
      signature.IsWeb [] [1, 1, 1, -1, -1, -1]
        [([], .cup 1, []), ([1], .cup 1, [-1]), ([1, 1], .cup 1, [-1, -1])] ∧
      signature.IsWeb [] [1, 1, 1, -1, -1, -1]
        [([], .cup 1, []), ([1], .vertex 1, [-1]), ([1, 1, 1, 1], .vertex (-1), [-1]),
          ([1, 1, 1], .cap 1, [-1, -1, -1])] := by
  refine ⟨?_, ?_, ?_⟩ <;> (repeat' constructor)

/-- There are exactly two vertices, and each has three legs of one sign and no distinguished
leg. -/
theorem vertices :
    Fintype.card signature.Vertex = 2 ∧ ∀ x : signature.Vertex,
      (signature.legs x).length = 3 ∧ (∀ a ∈ signature.legs x, ∀ b ∈ signature.legs x, a = b) ∧
        signature.turn x = x := by
  refine ⟨rfl, fun x => ?_⟩
  rcases Int.units_eq_one_or x with rfl | rfl <;> decide

/-- The sum of the signs of a word, modulo three. -/
def triality (s : List signature.Colour) : ZMod 3 :=
  (s.map fun e : ℤˣ => ((e : ℤ) : ZMod 3)).sum

/-- A web keeps the sum of the signs modulo three. -/
theorem triality_eq {s t : List signature.Colour} {d : List signature.Layer}
    (h : signature.IsWeb s t d) : triality s = triality t := by
  induction d generalizing s with
  | nil => rw [isDiag_nil_iff.1 h]
  | cons x d ih =>
    obtain ⟨l, p, r⟩ := x
    obtain ⟨-, -, hs, hd⟩ := h
    refine Eq.trans ?_ (ih hd)
    subst hs
    cases p with
    | cup e => simp [triality, Piece.dom, Piece.cod]
    | cap e => simp [triality, Piece.dom, Piece.cod]
    | vertex e =>
      have h₁ : ∀ x : ZMod 3, 1 + (1 + (1 + x)) = x := by decide
      have h₂ : ∀ x : ZMod 3, -1 + (-1 + (-1 + x)) = x := by decide
      rcases Int.units_eq_one_or e with rfl | rfl <;>
        simp [triality, Piece.dom, Piece.cod, h₁, h₂]

/-- No web joins nothing to two equal signs. -/
theorem not_isWeb_pair (d : List signature.Layer) : ¬ signature.IsWeb [] [1, 1] d := by
  intro h
  exact absurd (triality_eq h) (by decide)

end Skein.A2.SignatureSanity
