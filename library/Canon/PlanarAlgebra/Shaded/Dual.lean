/-
The dual of a shaded planar algebra, after V. F. R. Jones.
-/
import Canon.PlanarAlgebra.Shaded.Algebra

/-!
# The dual of a shaded planar algebra

Exchanging shaded and unshaded regions turns a shaded planar algebra into another one.  For the
planar algebra of a subfactor `N ⊂ M` this is the planar algebra of `M ⊂ M₁`; its principal graph
is the dual principal graph.

## Main definitions

* `ShadedPlanar.Operations.dual`: the dual of an action of shaded planar tangles.
-/

namespace ShadedPlanar

universe u

/-- The colour with the other shading at the distinguished interval and as many marked points:
`(k, +)`, unshaded there, and `(k, -)`, shaded there, are exchanged.

See more: jones-morrison-snyder-index-5 p.12
Convention: the source has the two colours `(k, ±)` for each `k`; their exchange, which it does not name, is the passage from a colour of a planar algebra to that of its dual. -/
def Colour.flip (c : Colour) : Colour :=
  (!c.1, c.2)

variable {ι : Type}

theorem shade_not (s : Bool) (p : ℕ) : shade (!s) p = !shade s p := by
  cases s <;> simp [shade]

/-- A list of slices that fits stays fitting when the shading of every region is exchanged. -/
theorem Valid.flip {X : ι → Colour} {s : Bool} {a b : ℕ} {w : List (Slice ι)}
    (h : Valid X s a w b) : Valid (fun i => (X i).flip) (!s) a w b := by
  induction w generalizing a with
  | nil => exact h
  | cons g w ih =>
    have e : g.out (fun i => (X i).flip) = g.out X := by cases g <;> rfl
    refine ⟨?_, by rw [e]; exact ih h.2⟩
    cases g with
    | min p => exact h.1
    | max p => exact h.1
    | disc p i => exact ⟨h.1.1, by rw [shade_not, h.1.2]; rfl⟩

/-- The tangle with the shading of every region exchanged. -/
def Picture.flipShading {X : ι → Colour} {Y : Colour} (T : Picture X Y) :
    Picture (fun i => (X i).flip) Y.flip where
  word := T.word
  valid := T.valid.flip
  nodup := T.nodup
  mem := T.mem

/-- The dual of an action of shaded planar tangles: the space of colour `(k, ±)` is the old space
of colour `(k, ∓)`, and a tangle acts as the tangle with the shading of every region exchanged,
with the same involution.

See more: jones-morrison-snyder-index-5 p.21
Convention: the source attaches the dual to the subfactor `M ⊂ M₁`; on planar algebras this is the exchange of shaded and unshaded regions, stated here for any action of tangles. -/
def Operations.dual {P : Colour → Type u} (O : Operations P) :
    Operations fun c => P (!c.1, c.2) where
  act T x := O.act T.flipShading x
  star v := O.star v

end ShadedPlanar
