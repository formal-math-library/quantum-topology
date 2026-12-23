/-
The Temperley–Lieb planar algebra, after V. F. R. Jones, S. Morrison and N. Snyder.
-/
import Canon.PlanarAlgebra.Shaded.Algebra
import Canon.Lemmas.TemperleyLieb.Mirror
import Canon.Lemmas.TemperleyLieb.SliceStack
import Canon.TemperleyLieb.Encircle

/-!
# The Temperley–Lieb planar algebra

The space of colour `(s, n)` has as basis the crossingless pairings of `2 n` marked points on the
top edge of a strip, read from left to right.  A tangle in standard form is evaluated slice by
slice from the bottom: a minimum, a maximum, or a disc filled with a combination of pairings is
juxtaposed with the through strands beside it and stacked on what is below, every closed curve
that appears being worth `δ`.  The involution is reflection.

## Main definitions

* `ShadedPlanar.temperleyLieb δ`: the Temperley–Lieb planar algebra `TL(δ)`.
-/

open scoped ComplexConjugate

namespace ShadedPlanar

open TemperleyLiebB

/-- The space of colour `c` of the Temperley–Lieb planar algebra: formal combinations of
crossingless pairings of the `2 n` marked points of a colour `(s, n)`, all on the top edge. It
does not depend on the shading, and its dimension is the `n`-th Catalan number.

See more: jones-morrison-snyder-index-5 p.14
Convention: the `2 n` marked points lie on one edge and are counted from left to right; both shadings have the same space. -/
abbrev TemperleyLiebSpace (c : Colour) : Type :=
  Diagram 0 (2 * c.2) →₀ ℂ

variable {ι : Type} {X : ι → Colour} {s : Bool}

theorem Slice.Fits.pos_add_inp_le {c : ℕ} {g : Slice ι} (h : g.Fits X s c) :
    g.pos + g.inp ≤ c := by
  cases g with
  | min p => exact h
  | max p => exact h
  | disc p i => exact h.1

/-- What a slice draws between its two edges, apart from the strands beside it: the arc of a
minimum, the arc of a maximum, or the combination of pairings put into the disc. -/
noncomputable def Slice.filling (x : ∀ i, TemperleyLiebSpace (X i)) :
    (g : Slice ι) → (Diagram g.inp (g.out X) →₀ ℂ)
  | Slice.min _ => Finsupp.single Diagram.arcUp 1
  | Slice.max _ => Finsupp.single Diagram.arcDown 1
  | Slice.disc _ i => x i

/-- A slice above a row of `c` strands as a combination of diagrams: its filling between the
strands on its left and those on its right. -/
noncomputable def Slice.layer (x : ∀ i, TemperleyLiebSpace (X i)) {c : ℕ} (g : Slice ι)
    (h : g.Fits X s c) : Diagram c (c - g.inp + g.out X) →₀ ℂ :=
  Finsupp.mapDomain
    (Diagram.cast (by have := h.pos_add_inp_le; omega) (by have := h.pos_add_inp_le; omega))
    (tensorLin (tensorLin (Finsupp.single (Diagram.id g.pos) 1) (g.filling x))
      (Finsupp.single (Diagram.id (c - g.pos - g.inp)) 1))

/-- The value of a list of slices above a given combination of pairings of its `a` lowest
strands: the layers are stacked in turn, a closed curve being worth `δ`. -/
noncomputable def stackWord (δ : ℝ) (x : ∀ i, TemperleyLiebSpace (X i)) :
    (a : ℕ) → (w : List (Slice ι)) → (b : ℕ) → Valid X s a w b → (Diagram 0 a →₀ ℂ) →
      (Diagram 0 b →₀ ℂ)
  | _, [], _, h, v => h ▸ v
  | a, g :: w, b, h, v =>
    stackWord δ x (a - g.inp + g.out X) w b h.2 (compose (δ : ℂ) v (g.layer x h.1))

/-- The Temperley–Lieb planar algebra `TL(δ)`, as an action of shaded planar tangles with an
involution. The space of colour `(s, n)` has as basis the crossingless pairings of `2 n` boundary
points. A tangle acts on pairings by gluing them into its discs and removing every closed loop
that is created, at the cost of a factor `δ` for either shading; on combinations it acts
multilinearly. The involution is reflection, with conjugated coefficients.

See more: jones-morrison-snyder-index-5 p.14
Convention: stated for every real `δ`, the source's being positive; an element of colour `(s, n)` is a combination of pairings of `2 n` points on one edge, counted from left to right; reflection is in a vertical line, so that it keeps colours and reverses the order of the points. -/
noncomputable def temperleyLieb (δ : ℝ) :
    Operations fun c => Diagram 0 (2 * c.2) →₀ ℂ where
  act T x := stackWord δ x 0 T.word _ T.valid (Finsupp.single (Diagram.id 0) 1)
  star v := Finsupp.mapRange conj (map_zero _) (mirrorLin rfl rfl v)

end ShadedPlanar
