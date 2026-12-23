/-
The Kauffman bracket of a tangle diagram with values in the linear Temperley–Lieb category, after
Khovanov, A functor-valued invariant of tangles, §3.2.
-/
import Canon.Tangle.PlanarDiagram
import Canon.TemperleyLieb.Diagram
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finsupp.Basic

/-!
# The Kauffman bracket of a tangle diagram

Each crossing of a tangle diagram can be resolved in two ways.  Resolving all crossings leaves a
flat tangle: arcs that join the end points of the diagram in pairs without crossing, and closed
curves.  The bracket of the diagram is the sum over all resolutions of the crossingless pairings
so obtained, with coefficients in `ℤ[q, q⁻¹]`; the normalised bracket of an oriented diagram
multiplies it by a sign and a power of `q`.

## Main definitions

* `TangleB.PD.bracket`: the bracket `⟨D⟩` of a tangle diagram.
* `TangleB.PD.normalizedBracket`: the bracket `K(D)` of an oriented tangle diagram.
-/

namespace TangleB

namespace PD

variable {a b : ℕ}

/-- A resolution of a diagram chooses one of the two resolutions at every crossing: `false` is
the `0`-resolution and `true` the `1`-resolution. -/
abbrev State (D : PD a b) : Type := D.Crossing → Bool

/-- The resolution `s` at the crossings, as a pairing of the four ends at each crossing: the two
arcs that replace the crossing join each end `x` to `smooth s x`.  The `0`-resolution joins each
end of the strand in front to the next end clockwise, the `1`-resolution joins it to the next end
counterclockwise. -/
def smooth (D : PD a b) (s : D.State) (x : D.Crossing × ZMod 4) : D.Crossing × ZMod 4 :=
  if D.isOver x = s x.1 then (x.1, x.2 + 1) else (x.1, x.2 - 1)

/-- The pairs of ends that are joined by the arcs replacing the crossings in the resolution `s`:
two pairs at each crossing, one containing the end `0` and one containing the end `2`. -/
def joins (D : PD a b) (s : D.State) : List (D.Dart × D.Dart) :=
  (List.finRange D.numCrossings).flatMap fun c =>
    [(Sum.inl (c, 0), Sum.inl (D.smooth s (c, 0))),
      (Sum.inl (c, 2), Sum.inl (D.smooth s (c, 2)))]

/-- The curves of the resolution `s`.  The arcs of the diagram are joined, one pair of ends after
the other, wherever an arc of the resolution replaces a crossing.  What is left at the end is the
pairing of the end points of the diagram by the curves of the resolution (the ends at the
crossings are then fixed points), together with the number of its closed curves: one for each
join of the two ends of a single curve, and the closed components without crossings. -/
def resolve (D : PD a b) (s : D.State) : (D.Dart → D.Dart) × ℕ :=
  (D.joins s).foldl TemperleyLiebB.joinStep (D.edge, D.loops)

/-- The end point at the other end of the curve of the resolution `s` that starts at the end
point `p`.  This curve always ends at an end point other than `p`; the value `p` stands for the
case that it ends at a crossing, which does not occur. -/
def partner (D : PD a b) (s : D.State) (p : Fin a ⊕ Fin b) : Fin a ⊕ Fin b :=
  Sum.elim (fun _ => p) id ((D.resolve s).1 (Sum.inr p))

/-- The number of closed curves of the resolution `s`. -/
def numCircles (D : PD a b) (s : D.State) : ℕ :=
  (D.resolve s).2

/-- The crossingless pairing of the end points by the curves of the resolution `s`, when these
curves do not cross each other. -/
def pairing (D : PD a b) (s : D.State) (h : TemperleyLiebB.IsDiagram (D.partner s)) :
    TemperleyLiebB.Diagram a b :=
  ⟨D.partner s, h⟩

/-- The bracket `⟨D⟩` of a tangle diagram with `a` end points on the bottom line and `b` on the
top line, an element of the free `ℤ[q, q⁻¹]`-module on the crossingless pairings of these end
points, that is, a morphism from `a` to `b` points in the linear Temperley–Lieb category in which
a closed curve has the value `q + q⁻¹`.  It is the sum over all resolutions `s` of the crossings
of `(-q⁻¹) ^ i * (q + q⁻¹) ^ j` times the pairing of the end points by the arcs of `s`, where `i`
is the number of crossings that get the `1`-resolution and `j` the number of closed curves of `s`.

The variable `q` is `LaurentPolynomial.T 1`.  A resolution whose arcs pair the end points in a way
that is not crossingless contributes zero; this does not happen for a diagram drawn in the strip
(`TangleB.PD.partner_isDiagram`).

See more: khovanov-functor-valued-tangles p.30
See more: khovanov-functor-valued-tangles p.29
See more: khovanov-functor-valued-tangles p.12
Convention: the `0`-resolution is the `A`-smoothing, turning clockwise from the strand in front; a resolution whose curves cross each other, which no diagram drawn in the strip has, contributes zero; no curve from an end point ends at a crossing, so the fallback for that case is never used.
-/
noncomputable def bracket (D : PD a b) : TemperleyLiebB.Diagram a b →₀ LaurentPolynomial ℤ :=
  ∑ s : D.State,
    if h : TemperleyLiebB.IsDiagram (D.partner s) then
      Finsupp.single (D.pairing s h)
        ((-LaurentPolynomial.T (-1)) ^ (Finset.univ.filter fun c => s c = true).card *
          (LaurentPolynomial.T 1 + LaurentPolynomial.T (-1)) ^ D.numCircles s)
    else 0

/-- The number `y(D)` of crossings of an oriented diagram whose `0`-resolution respects the
orientation: each of its two arcs joins an end where the strand arrives to an end where it
leaves. -/
def yCount (D : PD a b) (o : D.Orientation) : ℕ :=
  (Finset.univ.filter fun c : D.Crossing => ∀ i : ZMod 4,
    o.out (Sum.inl (D.smooth (fun _ => false) (c, i))) = !o.out (Sum.inl (c, i))).card

/-- The number `x(D)` of crossings of an oriented diagram whose `1`-resolution respects the
orientation: each of its two arcs joins an end where the strand arrives to an end where it
leaves. -/
def xCount (D : PD a b) (o : D.Orientation) : ℕ :=
  (Finset.univ.filter fun c : D.Crossing => ∀ i : ZMod 4,
    o.out (Sum.inl (D.smooth (fun _ => true) (c, i))) = !o.out (Sum.inl (c, i))).card

/-- The normalised bracket `K(D) = (-1) ^ x(D) * q ^ (2 * x(D) - y(D)) * ⟨D⟩` of an oriented
tangle diagram, where `y(D)` is the number of crossings whose `0`-resolution respects the
orientation and `x(D)` the number of crossings whose `1`-resolution does.  At every crossing
exactly one of the two resolutions respects the orientation.

See more: khovanov-functor-valued-tangles p.30
Convention: the two local pictures that define `x(D)` and `y(D)` are told apart by the resolution that respects the orientation, so `y(D)` counts the positive (right-handed) crossings and `x(D)` the negative ones; each crossing is counted by exactly one of the two.
-/
noncomputable def normalizedBracket (D : PD a b) (o : D.Orientation) :
    TemperleyLiebB.Diagram a b →₀ LaurentPolynomial ℤ :=
  ((-1 : LaurentPolynomial ℤ) ^ D.xCount o *
      LaurentPolynomial.T (2 * (D.xCount o : ℤ) - D.yCount o)) •
    D.bracket

end PD

end TangleB
