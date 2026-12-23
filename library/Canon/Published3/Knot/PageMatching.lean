import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Data.Fin.Basic
import Mathlib.Logic.Function.Basic

/-!
# The pages of a surface in an open book

The half-planes bounded by a line are the pages of an open book with this line as its binding.  A
surface in general position meets a page in disjoint arcs, which join points of the binding in
pairs, and in circles.  When the page is turned, this picture is constant up to isotopy but for
finitely many moments: an arc comes or goes where the page contains an arc of the boundary of the
surface, and at a saddle two arcs are joined in the other way.  So the surface can be read off from
a finite sequence of matchings, like a movie.

## Main definitions

* `Published3.NoncrossingMatching n`: the partial noncrossing matchings of `n` points on a line, the
  arcs on a page.
* `Published3.NoncrossingMatching.IsDeath`: one arc goes.
* `Published3.NoncrossingMatching.IsSaddle`: two arcs are joined in the other way.
* `Published3.NoncrossingMatching.IsStep`: nothing or one of these events happens between two pages.
-/

namespace Published3

/-- A **partial noncrossing matching** of `n` points on a line: disjoint arcs in a half-plane that
join some of the points in pairs.  Here `partner i` is the other end of the arc that begins at `i`,
or `i` itself when no arc ends there.  These are the arcs of a surface on a page of an open book,
the points being those in which the surface meets the binding.

See more: standard notion (partial noncrossing matching of points on a line)
Convention: the circles in which the surface meets the page are left out; the binding is cut open at a point off the surface, so the points are numbered in their order on a line. -/
structure NoncrossingMatching (n : ℕ) where
  /-- The other end of the arc at a point. -/
  partner : Fin n → Fin n
  partner_partner : ∀ i, partner (partner i) = i
  /-- An arc that begins under another arc ends under it. -/
  nested : ∀ i j, i < j → j < partner i → partner j < partner i

namespace NoncrossingMatching

variable {n : ℕ}

/-- One arc is there on the page `P` and no longer on the page `Q`: the **death** of an arc.  This
is the event at a **down arc** of the source, an arc of the boundary of the surface that lies in a
page in between and has the surface near it on the pages before.

See more: lackenby-polynomial-reidemeister p.12
Convention: the birth of an arc from `P` to `Q`, which happens at an up arc, is a death from `Q` to `P`. -/
def IsDeath (P Q : NoncrossingMatching n) : Prop :=
  ∃ i, P.partner i ≠ i ∧ Q.partner i = i ∧ Q.partner (P.partner i) = P.partner i ∧
    ∀ k, k ≠ i → k ≠ P.partner i → Q.partner k = P.partner k

/-- Between the pages `P` and `Q` the surface has a **saddle**: two arcs of `P` are replaced by two
arcs of `Q` that join the same four points in another way.  This is the event at an interior saddle
of the foliation of the surface by the pages.

See more: lackenby-polynomial-reidemeister p.12 -/
def IsSaddle (P Q : NoncrossingMatching n) : Prop :=
  ∃ i j, P.partner i ≠ i ∧ P.partner j ≠ j ∧ j ≠ i ∧ j ≠ P.partner i ∧
    Q.partner i = j ∧ Q.partner (P.partner i) = P.partner j ∧
      ∀ k, k ≠ i → k ≠ j → k ≠ P.partner i → k ≠ P.partner j → Q.partner k = P.partner k

/-- The page `Q` can follow the page `P`: the arcs are the same, or there is just one event between
the two pages, the birth or death of an arc or a saddle.

See more: lackenby-polynomial-reidemeister p.16; lackenby-polynomial-reidemeister p.12
Convention: the surface has no saddle on its boundary, and the arcs do not change at a local maximum or minimum of the angle of the page. -/
def IsStep (P Q : NoncrossingMatching n) : Prop :=
  Q = P ∨ P.IsDeath Q ∨ Q.IsDeath P ∨ P.IsSaddle Q

end NoncrossingMatching

end Published3
