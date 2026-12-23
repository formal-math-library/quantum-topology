/-
The moves of Heegaard diagrams on crossing codes.
-/
import Canon.Published3.Kuperberg.CrossingCode
import Mathlib.Data.Fin.Tuple.Basic

/-!
# Isotopies, circle slides and stabilisations of crossing codes

Any two Heegaard diagrams of a closed oriented 3-manifold are related by three moves: an isotopy
that pushes an arc of a circle across an arc of a circle of the other family, a slide of a circle
over another one of its family, and a stabilisation, which adds a handle to the surface.  This file
says what the moves do to the code of a diagram.

## Main definitions

* `Published3.CrossingCode.IsBigon`: the isotopy that creates a bigon.
* `Published3.CrossingCode.IsSlide`: the slide of a circle over another one of its family.
* `Published3.CrossingCode.stabilise`: the stabilisation.
-/

namespace Published3.CrossingCode

variable {m n : ℕ} {X Y : Type*}

/-- The lists `L'` are the lists `L`, with the crossings renamed by `e`, and with the crossings `w`
inserted at one place of the list number `i`.  The lists are those of circles, so they are compared
up to rotation. -/
def IsInsertion (e : X → Y) (w : List Y) (i : Fin m) (L : Fin m → List X) (L' : Fin m → List Y) :
    Prop :=
  (∃ l, (L i).IsRotated l ∧ (L' i).IsRotated (l.map e ++ w)) ∧
    ∀ k, k ≠ i → (L' k).IsRotated ((L k).map e)

/-- The code `D` is obtained from the code `C` by an **isotopy that creates a bigon**: an arc of a
lower circle is pushed across an arc of an upper circle.

There are two new crossings `p` and `q`, of opposite signs, which follow one another on a lower
circle and on an upper circle; the two circles may pass them in the same order or in opposite
orders.  The other crossings are those of `C`, with other names: they have the same signs and
follow one another on all circles as before.

See more: kuperberg-noninvolutory-hopf p.7
Convention: the move is read on the codes, whatever the base points of the circles are; both diagrams lie on the surface of the code `D`, on which the two arcs between the new crossings bound a bigon; the reverse move is the same relation read backwards. -/
def IsBigon (C : CrossingCode m n X) (D : CrossingCode m n Y) : Prop :=
  ∃ (e : X → Y) (p q : Y) (i : Fin m) (j : Fin n),
    IsInsertion e [p, q] i C.lower D.lower ∧
    (IsInsertion e [p, q] j C.upper D.upper ∨ IsInsertion e [q, p] j C.upper D.upper) ∧
    (∀ x, D.sign (e x) = C.sign x) ∧ D.sign q = -D.sign p

/-- The code `D` is obtained from the code `C` by a slide of lower circles: the lower circle number
`i` slides over the lower circle number `j`.

The new circle runs along the old one, and at one place it leaves it, runs once around the other
circle, parallel to it and on the side `s`, and comes back.  So every crossing `x` of the circle
number `j` gets a copy `c x` on the circle number `i`, next to it on its upper circle, and all
copies lie on the same side of the circle number `j`.  The copies are passed in the order of the
circle number `j` and have the signs of the crossings, for `t = 1`, or in the opposite order with
the opposite signs, for `t = -1`.  The other crossings are those of `C`, with other names. -/
def IsLowerSlide [DecidableEq X] (C : CrossingCode m n X) (D : CrossingCode m n Y) : Prop :=
  ∃ (e c : X → Y) (i j : Fin m) (s t : ℤˣ) (l : List X), i ≠ j ∧ (C.lower j).IsRotated l ∧
    IsInsertion e ((if t = 1 then l else l.reverse).map c) i C.lower D.lower ∧
    (∀ k, (D.upper k).IsRotated ((C.upper k).flatMap fun x =>
      if x ∈ C.lower j then if C.sign x = s then [e x, c x] else [c x, e x] else [e x])) ∧
    (∀ x, D.sign (e x) = C.sign x) ∧ ∀ x ∈ C.lower j, D.sign (c x) = t * C.sign x

/-- The code `D` is obtained from the code `C` by a **circle slide**: a lower circle slides over
another lower circle, or an upper circle slides over another upper circle.

The circle that slides leaves its old course at one place, runs once around the other circle,
parallel to it, and comes back.  A slide of upper circles is a slide of lower circles after the
names of the families are exchanged.

See more: kuperberg-noninvolutory-hopf p.7
Convention: the move is read on the codes, whatever the base points of the circles are, and both diagrams lie on the surface of the code `D`; the band between the two circles meets no upper circle, or no lower one if upper circles slide, which an isotopy can bring about. -/
def IsSlide [DecidableEq X] (C : CrossingCode m n X) (D : CrossingCode m n Y) : Prop :=
  C.IsLowerSlide D ∨ C.swap.IsLowerSlide D.swap

/-- The lists of the circles of a family after a circle with one crossing is added to it. -/
theorem flatten_cons_none (L : Fin m → List X) :
    (List.ofFn (Fin.cons [none] fun i => (L i).map some : Fin (m + 1) → List (Option X))).flatten =
      none :: (List.ofFn L).flatten.map some := by
  rw [List.ofFn_succ, List.flatten_cons, Fin.cons_zero, List.map_flatten, List.map_ofFn]
  rfl

/-- The **stabilisation** of a code: a handle is added to the surface, and on it a lower circle and
an upper circle, which cross each other once, with the sign `ε`, and no other circle.  They become
the first circles of their families, and `none` is their crossing.

See more: kuperberg-noninvolutory-hopf p.7
Convention: the new circles are the first of their families, and the sign of their crossing, which depends on their directions, is given. -/
def stabilise (C : CrossingCode m n X) (ε : ℤˣ) : CrossingCode (m + 1) (n + 1) (Option X) where
  lower := Fin.cons [none] fun i => (C.lower i).map some
  upper := Fin.cons [none] fun j => (C.upper j).map some
  sign x := x.elim ε C.sign
  nodup_lower := by
    rw [flatten_cons_none]
    simpa using C.nodup_lower.map (Option.some_injective X)
  nodup_upper := by
    rw [flatten_cons_none]
    simpa using C.nodup_upper.map (Option.some_injective X)
  exists_lower
    | none => ⟨0, List.mem_singleton_self _⟩
    | some x => (C.exists_lower x).imp' Fin.succ fun _ h => List.mem_map_of_mem h
  exists_upper
    | none => ⟨0, List.mem_singleton_self _⟩
    | some x => (C.exists_upper x).imp' Fin.succ fun _ h => List.mem_map_of_mem h

end Published3.CrossingCode
