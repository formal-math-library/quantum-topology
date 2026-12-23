/-
Identities, stacking and juxtaposition of sliced diagrams of coloured tangles.
-/
import Canon.Published3.Tangle.SlicedTangle

/-!
# Operations on sliced diagrams

Sliced diagrams of coloured tangles are stacked on top of each other, with vertical strands as
identities, and placed side by side.

## Main definitions

* `SlicedTangle.id`, `SlicedTangle.comp`: vertical strands, and stacking.
* `SlicedTangle.whiskerLeft`, `SlicedTangle.whiskerRight`: vertical strands beside a diagram.
* `SlicedTangle.tensor`: juxtaposition.
* `SlicedTangle.ofElementary`: the diagram of one elementary tangle.
* `SlicedTangle.IsElementary`: the diagrams of this form, and single vertical strands.
-/

universe u v

namespace Published3

open Diagram.Layered

namespace SlicedTangle

variable {I : Type u} {K : Type v} {bot top : K → List (TangleEnd I)}
  {s t r s' t' : List (TangleEnd I)}

/-- A word of simple tangles that leads from `s` to `t`, followed by one that leads from `t` to `r`,
leads from `s` to `r`. -/
theorem isPath_append {w w' : List (SimpleTangle I K)} (h : IsPath TangleEnd.flip bot top s w t)
    (h' : IsPath TangleEnd.flip bot top t w' r) :
    IsPath TangleEnd.flip bot top s (w ++ w') r := by
  induction w generalizing s with
  | nil => exact h ▸ h'
  | cons l w ih => exact ⟨h.1, ih h.2⟩

/-- A word of simple tangles that leads from `s` to `t` leads, with the vertical strands `p` on its
left and `q` on its right, from `p ++ s ++ q` to `p ++ t ++ q`. -/
theorem isPath_whisker {w : List (SimpleTangle I K)} (p q : List (TangleEnd I))
    (h : IsPath TangleEnd.flip bot top s w t) :
    IsPath TangleEnd.flip bot top (p ++ s ++ q) (w.map (Layer.whisker p q)) (p ++ t ++ q) := by
  induction w generalizing s with
  | nil => exact congrArg (fun s => p ++ s ++ q) h
  | cons l w ih =>
    obtain ⟨rfl, h⟩ := h
    exact ⟨by simp [Layer.dom, Layer.whisker], by simpa [Layer.cod, Layer.whisker] using ih h⟩

/-- The identity tangle on the row of ends `s`: vertical strands, without any elementary tangle.

See more: cooke-excision-skein-categories p.5 -/
def id (s : List (TangleEnd I)) : SlicedTangle bot top s s :=
  ⟨[], rfl⟩

/-- The composite of two diagrams: the second one is stacked on top of the first one.

See more: cdm-vassiliev-book p.28
Convention: the lower diagram comes first, as in a composite of maps, where the source writes the upper factor first; coupons are allowed, and without them these are the source's products. -/
def comp (T : SlicedTangle bot top s t) (T' : SlicedTangle bot top t r) :
    SlicedTangle bot top s r :=
  ⟨T.1 ++ T'.1, isPath_append T.2 T'.2⟩

/-- The diagram `T` with the vertical strands `p` on its left: the tensor product of the identity
tangle on `p` with `T`.

See more: cdm-vassiliev-book p.29 -/
def whiskerLeft (p : List (TangleEnd I)) (T : SlicedTangle bot top s t) :
    SlicedTangle bot top (p ++ s) (p ++ t) :=
  ⟨T.1.map (Layer.whisker p []), by simpa using isPath_whisker p [] T.2⟩

/-- The diagram `T` with the vertical strands `q` on its right: the tensor product of `T` with the
identity tangle on `q`.

See more: cdm-vassiliev-book p.29 -/
def whiskerRight (T : SlicedTangle bot top s t) (q : List (TangleEnd I)) :
    SlicedTangle bot top (s ++ q) (t ++ q) :=
  ⟨T.1.map (Layer.whisker [] q), by simpa using isPath_whisker [] q T.2⟩

/-- The tensor product of two diagrams: the second one stands on the right of the first one.

See more: cdm-vassiliev-book p.29
Convention: the events of a sliced diagram lie at different heights; those of the second diagram are drawn above those of the first one. -/
def tensor (T : SlicedTangle bot top s t) (T' : SlicedTangle bot top s' t') :
    SlicedTangle bot top (s ++ s') (t ++ t') :=
  (T.whiskerRight s').comp (T'.whiskerLeft t)

/-- The diagram made of the elementary tangle `g` alone.

See more: webster-knot-invariants-higher-rep p.83 -/
def ofElementary (g : ElementaryTangle I K) : SlicedTangle bot top (g.bottom bot) (g.top top) :=
  ⟨[([], g, [])], by simp [IsPath, Layer.dom, Layer.cod, ElementaryTangle.bottom,
    ElementaryTangle.top]⟩

/-- The diagram is an elementary tangle: one vertical strand, or a crossing, a cup, a cap or a
coupon without further strands.

See more: cdm-vassiliev-book p.31
Convention: coupons are allowed besides the elementary tangles of the source, and a crossing may have strands of any directions. -/
def IsElementary (T : SlicedTangle bot top s t) : Prop :=
  T.1 = [] ∧ s.length = 1 ∨ ∃ g : ElementaryTangle I K, T.1 = [([], g, [])]

end SlicedTangle

end Published3
