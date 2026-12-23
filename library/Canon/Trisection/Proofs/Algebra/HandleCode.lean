/-
Codes in handle form and the Gauss words of their links.
-/
import Canon.Lemmas.HandleCalculus.CCC.TripleCode.Basic

/-!
# Codes in handle form

In handle form each handle is dual or dotted.  The `α`- and `β`-curve of a dual handle cross
once, with sign `1`, and are listed from that crossing.  Those of a dotted handle do not cross,
are met by the `κ`-curves in the same order with opposite signs, and a `κ`-curve meets them next
to each other.

The link of such a code has one crossing for every pair of an `α`- and a `β`-crossing on one dual
handle, the `β`-strand above, and a circle round every bundle of strands at a dotted handle.

## Main definitions

* `HandleCalculus.HandleForm`, `HandleCalculus.HandleForm.code`: the data and their code.
* `HandleCalculus.HandleForm.Crossing`, `HandleCalculus.HandleForm.positive`,
  `HandleCalculus.HandleForm.strand`, `HandleCalculus.HandleForm.circle`: the link.
-/

namespace HandleCalculus

/-- The data of a code in handle form: `p` dual and `q` dotted handles, the numbers `n`, `m` of
crossings of `κ`-curves with the `α`- and the `β`-curve of each dual handle and `r` with those of
each dotted one, their signs, whether at a dotted handle a positive strand meets `α` before `β`,
and the `g` lists of what the `κ`-curves meet. -/
structure HandleForm (p q g : ℕ) where
  /-- The numbers of crossings with the `α`-curves of the dual handles. -/
  n : Fin p → ℕ
  /-- The numbers of crossings with the `β`-curves of the dual handles. -/
  m : Fin p → ℕ
  /-- The numbers of strands through the dotted handles. -/
  r : Fin q → ℕ
  /-- The signs at the `α`-curves of the dual handles. -/
  signA : (Σ i, Fin (n i)) → ℤˣ
  /-- The signs at the `β`-curves of the dual handles. -/
  signB : (Σ i, Fin (m i)) → ℤˣ
  /-- The signs at the `α`-curves of the dotted handles. -/
  signW : (Σ i, Fin (r i)) → ℤˣ
  /-- Whether a strand of sign `1` through a dotted handle meets `α` first. -/
  alphaFirst : Fin q → Bool
  /-- What each `κ`-curve meets, in order. -/
  meets : Fin g → List (((Σ i, Fin (n i)) ⊕ (Σ i, Fin (m i))) ⊕ (Σ i, Fin (r i)))

namespace HandleForm

variable {p q g : ℕ} (F : HandleForm p q g)

/-- The crossings of the `κ`- with the `α`-curves. -/
abbrev CrossA : Type := (Σ i, Fin (F.n i)) ⊕ (Σ i, Fin (F.r i))

/-- The crossings of the `κ`- with the `β`-curves. -/
abbrev CrossB : Type := (Σ i, Fin (F.m i)) ⊕ (Σ i, Fin (F.r i))

/-- Whether at the strand `w` through a dotted handle `α` comes first along it. -/
def alphaBefore (w : Σ i, Fin (F.r i)) : Bool :=
  decide (F.signW w = 1) == F.alphaFirst w.1

/-- The crossings that a meeting gives on a `κ`-curve. -/
def codeMeet :
    ((Σ i, Fin (F.n i)) ⊕ (Σ i, Fin (F.m i))) ⊕ (Σ i, Fin (F.r i)) → List (F.CrossB ⊕ F.CrossA)
  | .inl (.inl a) => [.inr (.inl a)]
  | .inl (.inr b) => [.inl (.inl b)]
  | .inr w => if F.alphaBefore w then [.inr (.inr w), .inl (.inr w)]
      else [.inl (.inr w), .inr (.inr w)]

/-- The code of the data, the curves of the dual handles first. -/
def code : TripleCode (p + q) (p + q) g (Fin p) F.CrossB F.CrossA where
  curveA := Fin.append (fun i => .inl i :: List.ofFn fun t => .inr (.inl ⟨i, t⟩))
    (fun i => List.ofFn fun t => .inr (.inr ⟨i, t⟩))
  curveB := Fin.append (fun i => .inl i :: List.ofFn fun t => .inr (.inl ⟨i, t⟩))
    (fun i => List.ofFn fun t => .inr (.inr ⟨i, t⟩))
  curveC := fun j => (F.meets j).flatMap F.codeMeet
  signAB := fun _ => 1
  signBC := Sum.elim F.signB fun w => -F.signW w
  signCA := Sum.elim F.signA F.signW

/-- The crossings of the link: the pairs at the dual handles, and two with the circle for every
strand through a dotted one, `true` where the strand is above. -/
abbrev Crossing : Type :=
  (Σ i, Fin (F.n i) × Fin (F.m i)) ⊕ ((Σ i, Fin (F.r i)) × Bool)

/-- Whether a crossing of the link is positive. -/
def positive : F.Crossing → Bool
  | .inl ⟨i, t, j⟩ => decide (F.signB ⟨i, j⟩ ≠ F.signA ⟨i, t⟩)
  | .inr (w, _) => decide (F.signW w = -1)

/-- A list, reversed for the sign `-1`. -/
def signOrder {α : Type*} (s : ℤˣ) (L : List α) : List α :=
  if s = 1 then L else L.reverse

/-- The passages that a meeting gives on the strand of a `κ`-curve. -/
def linkMeet :
    ((Σ i, Fin (F.n i)) ⊕ (Σ i, Fin (F.m i))) ⊕ (Σ i, Fin (F.r i)) → List (F.Crossing × Bool)
  | .inl (.inl ⟨i, t⟩) => signOrder (F.signA ⟨i, t⟩) (List.ofFn fun j => (.inl ⟨i, t, j⟩, false))
  | .inl (.inr ⟨i, j⟩) => signOrder (F.signB ⟨i, j⟩) (List.ofFn fun t => (.inl ⟨i, t, j⟩, true))
  | .inr w => if F.alphaBefore w then [(.inr (w, false), false), (.inr (w, true), true)]
      else [(.inr (w, true), true), (.inr (w, false), false)]

/-- The passages along the strand of a `κ`-curve. -/
def strand (j : Fin g) : List (F.Crossing × Bool) :=
  (F.meets j).flatMap F.linkMeet

/-- The passages along the circle at a dotted handle: above the strands and back below them. -/
def circle (i : Fin q) : List (F.Crossing × Bool) :=
  (List.ofFn fun t => (.inr (⟨i, t⟩, false), true)) ++
    (List.ofFn fun t => (.inr (⟨i, t⟩, true), false)).reverse

end HandleForm

end HandleCalculus
