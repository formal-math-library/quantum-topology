/-
The link of a code in handle form with further strands over the bundles at its dotted handles.
-/
import Canon.Trisection.Proofs.Algebra.HandleCode

/-!
# Links with further strands over the bundles

In a flat picture the strands through a dotted handle may pass under further pieces of the
`κ`-curves before they reach its circle.  These pieces add a crossing for each of them and each
strand of the bundle; they do not enter the code.

## Main definitions

* `HandleCalculus.HandleForm.ExtraStrands`: the further pieces with their places on the curves.
* `HandleCalculus.HandleForm.ExtraStrands.Crossing`, `…positive`, `…strand`, `…circle`: the link.
-/

namespace HandleCalculus

namespace HandleForm

variable {p q g : ℕ}

/-- For every dotted handle the pieces that pass over its bundle, with their signs and their
places among the meetings of the `κ`-curves. -/
structure ExtraStrands (F : HandleForm p q g) where
  /-- The numbers of the pieces. -/
  num : Fin q → ℕ
  /-- Their signs, as those of crossings with a `β`-curve. -/
  sign : (Σ i, Fin (num i)) → ℤˣ
  /-- What each `κ`-curve meets, in order, with the pieces. -/
  meets : Fin g → List ((((Σ i, Fin (F.n i)) ⊕ (Σ i, Fin (F.m i))) ⊕ (Σ i, Fin (F.r i))) ⊕
    (Σ i, Fin (num i)))
  /-- Without the pieces these are the meetings of the code. -/
  filterMap_meets : ∀ j, (meets j).filterMap Sum.getLeft? = F.meets j

namespace ExtraStrands

variable {F : HandleForm p q g} (E : F.ExtraStrands)

/-- The crossings: those of the link and one for every strand through a dotted handle and every
piece over it. -/
abbrev Crossing : Type :=
  F.Crossing ⊕ (Σ i, Fin (F.r i) × Fin (E.num i))

/-- Whether a crossing is positive. -/
def positive : E.Crossing → Bool
  | .inl c => F.positive c
  | .inr ⟨i, t, x⟩ => decide (E.sign ⟨i, x⟩ ≠ F.signW ⟨i, t⟩)

/-- The passages that a meeting gives: a strand through a dotted handle passes under the pieces
on the side of `α`, away from the circle. -/
def linkMeet :
    (((Σ i, Fin (F.n i)) ⊕ (Σ i, Fin (F.m i))) ⊕ (Σ i, Fin (F.r i))) ⊕ (Σ i, Fin (E.num i)) →
      List (E.Crossing × Bool)
  | .inl (.inl a) => (F.linkMeet (.inl a)).map (Prod.map .inl id)
  | .inl (.inr ⟨i, t⟩) =>
      if F.alphaBefore ⟨i, t⟩ then
        (List.ofFn fun x => (.inr ⟨i, t, x⟩, false)) ++
          (F.linkMeet (.inr ⟨i, t⟩)).map (Prod.map .inl id)
      else (F.linkMeet (.inr ⟨i, t⟩)).map (Prod.map .inl id) ++
        (List.ofFn fun x => (.inr ⟨i, t, x⟩, false)).reverse
  | .inr ⟨i, x⟩ => signOrder (E.sign ⟨i, x⟩) (List.ofFn fun t => (.inr ⟨i, t, x⟩, true))

/-- The passages along the strand of a `κ`-curve. -/
def strand (j : Fin g) : List (E.Crossing × Bool) :=
  (E.meets j).flatMap E.linkMeet

/-- The passages along the circle at a dotted handle. -/
def circle (i : Fin q) : List (E.Crossing × Bool) :=
  (F.circle i).map (Prod.map .inl id)

end ExtraStrands

end HandleForm

end HandleCalculus
