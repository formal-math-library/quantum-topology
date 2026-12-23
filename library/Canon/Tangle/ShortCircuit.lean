/-
The short-circuit closure of pure braids, after Chmutov–Duzhin–Mostovoy, Introduction to
Vassiliev knot invariants, §12.4.1, with values in the string links, framings forgotten.

Main declaration: `TangleB.FT.shortCircuitClosure`.
-/
import Canon.Lemmas.Pivotal.Zigzag
import Canon.Lemmas.Tangle.ColouredBraid
import Canon.Lemmas.Tangle.StrandTwists
import Canon.Lemmas.Tangle.StringLinkClass

/-!
# The short-circuit closure

A pure braid on `(2k + 1)m` strands is closed to a string link with `m` components: its strand
ends stand in `2k + 1` columns of `m` ends, little arcs below the braid join the columns
`0` and `1`, `2` and `3`, …, little arcs above it join the columns `1` and `2`, `3` and `4`, …,
and the ends of the first column above the braid and of the last column below it stay free.

The closure is first drawn as a framed tangle with its blackboard framing. It has no closed
component and its strands keep their order. A string link has no framing, so the value of the
closure is the class of that framed tangle up to full turns of the framing of each strand.

## Main definitions

* `TangleB.FT.framedShortCircuitClosure m k`: the closed braid as a morphism of the category of
  framed tangles, with the blackboard framing.
* `TangleB.FT.UpToFraming m`: the framed tangles from `m` strands directed downwards to
  themselves, up to full turns of the framings of these strands.
* `TangleB.FT.stringLinks m`: the string links with `m` components among these classes.
* `TangleB.FT.shortCircuitClosure m k`: the map `S_k` from the pure braid group on `(2k + 1)m`
  strands to the string links with `m` components.
-/

open CategoryTheory MonoidalCategory

namespace TangleB

namespace FT

/-- The word on which the braid of a short-circuit closure with `m` components is drawn: the
word of `m` letters `true`, followed `k` times by its dual, `m` letters `false`, and the word
itself. It is the zigzag with `k` bends of the word of `m` letters `true`. -/
noncomputable abbrev shortCircuitWord (m k : ℕ) : List Bool :=
  (Pivotal.zigzagObj (C := FT) (of (List.replicate m true)) (of (List.replicate m true))ᘁ k : FT)

/-- The right dual of a word has as many letters as the word. -/
theorem length_rightDual : ∀ v : List Bool, List.length (α := Bool) ((of v)ᘁ : FT) = v.length
  | [] => rfl
  | s :: v => by
    show (List.append (α := Bool) ((of v)ᘁ : FT) [!s]).length = _
    exact (List.length_append).trans (congrArg (· + 1) (length_rightDual v))

/-- The word of a short-circuit closure has `(2k + 1)m` letters. -/
theorem length_shortCircuitWord (m : ℕ) : ∀ k : ℕ,
    (shortCircuitWord m k).length = (2 * k + 1) * m
  | 0 => by
    show (List.replicate m true).length = _
    rw [List.length_replicate]
    ring
  | k + 1 => by
    show (List.append (shortCircuitWord m k) (List.append (α := Bool)
      ((of (List.replicate m true))ᘁ : FT) (List.replicate m true))).length = _
    refine (List.length_append).trans ?_
    rw [length_shortCircuitWord m k]
    refine (congrArg (fun x => (2 * k + 1) * m + x) (List.length_append)).trans ?_
    rw [length_rightDual, List.length_replicate]
    ring

/-- The pure braid `β` on `(2k + 1)m` strands closed by little arcs, with its blackboard
framing: a morphism of the category `FT` of framed tangles from the word `X` of `m` letters
`true`, that is `m` strands directed downwards, to itself. The braid is drawn on the word
`X Xᘁ X ⋯ Xᘁ X` of `2k + 1` columns (`colouredBraid`). Below it, for each `j < k`, the ends of
the columns `2j` and `2j + 1` are joined by `m` nested arcs, the coevaluation of `X`, and the
ends of the column `2k` are free (`Pivotal.zigzagCups`); above it, for each `0 < j ≤ k`, the
ends of the columns `2j - 1` and `2j` are joined by the evaluation of `X`, and the ends of the
column `0` are free (`Pivotal.zigzagCaps`). -/
noncomputable def framedShortCircuitClosure (m k : ℕ)
    (β : ↥(Braid.PureBraidGroup ((2 * k + 1) * m))) :
    of (List.replicate m true) ⟶ of (List.replicate m true) :=
  Pivotal.zigzagCups (of (List.replicate m true)) (of (List.replicate m true))ᘁ k ≫
    colouredBraid (shortCircuitWord m k) (length_shortCircuitWord m k) β ≫
    Pivotal.zigzagCaps (of (List.replicate m true)) (of (List.replicate m true))ᘁ k

/-- Two framed tangles from `m` strands directed downwards to themselves differ only by the
framings of these strands: the second is the first followed by `m` straight strands with some
numbers of full turns of their framings (`strandTwists`). -/
@[instance_reducible]
def framingSetoid (m : ℕ) :
    Setoid (of (List.replicate m true) ⟶ of (List.replicate m true)) where
  r L L' := ∃ a : Fin m → ℤ, L ≫ strandTwists m a = L'
  iseqv :=
    ⟨fun L => ⟨0, by rw [strandTwists_zero, Category.comp_id]⟩,
      fun {L L'} ⟨a, h⟩ => ⟨-a, by
        rw [← h, Category.assoc, strandTwists_comp_neg, Category.comp_id]⟩,
      fun {L L' L''} ⟨a, h⟩ ⟨b, h'⟩ => ⟨a + b, by
        rw [← strandTwists_comp, ← Category.assoc, h, h']⟩⟩

/-- The classes of framed tangles from `m` strands directed downwards to themselves up to full
turns of the framings of the strands. A string link with `m` components, which has no framing,
is such a class: that of the string link with any framing. -/
abbrev UpToFraming (m : ℕ) : Type := Quotient (framingSetoid m)

/-- The class of a framed tangle on `m` strands when the framings of the strands are
forgotten. -/
def unframe {m : ℕ} (L : of (List.replicate m true) ⟶ of (List.replicate m true)) :
    UpToFraming m :=
  Quotient.mk (framingSetoid m) L

/-- Two framed tangles give the same class exactly when full turns of the framings of the
strands turn the one into the other. -/
theorem unframe_eq_unframe_iff {m : ℕ}
    {L L' : of (List.replicate m true) ⟶ of (List.replicate m true)} :
    unframe L = unframe L' ↔ ∃ a : Fin m → ℤ, L ≫ strandTwists m a = L' :=
  Quotient.eq (r := framingSetoid m)

/-- A morphism of framed tangles on `m` strands directed downwards is a string link with some
framing: it has a member `T` without closed components whose strands stand in the same order at
their starts and at their ends. As all ends are directed downwards, the strands start on the
upper line and end on the lower one, so the `i`-th start from the left leads to the `i`-th end
from the left, vertically below it after an isotopy moving the ends along their lines. -/
def IsStringLinkClass {m : ℕ}
    (L : of (List.replicate m true) ⟶ of (List.replicate m true)) : Prop :=
  ∃ (a : ℕ) (T : FramedTangleB a 0), IsMember L T ∧
    ∀ i j, (T.arc i 0).1 < (T.arc j 0).1 ↔ (T.arc i 1).1 < (T.arc j 1).1

/-- The string links with `m` components: the classes, up to full turns of the framings of the
strands, of the morphisms that are string links with some framing. -/
def stringLinks (m : ℕ) : Set (UpToFraming m) :=
  unframe '' {L | IsStringLinkClass L}

/-- The closed braid is a string link with some framing: a pure braid between little arcs that
can be pulled straight has no closed component and permutes no strand. -/
theorem isStringLinkClass_framedShortCircuitClosure (m k : ℕ)
    (β : ↥(Braid.PureBraidGroup ((2 * k + 1) * m))) :
    IsStringLinkClass (framedShortCircuitClosure m k β) :=
  exists_isMember_comp_colouredBraid _ _ _ _ (Pivotal.zigzagCups_comp_zigzagCaps _ _ k)

/-- The short-circuit closure `S_k` of the pure braids on `(2k + 1)m` strands: the map that
closes a pure braid `β` to a string link with `m` components.

The strand ends of the braid stand in `2k + 1` columns of `m` ends, numbered from `0`. Little arcs
below the braid join the column `2j` to the column `2j + 1` for each `j < k`, little arcs above it
join the column `2j - 1` to the column `2j` for each `0 < j ≤ k`, and the ends of the column `0`
above and of the column `2k` below are the ends of the string link, which runs downwards. In the
even columns the strands are directed downwards, in the odd ones upwards. The closed braid is a
framed tangle by its blackboard framing (`framedShortCircuitClosure`), without closed component
and with its strands in one order at both ends, and the string link is its class with the
framings of the strands forgotten (`unframe`): a kink in a strand plays no role.

See more: cdm-vassiliev-book p.366
See more: cdm-vassiliev-book p.366
Convention: a string link, which has no framing, is the class up to full turns of each strand's framing of a framed tangle of `m` downward strands, no closed component, in the same order at both ends (`stringLinks`); the lattice point `(i, l)` is the `i`-th end of column `l` from the left for even `l`, from the right for odd `l`: the little arcs are nested; any `m`. -/
noncomputable def shortCircuitClosure (m k : ℕ)
    (β : ↥(Braid.PureBraidGroup ((2 * k + 1) * m))) : stringLinks m :=
  ⟨unframe (framedShortCircuitClosure m k β), framedShortCircuitClosure m k β,
    isStringLinkClass_framedShortCircuitClosure m k β, rfl⟩

end FT

end TangleB
