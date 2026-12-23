/-
Braids in layered tangle diagrams: the diagram of a braid word, its short-circuit closure, and
Stanford's equivalence of diagrams by commutators of pure braids.
-/
import Canon.Braid.Pure
import Canon.Published2.LayeredTangle.Isotopy
import Mathlib.GroupTheory.Nilpotent

/-!
# Braids in layered tangle diagrams

A word in the generators of the braid group draws a braid, one crossing for each letter.  Here it is
a tangle diagram in layered form.  A braid can be closed to a long knot, and a pure braid can be put
in the place of parallel strands of a link.

## Main definitions

* `Published2.LayeredTangle.braid t w`: the diagram of the braid word `w`.
* `Published2.LayeredTangle.shortCircuit τ x w`: the short-circuit closure of `w`.
* `Published2.LayeredTangle.PEquivalent k D D'`: the diagrams `D` and `D'` are `P'_k`-equivalent.
-/

open Diagram.Layered Diagram.Layered.Piece Braid

namespace Published2.LayeredTangle

universe u

variable {Λ : Type u}

/-- The **diagram of a braid word** `w` in layered form, one crossing for each letter.  The word is
drawn from top to bottom and the layers are read from bottom to top, so the first letter is the last
layer.  The letter `(i, over)` is the crossing of the strands in the positions `i` and `i + 1` in
which the strand that goes up to the right passes over the other one if `over` is true, and under it
otherwise.  The function `t` gives the labels of the strands at the top.

See more: birman-brendle-braids-survey p.4
Convention: strands with any labels, as in `Diagram.Layered`; positions are numbered from 0. -/
def braid {n : ℕ} : (Fin n → Λ) → List (Fin (n - 1) × Bool) → List (Layer Λ PEmpty.{1})
  | _, [] => []
  | t, (i, over) :: w =>
    braid (t ∘ BraidGroup.adjSwap n i) w ++
      [((List.ofFn t).take i, cross (t ⟨i + 1, by omega⟩) (t ⟨i, by omega⟩) over,
        (List.ofFn t).drop (i + 2))]

/-- The **short-circuit closure** of a braid word `w` on `2 * k + 1` strands, a long knot if the
braid is pure.  Little arcs join the strands in turn: with strands numbered from `0`, at the bottom
the strands `0` and `1`, `2` and `3`, …, and at the top the strands `1` and `2`, `3` and `4`, ….
The strand `0` at the top and the strand `2 * k` at the bottom are left free.

See more: cdm-vassiliev-book p.366
Convention: one component; the strands in even positions carry the label `x`, those in odd positions `τ x`, so for the two directions of a strand and their exchange `τ` neighbours run in opposite directions. -/
def shortCircuit (τ : Λ → Λ) (x : Λ) {k : ℕ} (w : List (Fin (2 * k + 1 - 1) × Bool)) :
    List (Layer Λ PEmpty.{1}) :=
  (List.range k).map (fun j => ([], cup x, x :: (List.replicate j [τ x, x]).flatten)) ++
    braid (fun i : Fin (2 * k + 1) => if Even i.1 then x else τ x) w ++
    (List.range k).reverse.map fun j => ([x], cap x, (List.replicate j [τ x, x]).flatten)

/-- **`P'_k`-equivalence** of links in space that are given by diagrams, after Stanford: the links
of `D` and `D'` are isotopic to two links with diagrams that agree but for one box.  In the box the
first one has `n` parallel strands and the second one a pure braid that lies in the `k`-th term of
the lower central series of the pure braid group on `n` strands.  The relation for links in any
3-manifold is `Clasper.Link.PEquivalentUpToIsotopy`, and for knots in space the two agree.

See more: standard notion (T. Stanford, Vassiliev invariants and knots modulo pure braid subgroups)
See more: habiro-claspers p.43
See more: habiro-claspers p.43
Convention: links in 3-space, by diagrams up to their moves; the box is a level of the diagram, all of whose strands are upright; strands have any labels, such as directions; terms are numbered from 1: the `k`-th is `Subgroup.lowerCentralSeries` at `k - 1`, and `k = 0` is read as `k = 1`. -/
def PEquivalent {τ : Λ → Λ} (k : ℕ)
    (D D' : {ls : List (Layer Λ PEmpty.{1}) // IsPath τ PEmpty.elim PEmpty.elim [] ls []}) : Prop :=
  ∃ (E E' : {ls : List (Layer Λ PEmpty.{1}) // IsPath τ PEmpty.elim PEmpty.elim [] ls []}) (n : ℕ)
    (t : Fin n → Λ) (w : List (Fin (n - 1) × Bool)) (A B : List (Layer Λ PEmpty.{1})),
    IsIsotopic D E ∧ IsIsotopic D' E' ∧
      BraidGroup.mk n (FreeGroup.mk w) ∈ (PureBraidGroup n).lowerCentralSeries (k - 1) ∧
      IsPath τ PEmpty.elim PEmpty.elim [] A (List.ofFn t) ∧
        E.1 = A ++ B ∧ E'.1 = A ++ braid t w ++ B

end Published2.LayeredTangle
