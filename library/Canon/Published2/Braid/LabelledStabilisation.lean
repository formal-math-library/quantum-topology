/-
Positive Markov stabilisations of labelled braids.
-/
import Canon.Braid.Perm
import Canon.Braid.PositiveStabilisation
import Mathlib.Data.Fin.Tuple.Basic

/-!
# Positive stabilisations of labelled braids

The strands of a braid carry labels, for instance the colours of the components of the closed braid.
A positive stabilisation of the closed braid adds a small loop around the axis, with one positive
crossing, to one of its strands.  The braid gets one more strand, and this strand gets the label of
the strand that carries the loop.

Markov's move makes such a loop in the last strand of a braid.  A loop in another strand is made in
a conjugate braid, in which that strand is the last one.

## Main definition

* `Published2.Braid.IsPositiveStabilisationAt p x c y d`: the braid `y` with the labels `d` is a
  positive stabilisation of the braid `x` with the labels `c` at the place `p`.
-/

namespace Published2.Braid

open _root_.Braid

/-- The braid `y` with the labels `d` is a **positive stabilisation** of the braid `x` with the
labels `c` at the place `p`: up to conjugation it arises from `x` by a positive Markov move in which
the last strand is the one that starts at the place `p`.  The labels follow the strands, and the new
strand has the label of the strand at `p`.

As in Markov's theorem, `y` is not determined by `x` and `p`: the closed braids are considered up to
isotopy, and the loop reaches the axis along a path that may be chosen.

See more: birman-brendle-braids-survey p.18
Convention: the label `c k` belongs to the strand that starts at the place `k`, counted from `0`, at the top; the source has no labels, which is the case of a single label.  The labels of a closed braid are constant on its components; the definition does not ask for this. -/
def IsPositiveStabilisationAt {n : ℕ} {ι : Type*} (p : Fin n) (x : BraidGroup n) (c : Fin n → ι)
    (y : BraidGroup (n + 1)) (d : Fin (n + 1) → ι) : Prop :=
  ∃ (g : BraidGroup n) (h : BraidGroup (n + 1)),
    ((BraidGroup.toPerm n g)⁻¹ p).val + 1 = n ∧
    PositiveMarkovMove ⟨n, g⁻¹ * x * g⟩ ⟨n + 1, h⁻¹ * y * h⟩ ∧
    d ∘ BraidGroup.toPerm (n + 1) h = Fin.snoc (c ∘ BraidGroup.toPerm n g) (c p)

end Published2.Braid
