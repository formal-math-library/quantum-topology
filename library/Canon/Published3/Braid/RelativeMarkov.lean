import Canon.Braid.Stabilisation

/-!
# Markov moves on braids with open strands

Close up the strands of a braid on `n` strands from the number `p` on, each bottom end being
joined to the top end above it, and leave the first `p` strands open: the result is a tangle with
`p` ends on the top and `p` ends on the bottom. The relative version of Markov's theorem allows
only those Markov moves that leave the open strands in place: the conjugations take place among
the closed strands, and since the other factors can no longer be carried around the closure, the
new crossing of a stabilisation may be inserted at any level of the braid.

## Main definitions

* `Published3.Braid.RelativeMarkovMove p x y`: one such move turns the braid `x` into `y`.
* `Published3.Braid.RelativeMarkovEquiv p x y`: a finite sequence of such moves does.

They rest on `Published3.Braid.IsInsertion p x y`, which says that the braid `y` is got from `x`
by a stabilisation at some level. A braid with an unspecified number of strands is an element of
the sigma type `Σ n, BraidGroup n`.
-/

namespace Published3.Braid

open _root_.Braid BraidGroup

/-- The braid `y` is a stabilisation of the braid `x` at some level, the first `p` strands being
open. If `x` is a braid on `n` strands, this means that `n ≥ 1`, that `n ≥ p`, and that for some
factorisation `x = α * β` in `B_n` the braid `y` is one of `α * σ i * β` and `α * (σ i)⁻¹ * β` in
`B_{n+1}`, where one closed strand has been added after the last one and `σ i`, `i + 1 = n`, is
the crossing of the two last strands. -/
def IsInsertion (p : ℕ) (x y : Σ n, BraidGroup n) : Prop :=
  p ≤ x.1 ∧ ∃ (i : Fin x.1) (α β : BraidGroup x.1), i.val + 1 = x.1 ∧ x.2 = α * β ∧
    (y = ⟨x.1 + 1, inclSucc x.1 α * σ (n := x.1 + 1) i * inclSucc x.1 β⟩ ∨
      y = ⟨x.1 + 1, inclSucc x.1 α * (σ (n := x.1 + 1) i)⁻¹ * inclSucc x.1 β⟩)

/-- One Markov move relative to the first `p` strands turns the braid `x` into the braid `y`.
Here the first `p` strands are open and the others are closed up. There are three kinds of moves.
A conjugation replaces a braid `β` on `n` strands by `(σ i)⁻¹ * β * σ i` or `σ i * β * (σ i)⁻¹`,
for a crossing `σ i` of two closed strands, `i ≥ p`. A stabilisation adds one closed strand on
the right and replaces a product `α * β` of braids on `n` strands by `α * σ_n * β` or
`α * σ_n⁻¹ * β`, with `σ_n` the crossing of the two last of the `n + 1` strands; here `n ≥ 1` and
`n ≥ p`. A destabilisation is a stabilisation read backwards.

See more: standard notion (relative version of Markov's theorem, Lambropoulou and Rourke, Markov's theorem in 3-manifolds, 1997)
Convention: strands and generators are numbered from 0, the open strands are 0, …, p − 1, and the crossings of two closed strands are the generators σ i with p ≤ i; the new strand comes last. -/
def RelativeMarkovMove (p : ℕ) (x y : Σ n, BraidGroup n) : Prop :=
  (∃ i : Fin (x.1 - 1), p ≤ i.val ∧
    (y = ⟨x.1, (σ i)⁻¹ * x.2 * σ i⟩ ∨ y = ⟨x.1, σ i * x.2 * (σ i)⁻¹⟩)) ∨
    IsInsertion p x y ∨ IsInsertion p y x

/-- The braids `x` and `y` are Markov equivalent relative to their first `p` strands, which stay
open: a finite sequence of Markov moves relative to these strands leads from `x` to `y`.

See more: standard notion (relative version of Markov's theorem, Lambropoulou and Rourke, Markov's theorem in 3-manifolds, 1997)
Convention: strands are numbered from 0 and the open strands are 0, …, p − 1; braids on fewer than `p` strands are equivalent to themselves alone. -/
def RelativeMarkovEquiv (p : ℕ) (x y : Σ n, BraidGroup n) : Prop :=
  Relation.EqvGen (RelativeMarkovMove p) x y

end Published3.Braid
