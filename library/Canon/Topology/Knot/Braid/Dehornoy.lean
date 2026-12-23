import Canon.Topology.Knot.Braid.Word
import Mathlib.Algebra.PresentedMonoid.Basic
import Canon.GroupTheory.OrderableGroup

namespace BraidGroup

variable {n : ℕ}

/-- A word `w` in the Artin generators of `B_n` is *`i`-positive* (`σ_i`-positive in
Fenn–Greene–Rolfsen–Rourke–Wiest) if it contains the letter `(i, true)`, does not contain
`(i, false)`, and every letter `(j, b)` of `w` has `i ≤ j`: the generator `sigma i` is the
smallest one occurring, and it occurs only with positive exponent. The letter `(i, true)` is
`sigma i`, the sources' `σ_{i+1}`: the sources' `1`-positive words are the `0`-positive ones
here.
See more: Clay–Rolfsen, Ordered groups and topology, §7.2, unnumbered (p. 85).
See more: Fenn–Greene–Rolfsen–Rourke–Wiest, Ordering the braid groups, §4, unnumbered (p. 8).
Catalogue: qt-def-sigma-positive-braid. -/
def IsSigmaPositiveWord (n : ℕ) (i : Fin (n - 1)) (w : List (Fin (n - 1) × Bool)) : Prop :=
  (i, true) ∈ w ∧ (i, false) ∉ w ∧ ∀ a ∈ w, i ≤ a.1

/-- A word `w` in the Artin generators of `B_n` is *`i`-negative* if it contains the letter
`(i, false)`, does not contain `(i, true)`, and every letter `(j, b)` of `w` has `i ≤ j`: the
generator `sigma i` is the smallest one occurring, and it occurs only with negative exponent.
The letter `(i, false)` is `(sigma i)⁻¹`, the sources' `σ_{i+1}⁻¹`: Clay–Rolfsen's `1`-negative
words are the `0`-negative ones here.
See more: Clay–Rolfsen, Ordered groups and topology, §7.2, unnumbered (p. 85).
FGRRW print no negative word; p. 9 defines negative braids only, see `IsSigmaNegativeAt`
Catalogue: qt-def-sigma-positive-braid. -/
def IsSigmaNegativeWord (n : ℕ) (i : Fin (n - 1)) (w : List (Fin (n - 1) × Bool)) : Prop :=
  (i, false) ∈ w ∧ (i, true) ∉ w ∧ ∀ a ∈ w, i ≤ a.1

/-- Being an `i`-positive word is decidable: the three clauses are finite checks on the list.
This is a computational auxiliary, a Lean decidability device for the word predicate
`BraidGroup.IsSigmaPositiveWord`, not the printed definition: the printed passage belongs with
`BraidGroup.IsSigmaPositiveWord` and `BraidGroup.IsSigmaPositiveAt`. The indexing is 0-based,
`Fin (n - 1)`, against the printed `σ_1, …, σ_{n−1}`: the `Fin` index `i` stands for `σ_{i+1}`;
the pair `(i, true)` encodes `σ_i` and `(i, false)` encodes `σ_i^{-1}`, where `σ_i` is read in the
0-based count: the generator `sigma i`, printed `σ_{i+1}`.
Not claimed: decidability of the braid predicate `BraidGroup.IsSigmaPositiveAt`, which
quantifies over all the words representing a braid.
See more: Clay–Rolfsen, Ordered groups and topology, §7.2, unnumbered (p. 85).
See more: Fenn–Greene–Rolfsen–Rourke–Wiest, Ordering the braid groups, §4, unnumbered (p. 8).
Catalogue: qt-def-sigma-positive-braid. -/
instance decidablePredIsSigmaPositiveWord (n : ℕ) (i : Fin (n - 1)) :
    DecidablePred (IsSigmaPositiveWord n i) := fun _ : List (Fin (n - 1) × Bool) => by
  unfold IsSigmaPositiveWord; infer_instance

/-- Being an `i`-negative word is decidable: the three clauses are finite checks on the list.
This is a computational auxiliary, a Lean decidability device for the word predicate
`BraidGroup.IsSigmaNegativeWord`, not the printed definition. The indexing is 0-based,
`Fin (n - 1)`, against the printed `σ_1, …, σ_{n−1}`: the `Fin` index `i` stands for `σ_{i+1}`;
the pair `(i, true)` encodes `σ_i` and `(i, false)` encodes `σ_i^{-1}`, where `σ_i` is read in the
0-based count: the generator `sigma i`, printed `σ_{i+1}`.
Not claimed: decidability of the braid predicate `BraidGroup.IsSigmaNegativeAt`, which
quantifies over all the words representing a braid.
See more: Clay–Rolfsen, Ordered groups and topology, §7.2, unnumbered (p. 85).
See more: Fenn–Greene–Rolfsen–Rourke–Wiest, Ordering the braid groups, §4, unnumbered (pp. 8–9;
the negative-braid sentence is on p. 9).
Catalogue: qt-def-sigma-positive-braid. -/
instance decidablePredIsSigmaNegativeWord (n : ℕ) (i : Fin (n - 1)) :
    DecidablePred (IsSigmaNegativeWord n i) := fun _ : List (Fin (n - 1) × Bool) => by
  unfold IsSigmaNegativeWord; infer_instance

/-- A braid `β ∈ B_n` is *`i`-positive* if it admits a representative word in the Artin
generators that is `i`-positive (`BraidGroup.IsSigmaPositiveWord`); the index `i` is the sources'
`i + 1`. Other representatives of `β` need not be `i`-positive.
See more: Clay–Rolfsen, Ordered groups and topology, §7.2, unnumbered (p. 85).
See more: Fenn–Greene–Rolfsen–Rourke–Wiest, Ordering the braid groups, §4, unnumbered (p. 8).
Catalogue: qt-def-sigma-positive-braid. -/
def IsSigmaPositiveAt (i : Fin (n - 1)) (β : BraidGroup n) : Prop :=
  ∃ w : List (Fin (n - 1) × Bool), IsSigmaPositiveWord n i w ∧ ofWord n w = β

/-- A braid `β ∈ B_n` is *`i`-negative* when it is represented by a word in the Artin generators
that is `i`-negative (`BraidGroup.IsSigmaNegativeWord`), as in Clay–Rolfsen. The index `i` is the
sources' `i + 1`. Fenn–Greene–Rolfsen–Rourke–Wiest define negative braids, not negative words:
a braid is `σ_i`-negative when its inverse is `σ_i`-positive.
See more: Clay–Rolfsen, Ordered groups and topology, §7.2, unnumbered (p. 85).
See more: Fenn–Greene–Rolfsen–Rourke–Wiest, Ordering the braid groups, §4, unnumbered (p. 9).
Catalogue: qt-def-sigma-positive-braid. -/
def IsSigmaNegativeAt (i : Fin (n - 1)) (β : BraidGroup n) : Prop :=
  ∃ w : List (Fin (n - 1) × Bool), IsSigmaNegativeWord n i w ∧ ofWord n w = β

/-- The Dehornoy positive cone `P_D ⊆ B_n`: the braids that are `i`-positive for some `i`
(`BraidGroup.IsSigmaPositiveAt`). It is empty for `n = 0, 1`. That it is a positive cone is
Dehornoy's theorem, not claimed here.
See more: Clay–Rolfsen, Ordered groups and topology, §7.2, unnumbered (p. 85).
Catalogue: qt-def-dehornoy-ordering. -/
def dehornoyCone (n : ℕ) : Set (BraidGroup n) :=
  {β : BraidGroup n | ∃ i : Fin (n - 1), IsSigmaPositiveAt i β}

/-- The Dehornoy ordering of `B_n`: `β <_D β'` if and only if `β⁻¹ β' ∈ P_D`, the relation
`Group.ConeOrder` of the Dehornoy cone `BraidGroup.dehornoyCone`. This is Clay–Rolfsen's
left-invariant convention. Fenn–Greene–Rolfsen–Rourke–Wiest, §4, take the quotient on the other
side and obtain a right-invariant relation; that relation is not this definition. It is defined as a relation and no order instance is
declared.
See more: Clay–Rolfsen, Ordered groups and topology, §7.2, unnumbered (p. 85).
Catalogue: qt-def-dehornoy-ordering. -/
def DehornoyLT (β β' : BraidGroup n) : Prop :=
  Group.ConeOrder (dehornoyCone n) β β'

end BraidGroup
