/-
The defining sequences of Bing–Whitehead decompositions.
-/
import Canon.Published3.BingWhitehead.Pattern

/-!
# Defining sequences of Bing–Whitehead decompositions

A Bing–Whitehead decomposition is given by a decreasing sequence of sets, each of which consists of
finitely many disjoint solid tori.  At some of the stages every solid torus is replaced by a
ramified Bing double in it, at the other stages by a ramified Whitehead double.

## Main definitions

* `Published3.BingWhitehead.IsDefiningSequence k M`: the sets `M n` are a defining sequence, with a
  Bing stage for `k n = true` and a Whitehead stage for `k n = false`.
* `Published3.BingWhitehead.bingWeight k n`: the weight of the Bing stages among the first `n`.
-/

noncomputable section

namespace Published3.BingWhitehead

open Metric Topology

/-- The subset `S` of the solid torus `S¹ × D²` is one of the standard ramified doubles, where the
number `n` of parallel copies is not zero. For `b = true` it is the union of the solid tori of the
`n`-fold ramified Bing double, for `b = false` that of a ramified Whitehead double with any signs of
the clasps. -/
def IsStandardDouble (b : Bool) (S : Set (Circle × closedBall (0 : ℂ) 1)) : Prop :=
  match b with
  | true => ∃ n : ℕ, n ≠ 0 ∧ S = ⋃ i, ramifiedBing n i
  | false => ∃ (n : ℕ) (σ : Fin n → Bool), n ≠ 0 ∧ S = ⋃ j, ramifiedWhitehead σ j

/-- The sets `M 0 ⊇ M 1 ⊇ ⋯` are a **defining sequence** of a Bing–Whitehead decomposition of `X`.
The set `M 0` has finitely many connected components. Every component of `M n` is a solid torus, and
with suitable coordinates of this solid torus the part of `M (n + 1)` in it is a standard ramified
double: a Bing double when `k n` is `true`, a Whitehead double when `k n` is `false`.

See more: Ancel and Starbird, The shrinkability of Bing–Whitehead decompositions
Convention: ramified doubles with any number of parallel copies are admitted, the classical case is one copy; `M 0` can have several components, and `X` is any topological space. -/
structure IsDefiningSequence {X : Type*} [TopologicalSpace X] (k : ℕ → Bool) (M : ℕ → Set X) :
    Prop where
  finite_components : ((fun x => connectedComponentIn (M 0) x) '' M 0).Finite
  antitone : Antitone M
  exists_isStandardDouble : ∀ n, ∀ x ∈ M n, ∃ e : Circle × closedBall (0 : ℂ) 1 → X,
    IsClosedEmbedding e ∧ Set.range e = connectedComponentIn (M n) x ∧
      IsStandardDouble (k n) (e ⁻¹' M (n + 1))

/-- The **weight of the Bing stages** among the first `n` stages of a Bing–Whitehead decomposition
with Bing stages for `k i = true` and Whitehead stages for `k i = false`. A Bing stage counts
`2 ^ (-w)`, where `w` is the number of the Whitehead stages before it. The theorem of Ancel and
Starbird on the shrinking of Bing–Whitehead decompositions asks whether these weights are bounded.

See more: Ancel and Starbird, The shrinkability of Bing–Whitehead decompositions -/
def bingWeight (k : ℕ → Bool) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range n with k i = true, (1 / 2) ^ {j ∈ Finset.range i | k j = false}.card

end Published3.BingWhitehead

end
