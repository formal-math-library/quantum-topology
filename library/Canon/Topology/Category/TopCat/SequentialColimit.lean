/-
Sequential colimits of topological spaces.
-/
import Mathlib.Topology.Category.TopCat.Basic

/-!
# Sequential colimits of spaces

* `TopCat.IsSequentialColimit f ι`: the continuous maps `ι n : X n ⟶ Y` make the space `Y` the
  colimit, in the category of topological spaces, of the sequence of spaces
  `X 0 → X 1 → X 2 → ⋯` with continuous maps `f n : X n ⟶ X (n + 1)`.

`Sanity.lean` proves that this is the same as being a colimit of the diagram
`Functor.ofSequence f` in Mathlib's sense, so that the colimit exists and is unique up to a
unique homeomorphism; that the points of `Y` are the points of the `X n` with two of them
identified exactly when they have the same image in some later `X k`, and that a subset of `Y`
is closed exactly when its preimage in each `X n` is closed; and that for injective `f n` the
space `Y` is the increasing union of the `X n` with the topology of the union, which is the
notion `Topology.IsSeqUnion`.
-/

universe u

open CategoryTheory

namespace TopCat

/-- The continuous maps `ι n : X n ⟶ Y` exhibit the space `Y` as the sequential colimit of the
sequence of spaces `X 0 → X 1 → X 2 → ⋯` with continuous maps `f n : X n ⟶ X (n + 1)`, that
is, as the colimit of this sequence in the category of topological spaces: `ι (n + 1) ∘ f n`
is `ι n` for every `n`, and for every space `Z` and continuous maps `g n : X n ⟶ Z` such that
`g (n + 1) ∘ f n` is `g n` for every `n`, there is exactly one continuous map `h : Y ⟶ Z` such
that `h ∘ ι n` is `g n` for every `n`. The maps `f n` are arbitrary continuous maps.

See more: standard textbooks -/
def IsSequentialColimit {X : ℕ → TopCat.{u}} (f : ∀ n, X n ⟶ X (n + 1)) {Y : TopCat.{u}}
    (ι : ∀ n, X n ⟶ Y) : Prop :=
  (∀ n, f n ≫ ι (n + 1) = ι n) ∧
    ∀ (Z : TopCat.{u}) (g : ∀ n, X n ⟶ Z), (∀ n, f n ≫ g (n + 1) = g n) →
      ∃! h : Y ⟶ Z, ∀ n, ι n ≫ h = g n

end TopCat
