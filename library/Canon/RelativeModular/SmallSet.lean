/-
Small symmetric subsets of an abelian group.
-/
import Mathlib.Algebra.Group.Action.Pointwise.Set.Basic
import Mathlib.Data.Set.Lattice
import Mathlib.Data.Finset.Basic

/-!
# Small symmetric subsets of an abelian group

In the theory of relative modular categories the degrees at which the category may fail to be
semisimple form a subset `X` of the grading group `G` that is symmetric and small: no finite
family of translates of `X` covers `G`.  Smallness is what makes generic degrees plentiful.

## Main definitions

* `RelativeModular.IsSmallSymmetric X`: `-X = X` and no finite union of translates `g + X`
  is all of `G`.
-/

namespace RelativeModular

open scoped Pointwise

/-- A subset `X` of an abelian group `G`, written additively, is *small and symmetric* when
`-X = X` and `G` is not the union of finitely many translates `g + X`.

Convention: additive notation for `G` (the source's Definition 4.2 (4) is multiplicative).

See more: costantino-geer-patureau-surgery-non-semisimple p.23 -/
def IsSmallSymmetric {G : Type*} [AddCommGroup G] (X : Set G) : Prop :=
  -X = X ∧ ∀ s : Finset G, (⋃ g ∈ s, g +ᵥ X) ≠ Set.univ

end RelativeModular
