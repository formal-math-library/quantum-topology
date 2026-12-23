/-
The monodromy filtration of a nilpotent endomorphism.
-/
import Mathlib.Algebra.Module.Submodule.Range

/-!
# The monodromy filtration

A nilpotent endomorphism `N` of a vector space `V` gives an increasing filtration of `V`, which `N`
lowers by two steps, and for which `N ^ i` identifies the graded piece of index `i` with that of
index `-i`.

## Main definition

* `Published3.monodromyFiltration N i`: the step of index `i` of this filtration.
-/

namespace Published3

/-- The step of index `i` of the **monodromy filtration** of a nilpotent endomorphism `N` of `V`:
the sum of the submodules `ker N ^ (a + 1) ∩ im N ^ b` over the natural numbers `a`, `b` with
`a - b = i`.

See more: scholze-perfectoid-spaces p.48
Convention: the source defines the filtration by its properties and then gives this formula; `V` is a module over any ring, and the formula makes sense for all endomorphisms, but it has these properties when `N` is nilpotent. -/
def monodromyFiltration {R V : Type*} [Ring R] [AddCommGroup V] [Module R V]
    (N : Module.End R V) (i : ℤ) : Submodule R V :=
  ⨆ (a : ℕ) (b : ℕ) (_ : (a : ℤ) - b = i), LinearMap.ker (N ^ (a + 1)) ⊓ LinearMap.range (N ^ b)

end Published3
