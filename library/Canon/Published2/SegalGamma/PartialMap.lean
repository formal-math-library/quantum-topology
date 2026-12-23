import Canon.HigherCat.Gamma
import Mathlib.Data.PFun

/-!
# The partial map of a morphism of Segal's category

A pointed map from `⟨m⟩ = {0, …, m}` to `⟨k⟩ = {0, …, k}` is the same as a partially defined map
from `{1, …, m}` to `{1, …, k}`, undefined at the elements that the pointed map sends to the base
point.

## Main definitions

* `Published2.SegalGamma.partialMap f`: the partial map of the morphism `f` of Segal's category `Γ`.
-/

open CategoryTheory HigherCat

namespace Published2.SegalGamma

/-- The **partial map** of a morphism `f` from `⟨m⟩` to `⟨k⟩` of Segal's category `Γ`: the partially
defined map from the elements of `⟨m⟩` other than the base point to the elements of `⟨k⟩` other than
the base point that is defined at `i` when `f i` is not the base point, and then has the value
`f i`.

See more: lurie-ha p.166
Convention: the element `i : Fin m` stands for the element `i + 1` of `⟨m⟩ = {0, …, m}`, whose base point is `0`. -/
def partialMap {m k : ℕ} (f : @Quiver.Hom SegalGamma _ m k) : Fin m →. Fin k := fun i =>
  ⟨f.hom.toFun i.succ ≠ 0, fun h => (f.hom.toFun i.succ).pred h⟩

end Published2.SegalGamma
