import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.CategoryTheory.Simple

/-!
# Split linear categories

Over a field that is not algebraically closed a simple object of a linear category can have more
endomorphisms than the scalars.  The category is split if this does not happen.

## Main definitions

* `Published2.IsSplitCategory k C`: the `k`-linear category `C` is split.
-/

universe w v u

open CategoryTheory

namespace Published2

/-- A linear category `C` over a field `k` is **split** if every endomorphism of a simple object `X`
is a multiple `c · id_X` of the identity by a scalar `c` of `k`, so that `End(X) ≅ k`.

See more: egno-tensor-categories p.104
Convention: of the two forms that the source calls equivalent this is the second; it also makes sense for categories that are not locally finite abelian. -/
def IsSplitCategory (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Preadditive C]
    [Linear k C] : Prop :=
  ∀ (X : C) [Simple X] (f : X ⟶ X), ∃ c : k, f = c • 𝟙 X

end Published2
