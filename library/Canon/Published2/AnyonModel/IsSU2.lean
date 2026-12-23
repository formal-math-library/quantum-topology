/-
The braided fusion categories SU(2)_k.
-/
import Canon.Published2.AnyonModel.Realization
import Canon.Published2.AnyonModel.SU2

/-!
# The categories `SU(2)_k`

The particles of the anyon model `SU(2)_k` are the simple objects of a braided fusion category.

## Main definition

* `Published2.AnyonModel.IsSU2 k C`: the category `C` realises the model.
-/

universe v u

namespace Published2.AnyonModel

open CategoryTheory

/-- The braided category `C` is the category of particles of the anyon model `SU(2)_k`: it is a
complex linear fusion category with the simple objects `0, …, k`, twice the spins, whose fusion
rules, F-symbols and R-symbols in some bases of the splitting spaces are those of the model.

See more: bfn-measurement-only-interferometry p.51
Convention: the bases are not part of the data, so the category is determined up to equivalence. -/
def IsSU2 (k : ℕ) (C : Type u) [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
    [BraidedCategory C] : Prop :=
  Nonempty (Realization (su2N k) (su2F k) (su2R k) C)

end Published2.AnyonModel
