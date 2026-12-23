import Canon.TensorCat.Centralizer

/-!
# Symmetric braided categories

A braided monoidal category is symmetric when it coincides with its Müger centralizer: every
object centralizes every object, that is every double braiding is an identity.

* `TensorCat.IsSymmetricBraided C`: the braided category `C` is symmetric.

The Müger centralizer of `C` in itself is the class of objects `TensorCat.mugerCenter C`.
-/

universe v u

namespace TensorCat

open CategoryTheory MonoidalCategory

variable (C : Type u) [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- A braided monoidal category `C` is symmetric when its Müger centralizer `C′`, the class of
the objects of `C` that centralize every object of `C`, is all of `C`. Equivalently, the double
braiding `c_{Y,X} ∘ c_{X,Y}` is the identity of `X ⊗ Y` for all objects `X` and `Y`; the
braiding is then called symmetric.

See more: dgno-braided-fusion-i p.19
See more: rowell-wang-math-tqc p.12
Convention: `C` may be any braided monoidal category, a braided fusion category in the source; its Müger centralizer is given as the class of objects `TensorCat.mugerCenter C`, and `C′ = C` says that this class contains every object. -/
def IsSymmetricBraided : Prop :=
  mugerCenter C = ⊤

end TensorCat
