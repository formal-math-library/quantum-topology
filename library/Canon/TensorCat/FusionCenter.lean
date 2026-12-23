import Canon.TensorCat.Basic
import Canon.TensorCat.DrinfeldCenter
import Canon.TensorCat.Functor

/-!
# Braided categories that are Drinfeld centres of fusion categories

* `TensorCat.IsFusionCenter k C`: the braided `k`-linear category `C` is braided equivalent to
  the Drinfeld centre of a fusion category over `k`.
-/

universe w v u

namespace TensorCat

open CategoryTheory MonoidalCategory

/-- The braided `k`-linear monoidal category `C` is braided equivalent, by a `k`-linear braided
equivalence, to the Drinfeld centre `Z(A)` of some fusion category `A` over `k`, whose sums and
scalar multiples of morphisms are those of the underlying morphisms of `A`.

Convention: `A` has its objects in the universe above that of its morphisms; the centre has Mathlib's braiding, and as `Z(A)^rev ≅ Z(A^op)` the opposite convention gives the same property.

See more: dmno-witt-group-non p.26
See more: egno-tensor-categories p.279 -/
def IsFusionCenter (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Preadditive C]
    [Linear k C] [MonoidalCategory C] [BraidedCategory C] : Prop :=
  ∃ (A : Type (v + 1)) (_ : Category.{v} A) (_ : Preadditive A) (_ : Linear k A)
    (_ : MonoidalCategory A) (_ : MonoidalPreadditive A) (_ : MonoidalLinear k A),
    IsFusion k A ∧ IsBraidedEquivalent k C (DrinfeldCenter A)

end TensorCat
