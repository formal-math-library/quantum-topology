/-
Tensor categories over a field.
-/
import Canon.TensorCat.Basic

/-!
# Tensor categories

`TensorCat.IsTensorCategory k C` says that a `k`-linear monoidal category `C` is a tensor
category: it is a multitensor category, and the algebra of endomorphisms of its unit object is
isomorphic to `k`. This is the class `TensorCat.IsTensor k C`, which asks that the structure
map `k → End (𝟙_ C)` be a bijection.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory

universe w v u

/-- A tensor category over `k` is a multitensor category over `k`, that is, a locally finite
`k`-linear abelian rigid monoidal category whose tensor product is bilinear on morphisms,
in which the algebra of endomorphisms of the unit object is isomorphic to `k` as a
`k`-algebra.

Convention: the field `k` is arbitrary; the source takes it algebraically closed.

See more: egno-tensor-categories p.82
See more: egno-tensor-categories p.82 -/
def IsTensorCategory (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Preadditive C]
    [Linear k C] [MonoidalCategory C] : Prop :=
  IsMultitensor k C ∧ Nonempty (End (𝟙_ C) ≃ₐ[k] k)

end TensorCat
