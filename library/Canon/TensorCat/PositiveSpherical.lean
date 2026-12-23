import Canon.FieldTheory.MaxCyclotomicReal
import Canon.TensorCat.Pivotal
import Canon.TensorCat.Simples
import Mathlib.Data.Real.Basic

/-!
# Positive spherical structures on fusion categories

A spherical structure on a fusion category over a field `k` has a dimension in `k` for every
object, and these dimensions lie in the subfield `k_cyc^R = maxCyclotomicReal k` of real
cyclotomic numbers.  For a field embedding `ϕ` of `k_cyc^R` into the real numbers, the structure
is `ϕ`-positive when `ϕ` maps the dimension of every simple object to a positive number.

## Main definition

* `TensorCat.IsPositiveSpherical ϕ C`: the pivotal category `C` is a fusion category over `k`,
  its pivotal structure is spherical, and the dimension of every simple object is a member of
  `maxCyclotomicReal k` that `ϕ` maps to a positive number.

The pivotal structure is the instance `PivotalCategoryB C` of `Canon.TensorCat.Pivotal`, with the
dimensions `PivotalCategoryB.scalarDim k X`; the classes of simple objects are those of
`Canon.TensorCat.Simples`, with their chosen representatives `a.out`.  No braiding is involved.
-/

universe w v u

namespace TensorCat

open CategoryTheory MonoidalCategory

/-- The spherical structure of a fusion category `C` over a field `k` is `ϕ`-positive, for a
field embedding `ϕ` of the subfield `k_cyc^R = maxCyclotomicReal k` into the real numbers, when
`ϕ (d(X)) > 0` for every simple object `X`: `C`, with its pivotal structure, is a fusion
category over `k`, the pivotal structure is spherical, and for each isomorphism class of simple
objects the dimension of its chosen representative is a member of `maxCyclotomicReal k` whose
image under `ϕ` is positive.

Convention: `k` is any field, and that `d(X)` lies in `maxCyclotomicReal k` (the source's (6)) is part of the condition. `d(X)` is the scalar of the dimension of the chosen representative of the class; its default `0` never occurs, as `End 𝟙 = k` in a fusion category. No braiding is asked.

The spherical structure is the instance `PivotalCategoryB C`.  The source takes `k`
algebraically closed of characteristic zero, where every spherical structure has its dimensions
in `maxCyclotomicReal k`.

See more: dgno-braided-fusion-i p.11 -/
def IsPositiveSpherical {k : Type w} [Field k] (ϕ : maxCyclotomicReal k →+* ℝ) (C : Type u)
    [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C] [RightRigidCategory C]
    [PivotalCategoryB C] : Prop :=
  IsFusion k C ∧ IsSpherical C ∧
    ∀ a : SimpleClass C, ∃ z : maxCyclotomicReal k,
      (z : k) = PivotalCategoryB.scalarDim k a.out ∧ 0 < ϕ z

end TensorCat
