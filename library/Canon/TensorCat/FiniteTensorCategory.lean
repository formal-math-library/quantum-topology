/-
Finite tensor categories over a field.
-/
import Canon.TensorCat.Basic

/-!
# Finite tensor categories

`TensorCat.IsFiniteTensorCategory k C` says that a `k`-linear monoidal category `C` is a
finite tensor category: a rigid monoidal linear category with bilinear tensor product whose
underlying linear category is a finite abelian category. The endomorphisms of the unit object
are not required to be the scalars, so that the multifusion categories are the semisimple
finite tensor categories.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory

universe w v u

/-- A finite tensor category over `k` is a `k`-linear monoidal category that is a multitensor
category, that is, locally finite abelian and rigid (every object has a right and a left dual)
with a tensor product that is `k`-linear in each variable on morphisms, and whose underlying
linear category is a finite abelian category, that is, it has moreover enough projectives and
finitely many simple objects up to isomorphism.

Convention: nothing is asked of the endomorphisms of the unit object, as in the source.

See more: dsps-dualizable-tensor-categories p.10
See more: douglas-reutter-fusion-2-categories-4-manifolds p.4
See more: dsps-dualizable-tensor-categories p.11
See more: dsps-dualizable-tensor-categories p.10 -/
def IsFiniteTensorCategory (k : Type w) [Field k] (C : Type u) [Category.{v} C]
    [Preadditive C] [Linear k C] [MonoidalCategory C] : Prop :=
  IsMultitensor k C ∧ IsFiniteAbelian k C

end TensorCat
