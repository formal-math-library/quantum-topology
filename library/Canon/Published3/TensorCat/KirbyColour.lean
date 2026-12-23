/-
The Kirby colour of a spherical fusion category.
-/
import Canon.Lemmas.TensorCat.SimpleClass
import Canon.TensorCat.SphericalFusion

/-!
# The Kirby colour

The Kirby colour of a spherical fusion category is the formal sum of its simple objects, each with
its dimension as coefficient.  It is an element of the fusion algebra, which has the isomorphism
classes of simple objects as a basis.

## Main definitions

* `Published3.kirbyColour k C`: the Kirby colour of `C`.
-/

universe w v u

open CategoryTheory MonoidalCategory TensorCat

namespace Published3

/-- The **Kirby colour** `Ω_C = ∑ (dim X) X` of a spherical fusion category `C` over the field `k`:
the formal sum of the simple objects `X`, one from each isomorphism class, with their dimensions as
coefficients.

See more: barenz-barrett-dichromatic-state-sum p.14
Convention: an element of the fusion algebra is written in the basis of the classes of simple objects. -/
noncomputable def kirbyColour (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Preadditive C]
    [Linear k C] [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C]
    [IsSphericalFusion k C] : SimpleClass C →₀ k :=
  have : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  have := Fintype.ofFinite (SimpleClass C)
  ∑ X : SimpleClass C, Finsupp.single X (PivotalCategoryB.scalarDim k X.out)

end Published3
