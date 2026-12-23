import Mathlib.Algebra.Field.Defs
import Mathlib.CategoryTheory.Linear.Basic

/-!
# The scalar of an endomorphism

In a `k`-linear category, an endomorphism `f` of an object `X` whose endomorphism ring is the
ground field (the unit object of a tensor category, a simple object of a fusion category over
an algebraically closed field) is a scalar multiple `a • 𝟙 X` of the identity for exactly one
`a : k`.  `TensorCat.endScalar k f` is that `a`.
-/

universe w v u

namespace TensorCat

open CategoryTheory

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]

open Classical in
/-- The scalar by which an endomorphism `f : X ⟶ X` acts: the unique `a : k` with
`a • 𝟙 X = f`.  When there is no such `a`, or more than one (which happens only for a zero
object), the value is `0`. -/
noncomputable def endScalar {X : C} (f : X ⟶ X) : k :=
  if h : ∃! a : k, a • 𝟙 X = f then h.choose else 0

end TensorCat
