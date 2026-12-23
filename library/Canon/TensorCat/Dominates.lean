/-
Families of objects that dominate a linear category.
-/
import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.LinearAlgebra.Span.Basic

/-!
# Dominating families

* `TensorCat.Dominates k S`: every morphism is a linear combination of morphisms that factor
  through members of the family `S`, the domination axiom of Turaev's modular categories.
-/

universe w v u

namespace TensorCat

open CategoryTheory

/-- A family `S` of objects of a `k`-linear category dominates the category when every morphism
`X ⟶ Y` is a linear combination of composites `X ⟶ S j ⟶ Y`, the index `j` ranging over the
whole family.

Convention: this is asked of every pair of objects; asking it of the identities alone, that is, of every object, is equivalent.

See more: blanchet-hecke-algebras-modular p.12 -/
def Dominates (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
    {J : Type*} (S : J → C) : Prop :=
  ∀ (X Y : C) (f : X ⟶ Y),
    f ∈ Submodule.span k {g : X ⟶ Y | ∃ (j : J) (a : X ⟶ S j) (b : S j ⟶ Y), g = a ≫ b}

end TensorCat
