/-
Identity 1-morphisms of a dicategory object.
-/
import Canon.StatementNotions.Dicategory.Whiskers

/-!
# Identity 1-morphisms in a dicategory object

The identity 1-morphisms of a dicategory object and the 2-morphisms that absorb them, between
cells with given ends.

## Main definitions

* `StatementNotions.HomBicategory.idOne`: the identity 1-morphism of a 0-cell.
* `StatementNotions.HomBicategory.leftOne`, `StatementNotions.HomBicategory.rightOne`: an identity on
  the left or right of a 1-morphism is absorbed.
-/

universe u v

noncomputable section

open CategoryTheory FieldTheoryResults FieldTheoryResults.ConcreteTwoCategory FieldTheoryResults.Dicategory

namespace StatementNotions.HomBicategory

variable {K : ConcreteTwoCategory.{u, v}} {C : Dicategory K} {a b : C.C₀.carrier}

variable (C) in
/-- The identity 1-morphism of a 0-cell. -/
def idOne (a : C.C₀.carrier) : HomBicategory C a a :=
  ⟨C.idCell₁ a, C.src₀_idCell₁ a, C.tgt₀_idCell₁ a⟩

/-- An identity on the left of a 1-morphism is absorbed. -/
def leftOne (D : HomBicategory C a b) : hcomp (idOne C a) D ⟶ D :=
  ⟨C.leftIdCell D.1, by
    obtain ⟨D, rfl, rfl⟩ := D
    exact C.src₁_leftIdCell D, C.tgt₁_leftIdCell _⟩

/-- An identity on the right of a 1-morphism is absorbed. -/
def rightOne (D : HomBicategory C a b) : hcomp D (idOne C b) ⟶ D :=
  ⟨C.rightIdCell D.1, by
    obtain ⟨D, rfl, rfl⟩ := D
    exact C.src₁_rightIdCell D, C.tgt₁_rightIdCell _⟩

end StatementNotions.HomBicategory
