/-
2-morphisms of a dicategory object beside identities.
-/
import Canon.StatementNotions.Dicategory.Identities

/-!
# Identities beside a 2-morphism of a dicategory object

An identity 1-morphism beside a 2-morphism of a dicategory object is absorbed before or after it, up
to an isomorphism between 2-morphisms with given ends.

## Main definitions

* `StatementNotions.HomBicategory.idBeside`, `StatementNotions.HomBicategory.besideId`: a 2-morphism
  beside the identity of a 1-morphism is a 2-morphism beside that 1-morphism.
* `StatementNotions.HomBicategory.passLeft`, `StatementNotions.HomBicategory.passRight`: an identity
  1-morphism on the left or right of a 2-morphism passes from its target to its source.
-/

universe u v

noncomputable section

open CategoryTheory Bicategory FieldTheoryResults FieldTheoryResults.ConcreteTwoCategory FieldTheoryResults.Dicategory

namespace StatementNotions.HomBicategory

attribute [local instance] TwoCell.category

variable {K : ConcreteTwoCategory.{u, v}} {C : Dicategory K} {a b c : ZeroCell C}
  {D D' : HomBicategory C a b} {F F' : HomBicategory C b c}

/-- The identity of a 1-morphism on the left of a 2-morphism is that 1-morphism on its left. -/
def idBeside (D : HomBicategory C a b) (k : F ⟶ F') : beside (𝟙 D) k ≅ whiskerL D k :=
  whiskerRightIso (expandR D F) _ ≪≫ λ_ _

/-- The identity of a 1-morphism on the right of a 2-morphism is that 1-morphism on its right. -/
def besideId (h : D ⟶ D') (F : HomBicategory C b c) : beside h (𝟙 F) ≅ whiskerR h F :=
  whiskerLeftIso _ (expandL D' F) ≪≫ ρ_ _

/-- An identity on the left of a 2-morphism is absorbed after it or before it. -/
def passLeft (h : D ⟶ D') : whiskerL (idOne C a) h ≫ leftOne D' ≅ leftOne D ≫ h :=
  TwoCell.isoMk (C.passL h.1)
    (by
      show C.compV (C.whL (C.idCell₁ a) h.1 _) (C.leftIdCell D'.1) _ = _
      simp only [← h.2.2, ← D.2.1, ← h.2.1])
    (by
      show _ = C.compV (C.leftIdCell D.1) h.1 _
      simp only [← h.2.1])
    (C.passL_source _) (C.passL_target _)

/-- An identity on the right of a 2-morphism is absorbed after it or before it. -/
def passRight (h : D ⟶ D') : whiskerR h (idOne C b) ≫ rightOne D' ≅ rightOne D ≫ h :=
  TwoCell.isoMk (C.passR h.1)
    (by
      show C.compV (C.whR h.1 (C.idCell₁ b) (composableR h (idOne C b)))
        (C.rightIdCell D'.1) _ = _
      simp only [← h.2.2, ← D'.2.2])
    (by
      show _ = C.compV (C.rightIdCell D.1) h.1 _
      simp only [← h.2.1])
    (C.passR_source _) (C.passR_target _)

end StatementNotions.HomBicategory
