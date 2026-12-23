import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.StackLaws
import Canon.Other.Proofs.LinkHomology.ClarkMorrisonWalker.Cobordism
import Mathlib.CategoryTheory.Category.Basic

/-!
# The category of dotted disoriented cobordisms

Abstract disoriented surfaces up to homeomorphism relative to the boundary are the morphisms of a
category, with stacking as composition and product surfaces as identities.
-/

namespace Canon.ClarkMorrisonWalker

open DisorientedSurface

namespace DottedDisorientedCobordism

variable {S T U : DisorientedSmoothing}

/-- The composite of two cobordisms: the class of their stack. -/
noncomputable def comp (f : DottedDisorientedCobordism S T) (g : DottedDisorientedCobordism T U) :
    DottedDisorientedCobordism S U :=
  Quotient.map₂ DisorientedSurface.stack (fun _ _ hf _ _ hg => IsHomeomorphic.stack hf hg) f g

/-- Composition is computed on representatives. -/
theorem comp_mk (f : DisorientedSurface S T) (g : DisorientedSurface T U) :
    (mk f).comp (mk g) = mk (f.stack g) :=
  rfl

/-- The Euler characteristic of a cobordism. -/
def eulerChar : DottedDisorientedCobordism S T → ℤ :=
  Quotient.lift DisorientedSurface.eulerChar fun _ _ h => IsHomeomorphic.eulerChar_eq h

/-- No region of the cobordism carries a dot. -/
def IsUndotted : DottedDisorientedCobordism S T → Prop :=
  Quotient.lift DisorientedSurface.IsUndotted fun _ _ h =>
    propext (IsHomeomorphic.isUndotted_iff h)

open CategoryTheory in
/-- Disoriented diagrams and dotted disoriented cobordisms form a category, with stacking as
composition. Linear combinations and relations are imposed on it afterwards. -/
noncomputable instance category : Category.{1} DisorientedSmoothing where
  Hom := DottedDisorientedCobordism
  id S := mk (DisorientedSurface.refl S)
  comp := comp
  id_comp f := Quotient.inductionOn f fun Y => Quotient.sound (isHomeomorphic_refl_stack Y)
  comp_id f := Quotient.inductionOn f fun Y => Quotient.sound (isHomeomorphic_stack_refl Y)
  assoc f g h := Quotient.inductionOn₃ f g h fun X Y Z =>
    Quotient.sound (isHomeomorphic_stack_assoc X Y Z)

end DottedDisorientedCobordism

end Canon.ClarkMorrisonWalker
