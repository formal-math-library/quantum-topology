import Canon.CobordismLow.DimensionOne
import Canon.CobordismLurie.AnyUniverse
import Canon.Lemmas.CategoryTheory.MonoidalDual
import Canon.PrTensor.Presentation.Proofs.Model4.Small.Descend.Cells
import Canon.StandardForms.AnySize.Proofs.BraidedFamily

/-!
# Dualizable objects along maps between targets of two universes

Natural families of maps between the values of two symmetric monoidal Segal spaces, perhaps of two
universes, keep dualizable objects if they commute with `Γ`.  So the dualizable objects of the lift
of a small symmetric monoidal Segal space are the lifts of its dualizable objects.

## Main definitions

* `StandardForms.AnySize.upFamily A k`, `StandardForms.AnySize.downFamily A k`: between the values
  of a small `Γ`-object and those of its lift.

## Main results

* `StandardForms.AnySize.isDualizable_family`
* `StandardForms.AnySize.isDualizable_liftGamma`
-/

universe w a b

open CategoryTheory HigherCat
open BraidedDualizability.BrTensModel.Small
open CobordismLow (IsDualizable)
open CobordismLurie (liftGamma)

noncomputable section

namespace StandardForms.AnySize

section Lift

variable {n : ℕ} (A : SegalGamma ⥤ NUpleSimplicialSpace.{0} n) (k : SegalGamma)

/-- The values of a small `Γ`-object, lifted to a larger universe. -/
def upFamily : UTrans (A.obj k) ((liftGamma.{w} A).obj k) where
  app _ := { app := fun _ => ULift.up, naturality := fun _ _ => rfl }
  natural _ _ _ := rfl

/-- The lifted values of a small `Γ`-object, back in the small universe. -/
def downFamily : UTrans ((liftGamma.{w} A).obj k) (A.obj k) where
  app _ := { app := fun _ => ULift.down, naturality := fun _ _ => rfl }
  natural _ _ _ := rfl

end Lift

/-- **Dualizable objects along families**: families between the values of symmetric monoidal Segal
spaces which commute with `Γ` keep dualizable objects. -/
theorem isDualizable_family {A : SegalGamma ⥤ NUpleSimplicialSpace.{a} 1}
    {A' : SegalGamma ⥤ NUpleSimplicialSpace.{b} 1} (hA : IsSymmetricMonoidal A)
    (hA' : IsSymmetricMonoidal A') (T : ∀ k : SegalGamma, UTrans (A.obj k) (A'.obj k))
    (hT : ∀ {k l : SegalGamma} (f : k ⟶ l), (T k).Commutes (T l) (A.map f) (A'.map f))
    {x : (A.obj (1 : ℕ)).Obj} (h : IsDualizable hA x) : IsDualizable hA' ((T (1 : ℕ)).obj x) := by
  obtain ⟨b⟩ := @nonempty_braided_of_commute 0 0 A A' (hoSymmMonoidal hA).1 (hoSymmMonoidal hA).2
    (hoSymmMonoidal_nonempty_comparisons hA) (fun k => hA.isEquivalence_hoSegalFunctor k)
    (hoSymmMonoidal hA').1 (hoSymmMonoidal hA').2 (hoSymmMonoidal_nonempty_comparisons hA')
    (fun k => (T k).hoFunctor) fun f => UTrans.Commutes.hoFunctor (hT f)
  obtain ⟨d⟩ := h
  exact ⟨@HasRightDual.mk _ _ (hoSymmMonoidal hA').1 _ _ (@Functor.Monoidal.mapExactPairing _ _
    (hoSymmMonoidal hA).1 _ _ (hoSymmMonoidal hA').1 (T (1 : ℕ)).hoFunctor b.toMonoidal
    (hoCat.mk x) d.rightDual d.exact)⟩

/-- **Dualizable objects of lifts**: the dualizable objects of the lift of a small symmetric
monoidal Segal space are the lifts of its dualizable objects. -/
theorem isDualizable_liftGamma {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 1}
    (hA : IsSymmetricMonoidal A) (hA' : IsSymmetricMonoidal (liftGamma.{w} A))
    (z : ((liftGamma.{w} A).obj (1 : ℕ)).Obj) : IsDualizable hA' z ↔ IsDualizable hA z.down where
  mp := isDualizable_family hA' hA (downFamily A) fun _ _ _ _ => rfl
  mpr := isDualizable_family (x := z.down) hA hA' (upFamily A) fun _ _ _ _ => rfl

end StandardForms.AnySize
