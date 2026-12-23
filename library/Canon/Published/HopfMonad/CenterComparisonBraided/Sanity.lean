/-
Tests for the comparison of the Drinfeld centre with the modules of the central Hopf monad as a
braided functor.
-/
import Canon.Lemmas.CategoryTheory.CentralMonad.GroupAlgebraExample
import Canon.Published.HopfMonad.CenterComparisonBraided

/-!
# Tests for the braided comparison of the centre with the modules of the central Hopf monad

* The comparison morphisms are identities.
* The modules of two objects of the centre are braided by the half-braiding of the first.
* For the representations of the group of order two the unit object with the generator of the group
  as half-braiding is braided with the regular representation by the generator.
-/

noncomputable section

namespace Published.HopfMonad.CenterComparisonBraidedSanity

open CategoryTheory MonoidalCategory

universe v u

attribute [local instance] isHopfMonad_toMonad Monad.Algebra.monoidalCategory

section General

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C] {Z : Centralizer C}
  (s : Z.Structure)

/-- Property. The functor is strict: its comparison morphisms are identities. -/
theorem centerToModulesBraided_strict :
    letI := modulesBraidedCategory (isRMatrix_rMatrix s)
    letI := centerToModulesBraided s
    (Functor.LaxMonoidal.ε (centerToModules s)).f = 𝟙 (𝟙_ C) ∧
      ∀ M N : Center C, (Functor.LaxMonoidal.μ (centerToModules s) M N).f = 𝟙 (M.1 ⊗ N.1) :=
  ⟨rfl, fun _ _ => rfl⟩

/-- Property. The modules of two objects of the centre are braided by the half-braiding of the
first. -/
theorem braiding_centerToModules (M N : Center C) :
    ((modulesBraidedCategory (isRMatrix_rMatrix s)).braiding ((centerToModules s).obj M)
      ((centerToModules s).obj N)).hom.f = (M.2.β N.1).hom := by
  let := modulesBraidedCategory (isRMatrix_rMatrix s)
  let := centerToModulesBraided s
  have h := congrArg Monad.Algebra.Hom.f (Functor.LaxBraided.braided (F := centerToModules s) M N)
  exact (Category.comp_id _).symm.trans (h.symm.trans (Category.id_comp _))

end General

section GroupAlgebra

open GroupAlgebraExample

attribute [local instance] rigid

/-- Value. The comparison morphism of the unit object, with the generator of the group as
half-braiding, and the regular representation is the identity. -/
theorem μ_signUnit_regularSwap :
    letI := modulesBraidedCategory (isRMatrix_rMatrix sample.centralStructure)
    letI := centerToModulesBraided sample.centralStructure
    (Functor.LaxMonoidal.μ (centerToModules sample.centralStructure) signUnit regularSwap).f =
      𝟙 (𝟙_ R ⊗ regular) :=
  rfl

/-- Value. The modules of these two objects are braided by the generator. -/
theorem braiding_signUnit_regularSwap :
    ((modulesBraidedCategory (isRMatrix_rMatrix sample.centralStructure)).braiding
        ((centerToModules sample.centralStructure).obj signUnit)
        ((centerToModules sample.centralStructure).obj regularSwap)).hom.f =
      (λ_ regular).hom ≫ (signIso regular.unmop).mop.hom ≫ (ρ_ regular).inv :=
  braiding_centerToModules _ signUnit regularSwap

end GroupAlgebra

end Published.HopfMonad.CenterComparisonBraidedSanity

end
