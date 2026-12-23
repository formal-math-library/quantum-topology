import Canon.TensorCat.GCentre.Construction
import Canon.TensorCat.ModularGraded
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# The centre of a spherical fusion graded category is modular

* `TensorCat.gCentre_isGModular`.
-/

universe w w' v u

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory FurtherTheory

/-- The `G`-centre of an additive spherical `G`-fusion category over an algebraically closed
field whose neutral component has non-zero dimension is `G`-modular: with the duals and pivotal
structure for which the forgetful functor is pivotal, and with the canonical crossing and
`G`-braiding constructed by Turaev and Virelizier, it is an additive spherical `G`-modular
category. The twist is the one that the braiding and the pivotal structure determine.

First proved or stated (we believe): Turaev, Virelizier (2013), On the graded center of graded categories.
See more: turaev-virelizier-3-dimensional-homotopy p.9
Catalogue: qt-thm-w-the-g-centre-of-a-spherical-g-fusion-category-is -/
theorem gCentre_isGModular {k : Type w} [Field k] [IsAlgClosed k] {G : Type w'} [Group G]
    {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C] [PivotalCategoryB C]
    [IsSpherical C] [HasFiniteBiproducts C] (γ : Grading G C) (hγ : IsFusionGraded k γ)
    (hdim : ∀ (n : ℕ) (I : Fin n → C), γ.IsRepresentativeSimples k 1 I →
      ∑ i, (PivotalCategoryB.dim (I i) ≫ PivotalCategoryB.dim (I i)) ≠ 0) :
    ∃ (S : BraidedGCrossed k G γ.GCentre) (_ : RightRigidCategory γ.GCentre)
      (_ : PivotalCategoryB γ.GCentre),
      IsPivotalFunctor (Grading.GCentre.forget γ) ∧ DefectTQFT.IsGCentreConstruction γ S ∧
        HasFiniteBiproducts γ.GCentre ∧ IsSpherical γ.GCentre ∧ IsModularGraded S :=
  sorry

end TensorCat
