import Canon.CategoryTheory.Dagger.Monoidal
import Canon.CategoryTheory.Dagger.Monoidal.Sanity

open CategoryTheory MonoidalCategory CategoryTheory.DaggerMonoidalSanity

namespace QT.Witnesses.CategoryTheory.Dagger.Monoidal

universe u

attribute [local instance] hilbertSpaceCatDagger

/-- `Hil` with the Hermitian adjoint and its symmetry is dagger symmetric monoidal: the braiding
is the isometric isomorphism extending `TensorProduct.commIsometry`, hence unitary
(Selinger, Example 7.4). -/
theorem isDaggerSymmetric_hilbertSpaceCat : IsDaggerSymmetric Hil.{u} :=
  haveI : IsDaggerMonoidal Hil.{u} := isDaggerMonoidal_hilbertSpaceCat
  haveI : IsDaggerBraided Hil.{u} :=
    ⟨fun X Y => isUnitary_isoOfLinearIsometryEquiv (Hil.braidingEquiv X Y)⟩
  ⟨⟩

/-- `Hil` with the Hermitian adjoint and its symmetry as braiding is dagger braided monoidal. -/
theorem isDaggerBraided_hilbertSpaceCat : IsDaggerBraided Hil.{u} :=
  isDaggerSymmetric_hilbertSpaceCat.toIsDaggerBraided

/-- The identity twist on a symmetric monoidal category is a balanced structure, since
`β_{Y,X} ∘ β_{X,Y} = 𝟙`. -/
abbrev balancedOfSymmetric (C : Type*) [Category C] [MonoidalCategory C]
    [SymmetricCategory C] : BalancedCategory C where
  twist X := Iso.refl X
  twist_naturality f := by simp
  twist_tensor X Y := by simp

/-- `Hil` balanced by the identity twist. -/
noncomputable instance hilbertSpaceCatBalanced : BalancedCategory Hil.{u} :=
  balancedOfSymmetric Hil.{u}

/-- `Hil` with the Hermitian adjoint, its symmetry and the identity twist is dagger balanced
monoidal. -/
theorem isDaggerBalanced_hilbertSpaceCat : IsDaggerBalanced Hil.{u} :=
  { isDaggerBraided_hilbertSpaceCat with
    isUnitary_twist := fun X => by
      change IsUnitary (𝟙 X)
      exact ⟨by rw [DaggerCategory.dagger_id, Category.id_comp],
        by rw [DaggerCategory.dagger_id, Category.id_comp]⟩ }

/-- `Hil` with the Hermitian adjoint is dagger spacial monoidal, being dagger braided. -/
theorem isDaggerSpacial_hilbertSpaceCat : IsDaggerSpacial Hil.{u} :=
  haveI := isDaggerBraided_hilbertSpaceCat.{u}
  isDaggerSpacial_of_isDaggerBraided

end QT.Witnesses.CategoryTheory.Dagger.Monoidal

