import Canon.Published2.DeEquivariantization.FreeEquivariantTensor
import Canon.Lemmas.CategoryTheory.DeEquivariantization.RepExample
import Canon.Lemmas.CategoryTheory.DeEquivariantization.Reverse

/-!
# Tests of the tensor functor to the equivariant modules

Without the actions of `G` the tensor structure is the one of the free module functor, and a product
of generating objects is the generating object.  It is computed for the representations of the group
of order two.
-/

namespace Published2.FreeEquivariantTensorSanity

universe v₁ u₁ u

open CategoryTheory MonoidalCategory TensorCat TensorProduct
open FreeModule DeEquivariantization

attribute [local instance] CentralFunctor.tensorCategory CentralFunctor.tensorProjection

variable {k : Type u} [Field k] {G : Type u} [Group G] [Finite G]
  {D : Type u₁} [Category.{v₁} D] [MonoidalCategory D] [IsIdempotentComplete D]
  (T : CentralFunctor (Rep.FinDim k G) D)

/-- Without the actions of `G` the comparison is the one of the free module functor. -/
theorem freeEquivariantMonoidal_μ (X Y : D) :
    letI := freeMonoidal T
    letI := freeEquivariantMonoidal T
    (Functor.LaxMonoidal.μ (freeEquivariant T) X Y).1 =
      Functor.LaxMonoidal.μ (freeLeft T.regularAlgebra.X) X Y :=
  rfl

/-- Without the actions of `G` the unit comparison is the one of the free module functor. -/
theorem freeEquivariantMonoidal_ε :
    letI := freeMonoidal T
    letI := freeEquivariantMonoidal T
    (Functor.LaxMonoidal.ε (freeEquivariant T)).1 =
      Functor.LaxMonoidal.ε (freeLeft T.regularAlgebra.X) :=
  rfl

/-- The product of the generating objects of two free modules is the generating object. -/
theorem freeUnit_μ (X Y : D) :
    letI := freeEquivariantMonoidal T
    (freeUnit T.regularAlgebra.X X ⊗ₘ freeUnit T.regularAlgebra.X Y) ≫
        projection ((freeLeft T.regularAlgebra.X).obj X) Y ≫
          (Functor.LaxMonoidal.μ (freeEquivariant T) X Y).1.hom =
      freeUnit T.regularAlgebra.X (X ⊗ Y) := by
  let _ := freeMonoidal T
  have h : freeUnit T.regularAlgebra.X (X ⊗ Y) ≫
      (Functor.OplaxMonoidal.δ (freeLeft T.regularAlgebra.X) X Y).hom =
        (freeUnit T.regularAlgebra.X X ⊗ₘ freeUnit T.regularAlgebra.X Y) ≫
          projection ((freeLeft T.regularAlgebra.X).obj X) Y :=
    ((adjunction T.regularAlgebra.X).homEquiv (X ⊗ Y) _).apply_symm_apply _
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h).symm.trans
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (congrArg Mod.Hom.hom
      (Functor.Monoidal.δ_μ (freeLeft T.regularAlgebra.X) X Y))).trans (Category.comp_id _))))

/-- In the representations of the group of order two, the unit of the tensor product corresponds to
`1 ⊗ 1` in the free module on the unit object. -/
theorem freeEquivariantMonoidal_ε_apply (c : ℚ) :
    letI := freeEquivariantMonoidal (Rep.FinDim.selfCentral ℚ (Multiplicative (ZMod 2))).reverse
    (Functor.LaxMonoidal.ε (freeEquivariant
      (Rep.FinDim.selfCentral ℚ (Multiplicative (ZMod 2))).reverse)).1.hom.hom.hom
        ((Functor.LaxMonoidal.ε
          (Mod.forget (D := Rep.FinDim ℚ (Multiplicative (ZMod 2))) _)).hom.hom c) =
      (1 : Multiplicative (ZMod 2) → ℚ) ⊗ₜ[ℚ] c := by
  let T := (Rep.FinDim.selfCentral ℚ (Multiplicative (ZMod 2))).reverse
  let _ := freeMonoidal T
  have h : freeUnit T.regularAlgebra.X (𝟙_ _) ≫
      (Functor.OplaxMonoidal.η (freeLeft T.regularAlgebra.X)).hom =
        Functor.LaxMonoidal.ε (Mod.forget (D := Rep.FinDim ℚ (Multiplicative (ZMod 2))) _) :=
    ((adjunction T.regularAlgebra.X).homEquiv (𝟙_ _) _).apply_symm_apply _
  have h1 : Functor.LaxMonoidal.ε (Mod.forget (D := Rep.FinDim ℚ (Multiplicative (ZMod 2))) _) ≫
      (Functor.LaxMonoidal.ε (freeLeft T.regularAlgebra.X)).hom =
        freeUnit T.regularAlgebra.X (𝟙_ _) :=
    (congrArg (· ≫ _) h).symm.trans ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      (congrArg Mod.Hom.hom (Functor.Monoidal.η_ε (freeLeft T.regularAlgebra.X)))).trans
        (Category.comp_id _)))
  exact congrArg (fun φ => φ.hom.hom c) h1

end Published2.FreeEquivariantTensorSanity
