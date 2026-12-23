/-
The R-matrix of a monoidal adjunction into a braided category.
-/
import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# The R-matrix of a monoidal adjunction

* `Published.HopfMonad.adjunctionRMatrix`: for a functor `F` to a braided category with a strong
  monoidal right adjoint `U`, the family `X ⊗ Y ⟶ UF(Y) ⊗ UF(X)` that the braiding of `F(X)` and
  `F(Y)` gives.
-/

universe v₁ v₂ u₁ u₂

noncomputable section

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

namespace Published.HopfMonad

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] {D : Type u₂} [Category.{v₂} D]
  [MonoidalCategory D] [BraidedCategory D] {F : C ⥤ D} {U : D ⥤ C}

/-- The *R-matrix* of the monad `UF` of a monoidal adjunction `F ⊣ U` into a braided category: the
family `R_{X,Y} = U₂(F(Y), F(X))⁻¹ U(τ_{F(X),F(Y)}) U₂(F(X), F(Y)) (η_X ⊗ η_Y)` of morphisms
`X ⊗ Y ⟶ UF(Y) ⊗ UF(X)`, for the braiding `τ` and the unit `η` of the adjunction.

See more: bruguieres-virelizier-quantum-double-hopf p.15
Convention: this is the inverse of the source's bijection from R-matrices to braidings, written for a monoidal adjunction; for the modules of a Hopf monad `T` it is `R_{X,Y} = τ_{(TX,μ),(TY,μ)} (η_X ⊗ η_Y)`. -/
def adjunctionRMatrix (adj : F ⊣ U) [U.Monoidal] (X Y : C) :
    X ⊗ Y ⟶ U.obj (F.obj Y) ⊗ U.obj (F.obj X) :=
  (adj.unit.app X ⊗ₘ adj.unit.app Y) ≫ μ U (F.obj X) (F.obj Y) ≫
    U.map (β_ (F.obj X) (F.obj Y)).hom ≫ δ U (F.obj Y) (F.obj X)

end Published.HopfMonad
