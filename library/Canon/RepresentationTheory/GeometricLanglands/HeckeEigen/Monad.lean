import Canon.RepresentationTheory.GeometricLanglands.HeckeEigen.SpectralProjector
import Mathlib.CategoryTheory.Monad.EquivMon
import Mathlib.CategoryTheory.Monoidal.Action.End
import Mathlib.CategoryTheory.Monoidal.CommMon_
import Mathlib.CategoryTheory.Monoidal.Opposite.Mon
import Mathlib.CategoryTheory.Yoneda

noncomputable section

open CategoryTheory MonoidalCategory MonoidalLeftAction MonObj

namespace CategoryTheory

namespace Mon

variable {C : Type*} [Category C] [MonoidalCategory C] (D : Type*) [Category D]
  [MonoidalLeftAction C D]

attribute [local instance] endofunctorMonoidalCategory

/-- The monad `n ↦ A ⊙ₗ n` of a monoid object `A` acting on `D`. Its unit is
`n ≅ 𝟙 ⊙ₗ n → A ⊙ₗ n` (`η[A] ⊵ₗ n`) and its multiplication is
`A ⊙ₗ A ⊙ₗ n ≅ (A ⊗ A) ⊙ₗ n → A ⊙ₗ n` (`μ[A] ⊵ₗ n`). For `A = R_{Z,F}` acting on
`M ⊗ QCoh(Z)`, this is the monad that governs Hecke eigen-objects. It is Mathlib's composite:
the monoidal functor `curriedActionMop C D` carries `A` to a monoid of `(D ⥤ D)ᴹᵒᵖ`
(`Functor.mapMon`), `MonObj.mopEquiv` brings it back to a monoid of `D ⥤ D`, and
`Monad.ofMon` makes it a monad.
See more: agkrrv-restricted-variation, §13.1.6.
Catalogue: rt-con-object-r-z-f-monad-governing-hecke-eigen-objects. -/
def actionMonad (A : Mon C) : Monad D :=
  Monad.ofMon ((MonObj.mopEquiv (D ⥤ D)).inverse.obj ((curriedActionMop C D).mapMon.obj A))

end Mon

namespace HeckeEigen

section Algebra

variable {E' E : Type*} [Category E'] [MonoidalCategory E'] [BraidedCategory E'] [Category E]
  [MonoidalCategory E] [BraidedCategory E]

/-- The commutative algebra `R_{Z,F} := (Id ⊗ F̃)(R_{C,Ran}) ∈ C_Ran ⊗ QCoh(Z)`: the image of the
commutative algebra `R_{C,Ran} ∈ C_Ran ⊗ Rep(Ǧ)_Ran` under the lax braided functor
`Φ = Id ⊗ F̃`, with multiplication `Φ R ⊗ Φ R → Φ (R ⊗ R) → Φ R` and unit `𝟙 → Φ 𝟙 → Φ R`.
For the source's `R_{C,Ran}` (AGKRRV §11.5.2), with `C_Ran ⊗ QCoh(Z)` acting factorwise on
`M ⊗ QCoh(Z)` (`C_Ran` on `M`, `QCoh(Z)` on itself), its action monad (`Mon.actionMonad` of
`(eigenAlgebra Φ R).toMon`) is the monad of `ind_{Hecke,Z} ⊣ oblv_{Hecke,Z}`.
See more: agkrrv-restricted-variation, §13.1.6.
Catalogue: rt-con-object-r-z-f-monad-governing-hecke-eigen-objects. -/
def eigenAlgebra (Φ : E' ⥤ E) [Φ.LaxBraided] (R : CommMon E') : CommMon E :=
  Φ.mapCommMon.obj R

end Algebra

variable {C : Type*} [Category C] [MonoidalCategory C] {N : Type*} [Category N]
  [MonoidalLeftAction C N] [MonoidalRightAction C N]

open MonoidalRightAction in
/-- `ind_{Hecke,Z} : M ⊗ QCoh(Z) → Hecke(Z, M)`, the free Hecke eigen-object functor: the left
adjoint of the forgetful functor `oblv_{Hecke,Z} = HeckeEigen.oblv β`, so that
`Hom(ind_{Hecke,Z} n, m) ≃ Hom(n, oblv_{Hecke,Z} m)`; the adjunction
`ind_{Hecke,Z} ⊣ oblv_{Hecke,Z}` is `Adjunction.ofIsRightAdjoint (HeckeEigen.oblv β)`.
See more: agkrrv-restricted-variation, §13.1.5, formulas (13.5)-(13.6).
Catalogue: rt-con-induction-forgetful-adjunction-hecke-eigen-objects. -/
def ind (β : ∀ (V : C) (n : N) (W : C), (V ⊙ₗ n) ⊙ᵣ W ≅ V ⊙ₗ n ⊙ᵣ W)
    [(oblv β).IsRightAdjoint] : N ⥤ HeckeEigen β :=
  (oblv β).leftAdjoint

end HeckeEigen

namespace MonoidalCategory.MonoidalLeftAction

variable {A : Type*} [Category A] [MonoidalCategory A] {C : Type*} [Category C]
  [MonoidalLeftAction A C]

/-- The internal Hom `Hom_Z(N, Y) ∈ C` of `N ∈ A` (a `Z`-module, `A = Z-mod`) and `Y ∈ C`: the
object representing `X ↦ Hom_C(N ⊙ₗ X, Y)` (`N ⊗_Z X`), i.e.
`Hom_C(X, Hom_Z(N, Y)) ≃ Hom_C(N ⊗_Z X, Y)` naturally in `X`; the bijection is
`Functor.representableBy`. Defined when that functor is representable. It is the value at `Y` of
a right adjoint of `N ⊙ₗ - : C → C`, valued in `C`; it is not the EGNO internal Hom of a module
category, which is valued in the acting category `A`.
See more: frenkel-gaitsgory-local-geometric-langlands, §23.1, unnumbered (p.149).
Catalogue: rt-con-internal-hom-z-z-module-n-y-c. -/
def actionRightAdjointObj (N : A) (Y : C)
    [((actionLeft C N).op ⋙ yoneda.obj Y).IsRepresentable] : C :=
  ((actionLeft C N).op ⋙ yoneda.obj Y).reprX

end MonoidalCategory.MonoidalLeftAction

end CategoryTheory
