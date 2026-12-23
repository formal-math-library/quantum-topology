import Canon.RepresentationTheory.GeometricLanglands.MonoidalAction
import Mathlib.CategoryTheory.Monoidal.Types.Basic
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.CategoryTheory.GradedObject.Monoidal

open CategoryTheory MonoidalCategory MonoidalLeftAction

namespace RT.Witnesses.RepresentationTheory.GeometricLanglands.MonoidalAction

/-- The action of `Type × Type` on `Type` through `σ = 𝟭`,
`(a, v) ⊙ w = (a × v) × w`. -/
@[instance_reducible]
def throughIdAction : MonoidalLeftAction (Type × Type) Type where
  actionObj p w := (p.1 × p.2) × w
  actionHomLeft f w := TypeCat.ofHom fun x ↦ ((f.1 x.1.1, f.2 x.1.2), x.2)
  actionHomRight _ _ _ g := TypeCat.ofHom fun x ↦ (x.1, g x.2)
  actionAssocIso p q w :=
    { hom := TypeCat.ofHom fun x ↦ ((x.1.1.1, x.1.2.1), ((x.1.1.2, x.1.2.2), x.2))
      inv := TypeCat.ofHom fun x ↦ (((x.1.1, x.2.1.1), (x.1.2, x.2.1.2)), x.2.2) }
  actionUnitIso w :=
    { hom := TypeCat.ofHom fun x ↦ x.2
      inv := TypeCat.ofHom fun x ↦ ((PUnit.unit, PUnit.unit), x) }
  actionHom_def _ _ := rfl
  actionHomRight_id _ _ := rfl
  id_actionHomLeft _ _ := rfl
  actionHom_comp _ _ _ _ := rfl
  actionAssocIso_hom_naturality _ _ _ := rfl
  actionUnitIso_hom_naturality _ := rfl
  whiskerLeft_actionHomLeft := by intros; rfl
  whiskerRight_actionHomLeft := by intros; rfl
  associator_actionHom _ _ _ _ := rfl
  leftUnitor_actionHom _ _ := rfl
  rightUnitor_actionHom _ _ := rfl

attribute [local instance] throughIdAction

/-- The tautological eigenobject: `Bool` with eigenvalue `σ = 𝟭 Type` for the action of
`Type × Type` on `Type` through `σ`, with `γ_a : (a × 1) × Bool ≅ (1 × a) × Bool` the swap. -/
def tautologicalEigenobject : Eigenobject (𝟭 Type) (W := Type) Bool where
  iso a :=
    { hom := TypeCat.ofHom fun x : (a × PUnit) × Bool ↦ ((x.1.2, x.1.1), x.2)
      inv := TypeCat.ofHom fun x : (PUnit × a) × Bool ↦ ((x.1.2, x.1.1), x.2) }
  naturality _ := rfl
  coherence _ _ := rfl

section HarishChandra

/-- `𝔾_m`-equivariant `Sym(ǧ) = ℚ[x]`-modules, i.e. ℤ-graded `ℚ[x]`-modules with `x` in
degree `0` (`𝔾_m` is abelian, so its adjoint action on `ǧ = ℚ` is trivial). Its monoidal
structure is Mathlib's graded tensor product, `(M ⊗ N)ₙ = ⨁_{i + j = n} Mᵢ ⊗_{ℚ[x]} Nⱼ`. -/
abbrev GmGradedModule : Type 1 := GradedObject ℤ (ModuleCat.{0} (Polynomial ℚ))

/-- The Harish-Chandra transfer for `Ǧ = 𝔾_m` at `ℏ = 0`, `U = Sym(ǧ) = ℚ[x]`. A Harish-Chandra
`Sym(ǧ)`-bimodule at `ℏ = 0` has equal left and right actions of `ǧ` (`x m - m x = ℏ · dρ(x) m`)
and a `𝔾_m`-action, so it is a ℤ-graded `ℚ[x]`-module, with the bimodule tensor product
`⊗_{ℚ[x]}` graded by `i + j`. `E` is the `𝔾_m`-equivariant `ℚ[x]`-modules, also ℤ-graded
`ℚ[x]`-modules. The identification is the identity (the source's ⸤nothing but⸥), and both
forgetful functors take the direct sum of the graded pieces. -/
noncomputable def harishChandraTransfer_Gm :
    HarishChandraTransfer.{0} (Polynomial ℚ) GmGradedModule GmGradedModule where
  equiv := CategoryTheory.Equivalence.refl
  forgetRight := GradedObject.total ℤ (ModuleCat.{0} (Polynomial ℚ))
  forgetEquivariance := GradedObject.total ℤ (ModuleCat.{0} (Polynomial ℚ))
  underlying := Iso.refl _

end HarishChandra

end RT.Witnesses.RepresentationTheory.GeometricLanglands.MonoidalAction
