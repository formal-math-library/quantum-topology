import Canon.CategoryTheory.Monoidal.Action.Indecomposable
import Canon.CategoryTheory.Monoidal.Braided.ReverseCategory
import Canon.TensorCat.Centralizer
import Canon.TensorCat.Condensation
import Canon.TensorCat.Condensable
import Canon.TensorCat.Deligne
import Canon.TensorCat.DrinfeldCenter
import Canon.TensorCat.FullCentre
import Canon.TensorCat.Functor
import Canon.TensorCat.GlobalDim
import Canon.TensorCat.LagrangianAlgebra
import Canon.TensorCat.LocalModule.Braided
import Canon.TensorCat.Modular
import Canon.TensorCat.ModuleCategory
import Canon.TensorCat.ModuleEquivalent
import Canon.TensorCat.ProdBraided
import Canon.TensorCat.RightModule.Monoidal
import Mathlib.Algebra.Category.FGModuleCat.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Gapped boundaries: connected étale and Lagrangian algebras

For a connected étale algebra `A` in a non-degenerate braided fusion category `C`, with `C_A` the
right modules and `C_A^loc` the local ones: the centre of `C_A` is `C ⊠ (C_A^loc)^rev`, and `A`
is Lagrangian exactly when `C_A^loc` is trivial.  In a Drinfeld centre the Lagrangian algebras
are the full centres of the indecomposable module categories.
-/

universe v u u₂

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonObj

variable {k : Type v} [Field k] [IsAlgClosed k] [CharZero k]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C]

/-- **The centre of the wall category of a connected étale algebra.**  Let `A` be a connected
étale algebra in a non-degenerate braided fusion category `C`.  The right modules `C_A`, under
the tensor product over `A`, form a fusion category, so do the local ones, and a monoidal functor
of two variables exhibits the Drinfeld centre of `C_A` as the Deligne product of `C` with the
reverse of `C_A^loc`, braided for the product braiding.

Convention: a central object of the source carries `U ⊗ Z ≅ Z ⊗ U` and braids by the half-braiding of the second factor; `TensorCat.DrinfeldCenter` carries the inverses and braids by the first, so the source's centre is this category with its braiding reversed, the one used.

Catalogue: qt-thm-w-dmno-centre-of-the-wall-category-of-a-connected
First proved or stated (we believe): Böckenhauer, Evans, Kawahigashi (2001), Longo-Rehren subfactors arising from α-induction [subfactors]; Davydov, Müger, Nikshych, Ostrik (2013), The Witt group of non-degenerate braided fusion categories [this generality]. -/
theorem wallCategory_drinfeldCenter_isDeligneProduct [BraidedCategory C] [IsFusion k C]
    (hC : HasTrivialMugerCenter C) (A : C) [MonObj A] [IsCommMonObj A]
    (hA : IsCondensable k A) :
    haveI := IsMultitensor.hasCoequalizers k C
    haveI : ∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X) :=
      IsMultitensor.preservesColimits_tensorLeft k
    haveI : ∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X) :=
      IsMultitensor.preservesColimits_tensorRight k
    IsFusion k (RightMod A) ∧ IsFusion k (LocalMod A) ∧
      (∃ (_ : Preadditive (DrinfeldCenter (RightMod A)))
        (_ : Linear k (DrinfeldCenter (RightMod A))), DrinfeldCenter.IsInherited k (RightMod A)) ∧
      ∀ [Preadditive (DrinfeldCenter (RightMod A))] [Linear k (DrinfeldCenter (RightMod A))],
        DrinfeldCenter.IsInherited k (RightMod A) →
      ∃ (T : C × LocalMod A ⥤ DrinfeldCenter (RightMod A)) (_ : T.Monoidal),
        IsDeligneProduct k T ∧
          @IsProdBraided C _ _ _ (LocalMod A) _ _ (reverseBraidedCategory (LocalMod A))
            (DrinfeldCenter (RightMod A)) _ _
            (reverseBraidedCategory (DrinfeldCenter (RightMod A))) T _ :=
  sorry

/-- **Lagrangian algebras are those with trivial category of local modules.**  Let `A` be a
connected étale algebra in a non-degenerate braided fusion category `C`, and put
`dim A = dim C / dim C_A` with global dimensions in the sense of Etingof–Nikshych–Ostrik, which
is the categorical dimension of `A` for a ribbon structure with trivial twist on `A`.  Then
`(dim A)² = dim C` exactly when the local modules are braided equivalent to the
finite-dimensional vector spaces, and this holds exactly when every local module is a direct sum
of copies of `A`.

Convention: `θ_A = id` is assumed where `dim A` is compared with the categorical dimension: without it the claim, as we formalise it, fails in Lean, since in the toric code with `d(e) = -1` the algebra `1 ⊕ e` has dimension `0`.

Catalogue: qt-thm-w-lagrangian-algebras-are-exactly-those-with-trivi
First proved or stated (we believe): Kirillov, Ostrik (2002); Davydov, Müger, Nikshych, Ostrik (2013), The Witt group of non-degenerate braided fusion categories. -/
theorem lagrangian_iff_localMod_isBraidedEquivalent_fgModuleCat [BraidedCategory C]
    [RightRigidCategory C] [IsFusion k C] (hC : HasTrivialMugerCenter C) (A : C) [MonObj A]
    [IsCommMonObj A] (hA : IsCondensable k A) :
    haveI := IsMultitensor.hasCoequalizers k C
    haveI : ∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X) :=
      IsMultitensor.preservesColimits_tensorLeft k
    haveI : ∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X) :=
      IsMultitensor.preservesColimits_tensorRight k
    IsFusion k (RightMod A) ∧ IsFusion k (LocalMod A) ∧ globalDim k C ≠ 0 ∧
      ∀ [RightRigidCategory (RightMod A)],
        globalDim k (RightMod A) ≠ 0 ∧
        (∀ θ : 𝟭 C ≅ 𝟭 C, IsPremodular k θ → θ.hom.app A = 𝟙 A →
          ribbonScalarDim k θ A = globalDim k C / globalDim k (RightMod A)) ∧
        ((globalDim k C / globalDim k (RightMod A)) ^ 2 = globalDim k C ↔
          IsBraidedEquivalent k (LocalMod A) (FGModuleCat.{v} k)) ∧
        (IsBraidedEquivalent k (LocalMod A) (FGModuleCat.{v} k) ↔
          ∀ M : LocalMod A, ∃ (n : ℕ) (b : Bicone fun _ : Fin n => 𝟙_ (LocalMod A)),
            Nonempty b.IsBilimit ∧ Nonempty (M ≅ b.pt)) :=
  sorry

/-- **Lagrangian algebras in a Drinfeld centre classify module categories.**  Let `C` be a
fusion category.  Its Drinfeld centre is a non-degenerate braided fusion category of
Frobenius–Perron dimension `FPdim(C)²`.  Every indecomposable finite semisimple `C`-module
category has a full centre, unique up to isomorphism of algebras, and it is a Lagrangian
algebra.  Two such module categories are equivalent exactly when their full centres are
isomorphic as algebras, and every Lagrangian algebra of the centre is a full centre.

Catalogue: qt-thm-w-lagrangian-algebras-in-the-drinfeld-centre-class
First proved or stated (we believe): Kong, Runkel (2008), Morita classes of algebras in modular tensor categories [modular categories]; Kong, Runkel (2009), Cardy algebras and sewing constraints, I [modular categories]; Davydov, Müger, Nikshych, Ostrik (2013), The Witt group of non-degenerate braided fusion categories [all fusion categories]. -/
theorem fullCentre_classifies_moduleCategories [IsFusion k C] :
    (∃ (_ : Preadditive (DrinfeldCenter C)) (_ : Linear k (DrinfeldCenter C)),
      DrinfeldCenter.IsInherited k C) ∧
    ∀ [Preadditive (DrinfeldCenter C)] [Linear k (DrinfeldCenter C)],
      DrinfeldCenter.IsInherited k C →
    ∃ _ : IsFusion k (DrinfeldCenter C),
      HasTrivialMugerCenter (DrinfeldCenter C) ∧
      FPdimCat k (DrinfeldCenter C) = FPdimCat k C ^ 2 ∧
      (∀ (M : Type u₂) [Category.{v} M] [Preadditive M] [Linear k M] [MonoidalLeftAction C M]
        [IsModuleCategory k C M] [IsFiniteAbelian k M] [IsSemisimple M],
        IsIndecomposableModuleCategory C M →
          (∃ L : Mon (DrinfeldCenter C), IsFullCentre C M L.X) ∧
          (∀ L : Mon (DrinfeldCenter C), IsFullCentre C M L.X → IsLagrangianAlgebra k L.X) ∧
          ∀ L L' : Mon (DrinfeldCenter C), IsFullCentre C M L.X → IsFullCentre C M L'.X →
            Nonempty (L ≅ L')) ∧
      (∀ (M : Type u₂) [Category.{v} M] [Preadditive M] [Linear k M] [MonoidalLeftAction C M]
        [IsModuleCategory k C M] [IsFiniteAbelian k M] [IsSemisimple M]
        (N : Type u₂) [Category.{v} N] [Preadditive N] [Linear k N] [MonoidalLeftAction C N]
        [IsModuleCategory k C N] [IsFiniteAbelian k N] [IsSemisimple N],
        IsIndecomposableModuleCategory C M → IsIndecomposableModuleCategory C N →
          ∀ L L' : Mon (DrinfeldCenter C), IsFullCentre C M L.X → IsFullCentre C N L'.X →
            (Nonempty (L ≅ L') ↔ IsModuleEquivalent k C M N)) ∧
      ∀ L : Mon (DrinfeldCenter C), IsLagrangianAlgebra k L.X →
        ∃ (M : Type max u v) (_ : Category.{v} M) (_ : Preadditive M) (_ : Linear k M)
          (_ : MonoidalLeftAction C M),
          IsModuleCategory k C M ∧ IsFiniteAbelian k M ∧ IsSemisimple M ∧
            IsIndecomposableModuleCategory C M ∧ IsFullCentre C M L.X :=
  sorry

end TensorCat
