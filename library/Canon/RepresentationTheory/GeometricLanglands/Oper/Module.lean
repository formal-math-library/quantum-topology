import Canon.CategoryTheory.Monoidal.Module.Category
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Adjunction
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Monoidal
import Mathlib.Algebra.Homology.ShortComplex.ShortExact
import Mathlib.CategoryTheory.Elements
import Mathlib.CategoryTheory.Monoidal.Subcategory
import Mathlib.RingTheory.Flat.Basic

universe u

open CategoryTheory MonoidalCategory MonoidalLeftAction Opposite

namespace PresheafOfModules

variable {C : Type*} [Category* C] {R : Cᵒᵖ ⥤ CommRingCat.{u}}

/-- The base-change comparison `R(b) ⊗_{R(a)} P(a) → P(b)` of a presheaf of modules along
`f : a ⟶ b`: the `R(b)`-linear map adjoint to the transition map `P(f)` (`s ⊗ p ↦ s · P(f) p`).
See more: beilinson-drinfeld-hitchin, §7.11.3.
Catalogue: rt-def-tensor-category-mp-op-modules. -/
noncomputable def baseChangeComparison (P : PresheafOfModules.{u} (R ⋙ forget₂ _ RingCat))
    {a b : Cᵒᵖ} (f : a ⟶ b) :
    (ModuleCat.extendScalars.{u, u, u} ((R ⋙ forget₂ _ RingCat).map f).hom).obj (P.obj a) ⟶
      P.obj b :=
  ((ModuleCat.extendRestrictScalarsAdj.{u, u, u} ((R ⋙ forget₂ _ RingCat).map f).hom).homEquiv
    _ _).symm (P.map f)

variable (R) in
/-- A presheaf of modules is cartesian (quasi-coherent in the sense of test objects) if every
base-change comparison `R(b) ⊗_{R(a)} P(a) → P(b)` is an isomorphism.
See more: beilinson-drinfeld-hitchin, §7.11.3.
Catalogue: rt-def-tensor-category-mp-op-modules. -/
def isCartesian : ObjectProperty (PresheafOfModules.{u} (R ⋙ forget₂ _ RingCat)) :=
  fun P => ∀ ⦃a b : Cᵒᵖ⦄ (f : a ⟶ b), IsIso (P.baseChangeComparison f)

/-- Cartesian presheaves of modules contain the unit `R` (`R(b) ⊗_{R(a)} R(a) ≅ R(b)`) and are
closed under the pointwise tensor product (base change commutes with `⊗`).
See more: beilinson-drinfeld-hitchin, §7.11.3.
Catalogue: rt-def-tensor-category-mp-op-modules. -/
instance isCartesian_isMonoidal : (isCartesian R).IsMonoidal where
  prop_unit a b f := by
    let F := ModuleCat.extendScalars.{u, u, u} ((R ⋙ forget₂ _ RingCat).map f).hom
    have h : Functor.LaxMonoidal.ε F ≫ (𝟙_ _ : PresheafOfModules _).baseChangeComparison f =
        𝟙 _ := by
      refine ModuleCat.hom_ext (LinearMap.ext fun s => ?_)
      change s • ((R ⋙ forget₂ _ RingCat).map f).hom 1 = s
      rw [map_one, smul_eq_mul, mul_one]
    refine ⟨⟨Functor.LaxMonoidal.ε F, (cancel_epi (Functor.LaxMonoidal.ε F)).1 ?_, h⟩⟩
    exact ((reassoc_of% h) (Functor.LaxMonoidal.ε F)).trans
      ((Category.id_comp _).trans (Category.comp_id _).symm)
  prop_tensor P Q hP hQ a b f := by
    have h : (P ⊗ Q).baseChangeComparison f = Functor.OplaxMonoidal.δ (ModuleCat.extendScalars.{u,
        u, u} ((R ⋙ forget₂ _ RingCat).map f).hom) _ _ ≫
        (P.baseChangeComparison f ⊗ₘ Q.baseChangeComparison f) := by
      apply ((ModuleCat.extendRestrictScalarsAdj.{u, u, u} _).homEquiv _ _).injective
      rw [baseChangeComparison, Equiv.apply_symm_apply]
      refine ModuleCat.MonoidalCategory.tensor_ext fun m n => ?_
      change P.map f m ⊗ₜ Q.map f n = ((1 : (R ⋙ forget₂ _ RingCat).obj b) • P.map f m) ⊗ₜ
        ((1 : (R ⋙ forget₂ _ RingCat).obj b) • Q.map f n)
      rw [one_smul, one_smul]
    have := hP f
    have := hQ f
    have e : IsIso (Functor.OplaxMonoidal.δ (ModuleCat.extendScalars.{u, u, u}
        ((R ⋙ forget₂ _ RingCat).map f).hom) (P.obj a) (Q.obj a)) := inferInstance
    rw [h]
    exact IsIso.comp_isIso' e (MonoidalCategory.tensor_isIso _ _)

end PresheafOfModules

namespace AlgebraicGeometry

variable (X : CommRingCat.{u} ⥤ Type u)

/-- The structure ring `O` on the affine test schemes of a space `X`: `Spec R → X`, an element
`(R, x)` of `X`, goes to `R`; a map `(R, x) → (S, X f x)` of elements to `f : R → S`.
See more: beilinson-drinfeld-hitchin, §7.11.3.
Catalogue: rt-def-tensor-category-mp-op-modules. -/
abbrev testRing : (X.Elements)ᵒᵖᵒᵖ ⥤ CommRingCat.{u} := unopUnop _ ⋙ CategoryOfElements.π X

/-- `Mp(X, O)`: the tensor category of `O^p`-modules on the space `X`, i.e. of `O`-modules `P` on
the affine test schemes `Spec R → X` with `P(S) = S ⊗_R P(R)` along every `Spec S → Spec R`
over `X`. Its symmetric monoidal structure is the pointwise `⊗_O`, with unit `O_X`.
See more: beilinson-drinfeld-hitchin, §7.11.3.
Catalogue: rt-def-tensor-category-mp-op-modules. -/
abbrev OpModule : Type _ := (PresheafOfModules.isCartesian (testRing X)).FullSubcategory

variable {X} in
/-- An `O^p`-module is flat if each of its values `P(R, x)` is a flat `R`-module.
See more: beilinson-drinfeld-hitchin, §7.11.3.
Catalogue: rt-def-tensor-category-mp-op-modules. -/
def OpModule.isFlat : ObjectProperty (OpModule X) :=
  fun P => ∀ a, Module.Flat ((testRing X ⋙ forget₂ _ RingCat).obj a) (P.obj.obj a)

/-- `Mp_fl(X, O)`: the full subcategory of flat `O^p`-modules, an exact category in the sense
of Quillen, with the conflations `FlatOpModule.IsConflation`.
See more: beilinson-drinfeld-hitchin, §7.11.3.
Catalogue: rt-def-tensor-category-mp-op-modules. -/
abbrev FlatOpModule : Type _ := (OpModule.isFlat (X := X)).FullSubcategory

variable {X} in
/-- The conflations of the exact category `Mp_fl(X, O)`: the sequences `P' → P → P''` of flat
`O^p`-modules that are short exact at every test scheme, `0 → P'(R, x) → P(R, x) → P''(R, x) → 0`
exact as `R`-modules.
See more: beilinson-drinfeld-hitchin, §7.11.3.
Catalogue: rt-def-tensor-category-mp-op-modules. -/
def FlatOpModule.IsConflation (S : ShortComplex (FlatOpModule X)) : Prop :=
  ∀ e, (S.map ((ObjectProperty.ι _ ⋙ ObjectProperty.ι _) ⋙
    PresheafOfModules.evaluation _ e)).ShortExact

end AlgebraicGeometry

namespace CategoryTheory.ModuleFunctor

open Functor.OplaxLeftLinear

variable (A : Type*) [Category* A] [MonoidalCategory A] {B : Type*} [Category* B]
  [MonoidalCategory B] {M N : Type*} [Category* M] [Category* N] [MonoidalLeftAction A B]
  [MonoidalLeftAction B M] [MonoidalLeftAction A M] [MonoidalLeftAction A N]
  [∀ m : M, (actionRight B m).LeftLinear A]

/-- The 1-categorical shadow of the tautological functor (3.16),
`M → Funct_A(B, N)`, `m ↦ (b ↦ π(b ⊙ m))`, for a `B`-module
`M` whose action is `A`-linear in `b`, naturally in `m` (`hnat`: each `- ⊙ g` is `A`-linear),
and an `A`-linear `π : M → N`;
the `A`-linear structure of `b ↦ π(b ⊙ m)` composes those of `b ↦ b ⊙ m` and of `π`.
See more: glc-ii-kac-moody-fle, §3.5.6, eq. (3.16).
Catalogue: rt-con-tautological-enriched-functor-comparison-map-monodromy-free-. -/
def tautological (π : M ⥤ N) [π.LeftLinear A]
    (hnat : ∀ {m m' : M} (g : m ⟶ m') (a : A) (b : B),
      ((curriedAction B M).flip.map g).app (a ⊙ₗ b) ≫ δₗ (actionRight B m') a b =
        δₗ (actionRight B m) a b ≫ a ⊴ₗ ((curriedAction B M).flip.map g).app b) :
    M ⥤ ModuleFunctor A B N where
  obj m := { toFunctor := actionRight B m ⋙ π }
  map {m m'} g := ⟨Functor.whiskerRight ((curriedAction B M).flip.map g) π, fun a b => by
    change π.map (((curriedAction B M).flip.map g).app (a ⊙ₗ b)) ≫
        π.map (δₗ (actionRight B m') a b) ≫ δₗ π a ((actionRight B m').obj b) =
      (π.map (δₗ (actionRight B m) a b) ≫ δₗ π a ((actionRight B m).obj b)) ≫
        a ⊴ₗ π.map (((curriedAction B M).flip.map g).app b)
    rw [← π.map_comp_assoc, hnat, π.map_comp_assoc, δₗ_naturality_right, Category.assoc]⟩
  map_id m := ModuleFunctor.hom_ext
    (((curriedAction B M).flip ⋙ (Functor.whiskeringRight B M N).obj π).map_id m)
  map_comp f g := ModuleFunctor.hom_ext
    (((curriedAction B M).flip ⋙ (Functor.whiskeringRight B M N).obj π).map_comp f g)

end CategoryTheory.ModuleFunctor
