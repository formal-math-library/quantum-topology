/-
Domain walls between Reshetikhin–Turaev theories: statement.
-/
import Canon.CategoryTheory.Monoidal.Action.Indecomposable
import Canon.DefectTQFT.AlgebraBicategory
import Canon.DefectTQFT.Bicategory.Equivalence
import Canon.DefectTQFT.Bicategory.Restriction
import Canon.DefectTQFT.ComponentInclusion
import Canon.DefectTQFT.ModuleCategory.Bicategory
import Canon.DefectTQFT.Orbifold.CommutativeDatum
import Canon.DefectTQFT.Orbifold.ReshetikhinTuraev
import Canon.DefectTQFT.RightModulePseudofunctor
import Canon.DefectTQFT.Walls.IndecomposableWall
import Canon.DefectTQFT.Walls.LabelAlgebra
import Canon.DefectTQFT.Walls.SphereStates
import Canon.DefectTQFT.Walls.WittEquivalence
import Canon.TensorCat.ComponentPivotal
import Canon.TensorCat.IndecomposableMultifusion
import Canon.TensorCat.LinearRibbonCat
import Canon.TensorCat.ModuleEquivalent
import Canon.TensorCat.RightModule.LeftAction
import Canon.TensorCat.SurfaceDefects.BimodulesOverPairPivotal
import Canon.TensorCat.SurfaceDefects.DomainWalls
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Domain walls between Reshetikhin–Turaev theories

For haploid commutative Δ-separable symmetric Frobenius algebras `A`, `B` of a modular category
`E`, the domain walls between the theories of the local modules of `A` and of `B` are the module
categories with a module trace over a component of the multifusion category of
`A`–`B`-bimodules.

* `TensorCat.domainWalls_classified`: the statement.
-/

universe u

open CategoryTheory MonoidalCategory Limits Bicategory ComonObj
open DefectTQFT RefinedNotions

namespace TensorCat

/-- **Surface defects between Reshetikhin–Turaev theories and Frobenius algebras.**
Witt equivalent modular categories over `ℂ` are, up to ribbon equivalence, local modules of two
haploid commutative Δ-separable symmetric Frobenius algebras `A`, `B` of one modular fusion
category `E`.  For such algebras:

* the local modules are modular, with the twist of `E`, and `A`–`B`-bimodules form an
  indecomposable multifusion category `M` with pivotal structure from `E`;
* `E` has Reshetikhin–Turaev theories, and in the defect theory that generalised orbifolds make of
  each of them the regions labelled `A` and `B` carry the theories of the local modules, and the
  states of a sphere around a point between two lines on walls, which label this point, are the
  maps between the bimodules of these lines;
* the labels of walls are the Δ-separable symmetric Frobenius algebras of `M`, which are semisimple,
  by an equivalence of bicategories, and two walls are isomorphic in the defect theory, through
  lines between them and points that cancel, exactly if their algebras are Morita equivalent;
* every component `W` of `M` gives a ribbon Witt trivialisation of the local modules;
* right modules and inclusion are equivalences i)–iv) of the bicategories of semisimple, and of
  Δ-separable symmetric Frobenius, algebras and of module categories, commuting on the nose with
  the forgetful maps; iv) keeps product and coproduct and composes unit and counit with the
  projection and the inclusion of `U`; right modules over an algebra of the second kind have the
  left trace of the underlying morphisms as module trace;
* hence walls up to isomorphism correspond one-to-one to finite semisimple `W`-module categories
  that admit a module trace, up to equivalence, nonzero walls to nonzero categories, and
  indecomposable ones to indecomposable ones.

Convention: walls and lines are given by their labels, as the source takes them from defect theory; lines compose by the tensor product over the algebra between; module categories are in `E`'s universe; zero algebras and categories are objects too; a region's theory is the orbifold by the datum of its label.

Catalogue: qt-thm-w-surface-defects-between-reshetikhinturaev-theori
First proved or stated (we believe): Davydov, Müger, Nikshych, Ostrik (2013), The Witt group of non-degenerate braided fusion categories [Witt equivalent categories as local modules; preprint 2010]; Fuchs, Schweigert, Valentino (2012), Bicategories for boundary conditions and for surface defects in 3-d TFT [proposed the description of domain walls]; Koppen, Mulevicius, Runkel, Schweigert (2021), Domain walls between 3d phases of Reshetikhin-Turaev TQFTs [form given here]. -/
theorem domainWalls_classified :
    (∀ C D : LinearRibbonCat.{u, 0} ℂ, IsRibbonWittEquivalent ℂ C.twist D.twist →
      DefectTQFT.AreLocalModulePair ℂ C.twist D.twist) ∧
    ∀ K : LinearRibbonCat.{u, 0} ℂ,
      let E := K.Obj
      let θ : 𝟭 E ≅ 𝟭 E := K.twist
      ∀ (hE : IsModular ℂ θ) (A B : E) [FrobeniusObj A] [FrobeniusObj B] [IsCommMonObj A]
        [IsCommMonObj B] (hA : IsPhaseAlgebra ℂ θ hE.1.2.1 A) (hB : IsPhaseAlgebra ℂ θ hE.1.2.1 B),
      letI : PivotalCategoryB E := twistPivotal θ hE.1.2.1
      let LA := LocalMod A
      let LB := LocalMod B
      ∃ (_ : IsIdempotentComplete E) (_ : HasCoequalizers E)
        (_ : ∀ X : E, PreservesColimits (tensorLeft X))
        (_ : ∀ X : E, PreservesColimits (tensorRight X))
        (_ : RightRigidCategory LA) (_ : RightRigidCategory LB)
        (θA : 𝟭 LA ≅ 𝟭 LA) (θB : 𝟭 LB ≅ 𝟭 LB),
        (((∀ N : LA, (θA.hom.app N).1 = θ.hom.app N.X) ∧
          ∀ N : LB, (θB.hom.app N).1 = θ.hom.app N.X) ∧
        IsModular ℂ θA ∧ IsModular ℂ θB) ∧
        let M := BimodulesOverPair hA.2.comul_mul hB.2.comul_mul
        ∃ (_ : RightRigidCategory M) (p : PivotalCategoryB M) (_ : HasCoequalizers M)
          (_ : ∀ X : M, PreservesColimits (tensorLeft X))
          (_ : ∀ X : M, PreservesColimits (tensorRight X)),
          let AlgM := SymmetricFrobeniusAlgebra M
          let Wall := WallLabel A B
          let alg : Wall → Mon E := fun Φ => .mk (WallLabel.algebra Φ).obj
          let Lab : Wall → AlgM → Prop := fun Φ Ψ =>
            letI := Ψ.frobenius
            WallLabel.algebra Φ = BimodulesOverPair.underlyingAlgebra _ _ Ψ.obj
          ((∃ r : ℂ, Nonempty (RTTheory ℂ θ r)) ∧ ∀ {r : ℂ} (Z : RTTheory ℂ θ r),
            (∃ (s : ℂ) (Z' : RTTheory ℂ θA s)
              (O : OrbifoldRTTheory (commutativeDatum hE.1 A hA.2) Z),
              O.IsMonoidallyIsomorphic Z') ∧
            (∃ (s : ℂ) (Z' : RTTheory ℂ θB s)
              (O : OrbifoldRTTheory (commutativeDatum hE.1 B hB.2) Z),
              O.IsMonoidallyIsomorphic Z') ∧
            ∀ (Φ Φ' : Wall) (X Y : Bimod (alg Φ) (alg Φ')),
              (WallLabel.sphereStates Z X Y : Set (X.X ⟶ Y.X)) = Set.range Bimod.Hom.hom) ∧
          (IsUnderlyingPivotal p ∧
            IsIndecomposableMultifusion ℂ M ∧ ∃ (U : M) (_ : Retract U (𝟙_ M)), Simple U) ∧
          ((∃ v : Pseudofunctor Wall (FrobeniusAlgebraBicat M),
            IsBicategoryEquivalence v ∧ ∀ Φ : Wall, Lab Φ (v.obj Φ)) ∧
          (∀ Ψ : AlgM, ∃ Φ : Wall, Lab Φ Ψ) ∧
          (∀ {r : ℂ} (Z : RTTheory ℂ θ r) (Φ Φ' : Wall) (Ψ Ψ' : AlgM),
            Lab Φ Ψ → Lab Φ' Ψ' →
              (AreIsomorphicWalls Z Φ Φ' ↔
                Nonempty (Bicategory.Equivalence (B := FrobeniusAlgebraBicat M) Ψ Ψ'))) ∧
          ∀ Ψ : AlgM, letI := Ψ.frobenius; IsSemisimple (RightMod Ψ.obj)) ∧
          ∀ {U : M} (R : Retract U (𝟙_ M)) [Simple U],
            let e := R.r ≫ R.i
            let W := (componentSubcategory e e).FullSubcategory
            ∃ (_ : MonoidalPreadditive W) (_ : MonoidalLinear ℂ W) (_ : RigidCategory W)
              (_ : PivotalCategoryB W)
              (_ : ∀ X : W, PreservesColimits (tensorLeft X))
              (_ : ∀ X : W, PreservesColimits (tensorRight X)),
              let AlgW := SymmetricFrobeniusAlgebra W
              let Mods := fun F : AlgW => letI := F.frobenius; RightMod F.obj
              let Tr := TracedModuleCategory.{0, 0, u} ℂ W
              let Cat := fun N : Tr => N.toLinearModuleCat.carrier
              (IsRestrictedPivotal R ∧ DefectTQFT.IsRibbonWittTrivialisation ℂ θA θB W) ∧
              (∀ F : AlgW, ∃ Θ : ModuleTrace ℂ W (Mods F), ∀ (N : Mods F) (f : N ⟶ N),
                  Θ.tr N f • 𝟙 (𝟙_ W) = PivotalCategoryB.leftTrace f.1) ∧
              (∃ (i : Pseudofunctor (SemisimpleAlgebraBicat W)
                    (ModuleCategoryBicat.{0, 0, u} ℂ W))
                  (ii : Pseudofunctor (SemisimpleAlgebraBicat W) (SemisimpleAlgebraBicat M))
                  (iii : Pseudofunctor (FrobeniusAlgebraBicat W)
                    (TracedModuleCategoryBicat.{0, 0, u} ℂ W))
                  (iv : Pseudofunctor (FrobeniusAlgebraBicat W) (FrobeniusAlgebraBicat M)),
                (IsBicategoryEquivalence i ∧ IsBicategoryEquivalence ii ∧
                IsBicategoryEquivalence iii ∧ IsBicategoryEquivalence iv ∧
                IsRestriction i (rightModules (C := W) ℂ) ∧ IsRestriction ii (includedAlgebras R) ∧
                IsRestriction iii (rightModules (C := W) ℂ) ∧
                IsRestriction iv (includedAlgebras R)) ∧
              ((∀ F : AlgW, letI := F.frobenius
                letI : FrobeniusObj (iv.obj F).obj := (iv.obj F).frobenius
                HEq Δ[(iv.obj F).obj] Δ[F.obj].hom ∧ HEq ε[(iv.obj F).obj] (ε[F.obj].hom ≫ R.i)) ∧
              ∀ F F' : AlgW,
                Nonempty (Bicategory.Equivalence (B := FrobeniusAlgebraBicat W) F F') ↔
                  IsModuleEquivalent ℂ W (Mods F) (Mods F')) ∧
              let Fits : Wall → Tr → Prop :=
                fun Φ N => ∃ (Ψ : AlgM) (F : AlgW),
                  Lab Φ Ψ ∧
                  Nonempty (Bicategory.Equivalence (B := FrobeniusAlgebraBicat M) Ψ (iv.obj F)) ∧
                  IsModuleEquivalent ℂ W (Cat N) (Mods F)
              (∀ Φ, ∃ N, Fits Φ N) ∧ (∀ N, ∃ Φ, Fits Φ N) ∧
              ∀ Φ Φ' N N', Fits Φ N → Fits Φ' N' →
                (∀ {r : ℂ} (Z : RTTheory ℂ θ r),
                  AreIsomorphicWalls Z Φ Φ' ↔ IsModuleEquivalent ℂ W (Cat N) (Cat N')) ∧
                (¬ IsZero (alg Φ).X ↔ ∃ m : Cat N, ¬ IsZero m) ∧
                (WallLabel.IsIndecomposable Φ ↔
                  IsIndecomposableModuleCategory W (Cat N))) :=
  sorry

end TensorCat
