import Canon.Algebra.Lie.Extension.Cocycle
import Canon.RepresentationTheory.GeometricLanglands.CriticalLevel.Center
import Mathlib.CategoryTheory.Monoidal.Mod

universe u v w u₁ v₁ u₂ v₂

open scoped TensorProduct

noncomputable section

namespace LieAlgebra

open LieModule.Cohomology

variable (k : Type u) [Field k] (g : Type v) [LieRing g] [LieAlgebra k g]

/-- Evaluation `u ↦ u(0)` (coefficient of `t⁰`) `𝔤((t)) → 𝔤`; on `𝔤[[t]]`, `𝔤[[t]] → 𝔤`.
See more: Frenkel–Gaitsgory, Local geometric Langlands and affine Kac–Moody algebras, eq. (7.5).
See more: Frenkel, Langlands correspondence for loop groups, §9.4.2, unnumbered, prose.
Catalogue: rt-con-induction-functor-g-modules-crit-modules. -/
def FormalLoopAlgebra.evalZero : formalLoopAlgebra k g →ₗ[k] g :=
  TensorProduct.lid k g ∘ₗ (HahnSeries.coeff.linearMap (0 : ℤ)).rTensor g

variable [CharZero k] [FiniteDimensional k g]

/-- The standard 2-cocycle `γ_c` of `L𝔤 = 𝔤((t))` for the critical form `κ_c = -½ Tr(ad · ad)`:
`γ_c(x ⊗ f, y ⊗ h) = Res(h df) κ_c(x, y)`, so `γ_c(J^a_n, J^b_m) = n δ_{n,-m} κ_c(J^a, J^b)`.
See more: Frenkel, Langlands correspondence for loop groups, §5.5.5, p. 152, formula (5.5-5).
Catalogue: rt-con-standard-2-cocycle-affine-kac-moody-central-extension. -/
def criticalCocycle :
    twoCocycle k (formalLoopAlgebra k g) (TrivialLieModule k (formalLoopAlgebra k g) k) :=
  kacMoodyCocycle k g (kacMoodyForm k g)
    (fun x y z ↦ by simp only [kacMoodyForm, LinearMap.smul_apply, neg_smul, LinearMap.neg_apply,
      LieModule.traceForm_lieInvariant k g g x y z, smul_eq_mul, mul_neg, neg_neg])
    ⟨fun x y ↦ by simp only [kacMoodyForm, LinearMap.smul_apply, neg_smul, LinearMap.neg_apply,
      LieModule.traceForm_comm k g g x y, smul_eq_mul]⟩

namespace FormalAffineKacMoody

variable (κ : LinearMap.BilinForm k g) (hκ : κ.lieInvariant g) (hκs : κ.IsSymm)
variable (M : Type w) [AddCommGroup M] [Module (UniversalEnvelopingAlgebra k g) M]
/-- The balancing relations `u ⊗ m - 1 ⊗ u(0)m` (`u ∈ 𝔤[[t]]`) and `c ⊗ m - 1 ⊗ cm`
(`c ∈ k`) in `U_κ(ĝ) ⊗_ℤ M`.
See more: Frenkel–Gaitsgory, Local geometric Langlands and affine Kac–Moody algebras, eq. (7.5).
See more: Frenkel, Langlands correspondence for loop groups, §9.4.2, unnumbered, prose.
Catalogue: rt-con-induction-functor-g-modules-crit-modules. -/
def inductionRelations : Set (Enveloping k g κ hκ hκs ⊗[ℤ] M) :=
  {x | (∃ u ∈ FormalLoopAlgebra.congruence k g 0, ∃ m : M, x = loop k g κ hκ hκs u ⊗ₜ m -
      1 ⊗ₜ (UniversalEnvelopingAlgebra.ι k (FormalLoopAlgebra.evalZero k g u) • m)) ∨
    ∃ (c : k) (m : M), x = algebraMap k (Enveloping k g κ hκ hκs) c ⊗ₜ m -
      1 ⊗ₜ (algebraMap k (UniversalEnvelopingAlgebra k g) c • m)}

/-- `Ind M = U_κ(ĝ) ⊗_{U(𝔤[[t]] ⊕ k1)} M`, `𝔤[[t]]` acting through `𝔤[[t]] → 𝔤`, `1` as `1`.
See more: Frenkel–Gaitsgory, Local geometric Langlands and affine Kac–Moody algebras, eq. (7.5).
See more: Frenkel, Langlands correspondence for loop groups, §9.4.2, unnumbered, prose.
Catalogue: rt-con-induction-functor-g-modules-crit-modules. -/
abbrev Induced : Type _ :=
  (Enveloping k g κ hκ hκs ⊗[ℤ] M) ⧸
    Submodule.span (Enveloping k g κ hκ hκs) (inductionRelations k g κ hκ hκs M)

open CategoryTheory in
/-- The induction functor `𝔤-mod → ĝ_κ-mod`, `M ↦ Ind M`; at `κ = κ_c` it is `criticalInduction`.
See more: Frenkel–Gaitsgory, Local geometric Langlands and affine Kac–Moody algebras, eq. (7.5).
See more: Frenkel, Langlands correspondence for loop groups, §9.4.2, unnumbered, prose.
Catalogue: rt-con-induction-functor-g-modules-crit-modules. -/
def induction : ModuleCat.{w} (UniversalEnvelopingAlgebra k g) ⥤
    ModuleCat.{max u v w} (Enveloping k g κ hκ hκs) where
  obj M := ModuleCat.of _ (Induced k g κ hκ hκs M)
  map {M N} f := ModuleCat.ofHom <| Submodule.mapQ _ _
    (TensorProduct.AlgebraTensorModule.lTensor (Enveloping k g κ hκ hκs)
      (Enveloping k g κ hκ hκs) f.hom.toAddMonoidHom.toIntLinearMap) <|
    Submodule.span_le.mpr <| by
      rintro _ (⟨u, hu, m, rfl⟩ | ⟨c, m, rfl⟩)
      · exact Submodule.subset_span (Or.inl ⟨u, hu, f.hom m, by
          simp only [UniversalEnvelopingAlgebra.ι_apply,
            TensorProduct.AlgebraTensorModule.coe_lTensor, map_sub, LinearMap.lTensor_tmul,
            AddMonoidHom.coe_toIntLinearMap, LinearMap.toAddMonoidHom_coe, map_smul]⟩)
      · exact Submodule.subset_span (Or.inr ⟨c, f.hom m, by
          simp only [TensorProduct.AlgebraTensorModule.coe_lTensor, map_sub, LinearMap.lTensor_tmul,
            AddMonoidHom.coe_toIntLinearMap, LinearMap.toAddMonoidHom_coe, map_smul]⟩)
  map_id M := ModuleCat.hom_ext <| Submodule.linearMap_qext _ <|
    TensorProduct.AlgebraTensorModule.ext fun a m ↦ by
      simp only [ModuleCat.hom_id, ConcreteCategory.hom_ofHom, LinearMap.coe_comp,
        Function.comp_apply, Submodule.mkQ_apply, Submodule.mapQ_apply,
        TensorProduct.AlgebraTensorModule.lTensor_tmul, AddMonoidHom.coe_toIntLinearMap,
        LinearMap.toAddMonoidHom_coe, LinearMap.id_coe, id_eq, LinearMap.id_comp]
  map_comp f f' := ModuleCat.hom_ext <| Submodule.linearMap_qext _ <|
    TensorProduct.AlgebraTensorModule.ext fun a m ↦ by
      simp only [ModuleCat.hom_comp, ConcreteCategory.hom_ofHom, LinearMap.coe_comp,
        Function.comp_apply, Submodule.mkQ_apply, Submodule.mapQ_apply,
        TensorProduct.AlgebraTensorModule.lTensor_tmul, AddMonoidHom.coe_toIntLinearMap,
        LinearMap.toAddMonoidHom_coe]

variable (hV : IsSmooth k g κ hκ hκs (VacuumModule k g κ hκ hκs))
/-- The regular-block condition on a smooth `ĝ_κ`-module `M`: the centre `Z` acts on `M` through
its image `z = Image(Z → End V_κ)` (elements agreeing on `V_κ` agree on `M`).
See more: Gaitsgory et al., Proof of the geometric Langlands conjecture III, §F.1.1.
Catalogue: rt-con-category-mod-crit-g-reg-regular-kac-moody-representations-cr. -/
def IsRegular (M : SmoothModule.{u, v, max u v} k g κ hκ hκs) : Prop :=
  ∀ z₁ z₂ : CompletedCenter k g κ hκ hκs,
    z₁.app ⟨ModuleCat.of _ (VacuumModule k g κ hκ hκs), hV⟩ =
      z₂.app ⟨ModuleCat.of _ (VacuumModule k g κ hκ hκs), hV⟩ → z₁.app M = z₂.app M

/-- The heart `ĝ-mod^♥_{κ,reg}`: smooth modules on which `Z` acts through `z` (`crit,reg` at `κ_c`).
See more: Gaitsgory et al., Proof of the geometric Langlands conjecture III, §F.1.1.
Catalogue: rt-con-category-mod-crit-g-reg-regular-kac-moody-representations-cr. -/
abbrev RegularBlock : Type _ :=
  CategoryTheory.ObjectProperty.FullSubcategory (IsRegular k g κ hκ hκs hV)

end FormalAffineKacMoody

/-- The induction functor from `𝔤[[t]]`-modules to `ĝ_crit`-modules: a module `M` is induced
from `𝔤[[t]] ⊕ k1` up to `ĝ_crit`.
See more: Frenkel–Gaitsgory, Local geometric Langlands and affine Kac–Moody algebras, eq. (7.5).
See more: Frenkel, Langlands correspondence for loop groups, §9.4.2, unnumbered, prose.
Catalogue: rt-con-induction-functor-g-modules-crit-modules. -/
abbrev criticalInduction :=
  FormalAffineKacMoody.induction.{u, v, w} k g (kacMoodyForm k g)
    (fun x y z ↦ by simp only [kacMoodyForm, LinearMap.smul_apply, neg_smul, LinearMap.neg_apply,
      LieModule.traceForm_lieInvariant k g g x y z, smul_eq_mul, mul_neg, neg_neg])
    ⟨fun x y ↦ by simp only [kacMoodyForm, LinearMap.smul_apply, neg_smul, LinearMap.neg_apply,
      LieModule.traceForm_comm k g g x y, smul_eq_mul]⟩

/-- The heart `ĝ-mod^♥_{crit,reg}`: smooth critical-level modules on which the centre acts
through `z = Image(Z → End V_crit)`, given that `V_crit` is smooth (`hV`).
See more: Gaitsgory et al., Proof of the geometric Langlands conjecture III, §F.1.1.
Catalogue: rt-con-category-mod-crit-g-reg-regular-kac-moody-representations-cr. -/
abbrev CriticalRegularBlock (hV : FormalAffineKacMoody.IsSmooth k g (kacMoodyForm k g)
    (fun x y z ↦ by simp only [kacMoodyForm, LinearMap.smul_apply, neg_smul, LinearMap.neg_apply,
      LieModule.traceForm_lieInvariant k g g x y z, smul_eq_mul, mul_neg, neg_neg])
    ⟨fun x y ↦ by simp only [kacMoodyForm, LinearMap.smul_apply, neg_smul, LinearMap.neg_apply,
      LieModule.traceForm_comm k g g x y, smul_eq_mul]⟩ (CriticalVacuumModule k g)) :=
  FormalAffineKacMoody.RegularBlock k g (kacMoodyForm k g) _ _ hV

end LieAlgebra

namespace CategoryTheory

open MonoidalCategory MonoidalLeftAction MonObj
open scoped MonoidalLeftAction

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] (D : Type u₂) [Category.{v₂} D]
  [MonoidalLeftAction C D] (A : C) [MonObj A]

/-- The free `A`-module `A ⊙ X`, action `A ⊙ (A ⊙ X) ≅ (A ⊗ A) ⊙ X → A ⊙ X`.
See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II, §15.1.4, eq. (15.2).
Catalogue: rt-con-category-kl-opglob-crit-z-functor-id. -/
@[instance_reducible]
def Mod.freeModObj (X : D) : ModObj A (A ⊙ₗ X) where
  smul := (αₗ A A X).inv ≫ μ ⊵ₗ X
  one_smul := by
    have h := whiskerRight_actionHomLeft A η[A] X
    calc η ⊵ₗ (A ⊙ₗ X) ≫ (αₗ A A X).inv ≫ μ ⊵ₗ X
        = (αₗ (𝟙_ C) A X).inv ≫ (η ▷ A) ⊵ₗ X ≫ μ ⊵ₗ X := by
          rw [h]
          simp only [actionHomLeft_action, Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id,
            Category.comp_id]
      _ = _ := by
          rw [← comp_actionHomLeft, MonObj.one_mul, leftUnitor_actionHom]
          simp only [Iso.inv_hom_id_assoc]
  mul_smul := by
    have h1 := whiskerRight_actionHomLeft A μ[A] X
    have h2 := whiskerLeft_actionHomLeft A μ[A] X
    have h3 := associator_actionHom A A A X
    have h4 : (α_ A A A).hom ⊵ₗ X ≫ (αₗ A (A ⊗ A) X).hom =
        (αₗ (A ⊗ A) A X).hom ≫ (αₗ A A (A ⊙ₗ X)).hom ≫ A ⊴ₗ (αₗ A A X).inv := by
      rw [← reassoc_of% h3]; simp only [actionHomRight_hom_inv, Category.comp_id]
    calc μ ⊵ₗ (A ⊙ₗ X) ≫ (αₗ A A X).inv ≫ μ ⊵ₗ X
        = (αₗ (A ⊗ A) A X).inv ≫ (μ ▷ A ≫ μ) ⊵ₗ X := by
          rw [comp_actionHomLeft, h1]
          simp only [actionHomLeft_action, Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id,
            Category.comp_id]
      _ = (αₗ (A ⊗ A) A X).inv ≫ (α_ A A A).hom ⊵ₗ X ≫ (A ◁ μ) ⊵ₗ X ≫ μ ⊵ₗ X := by
          rw [MonObj.mul_assoc, comp_actionHomLeft, comp_actionHomLeft]
      _ = _ := by
          rw [h2]; simp only [Category.assoc, actionHomRight_comp]; rw [reassoc_of% h4]
          simp only [Iso.inv_hom_id_assoc]

attribute [local instance] Mod.freeModObj

/-- The category obtained from `KL(G)_crit` by tensoring over `QCoh(Op^mf)` with
`QCoh(Op^{mf,glob})`, modelled as the `A`-modules in `D = KL(G)_crit` for
`A = O(Op^{mf,glob})` (an algebra in `QCoh(Op^mf)`).
See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II, §15.1.4, eq. (15.2).
Catalogue: rt-con-category-kl-opglob-crit-z-functor-id. -/
abbrev KLOpGlob : Type _ := Mod D A

/-- The functor from `D = KL(G)_crit` to `A`-modules in `D` sending `X` to the free module
`X ↦ O(Op^{mf,glob}) ⊙ X`.
See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II, §15.1.4, eq. (15.2).
Catalogue: rt-con-category-kl-opglob-crit-z-functor-id. -/
def KLOpGlob.toOpGlob : D ⥤ Mod D A where
  obj X := ⟨A ⊙ₗ X⟩
  map {X Y} f := { hom := A ⊴ₗ f, isModHom := ⟨by
    change ((αₗ A A X).inv ≫ μ ⊵ₗ X) ≫ A ⊴ₗ f = A ⊴ₗ A ⊴ₗ f ≫ (αₗ A A Y).inv ≫ μ ⊵ₗ Y
    rw [Category.assoc, ← action_exchange, tensor_actionHomRight]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]⟩ }

/-- `KL(G)^{Op^loc}_crit = KL(G)_crit ⊗_{QCoh(Op^mf)} QCoh(Op^{mf,reg})`, modelled as the
`A`-modules in `D = KL(G)_crit` for `A = O(Op^{mf,reg})`.
See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II, §15.2.6, eq. (15.6).
Catalogue: rt-con-category-kl-oploc-crit-functor-id. -/
abbrev KLOpLoc : Type _ := Mod D A

/-- `Id ⊗ (pr_{Op,small})^* : KL(G)_crit → KL(G)^{Op^loc}_crit`, `X ↦ O(Op^{mf,reg}) ⊙ X`.
See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II, §15.2.6, eq. (15.6).
Catalogue: rt-con-category-kl-oploc-crit-functor-id. -/
abbrev KLOpLoc.toOpLoc : D ⥤ Mod D A := KLOpGlob.toOpGlob D A

/-- `KL(G)^reg_crit = Funct_{QCoh(Op^mf)}(QCoh(Op^reg), KL(G)_crit)`, modelled (Eilenberg–Watts:
`F ↦ F(O_{Op^reg})`) as the `A`-modules in `D = KL(G)_crit` for `A = O(Op^reg)`.
See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II, Remark 15.5.11.
Catalogue: rt-def-regular-oper-variant-kl-reg-crit-z-kac-moody-category. -/
abbrev KLReg : Type _ := Mod D A

end CategoryTheory
