import Canon.CategoryTheory.Monoidal.Fusion.Multiplicity
import Mathlib.Algebra.Category.FGModuleCat.Basic
import Mathlib.Algebra.Category.FGModuleCat.Limits
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.CategoryTheory.Monoidal.Rigid.Braided

open CategoryTheory MonoidalCategory Module

noncomputable section

namespace QT.Witnesses.CategoryTheory.Monoidal.Fusion.Multiplicity

/-- The scalars of `Vec_ℚ`: a morphism `𝟙 ⟶ X` is its value at `1`. -/
def homUnitEquiv (X : FGModuleCat.{0} ℚ) : (𝟙_ (FGModuleCat.{0} ℚ) ⟶ X) ≃ₗ[ℚ] X where
  toFun f := f.hom.hom (1 : ℚ)
  invFun x := (FGModuleCat.ofHom (LinearMap.toSpanSingleton ℚ X x) :
    FGModuleCat.of ℚ ℚ ⟶ FGModuleCat.of ℚ X)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv f := by
    ext : 1
    refine LinearMap.ext_ring ?_
    exact one_smul ℚ _
  right_inv x := one_smul ℚ x

/-- Morphisms out of the unit of `Vec_ℚ` agree if they agree at `1`. -/
theorem hom_ext_unit {X : FGModuleCat.{0} ℚ} {f g : 𝟙_ (FGModuleCat.{0} ℚ) ⟶ X}
    (h : f.hom.hom (1 : ℚ) = g.hom.hom (1 : ℚ)) : f = g :=
  (homUnitEquiv X).injective h

section DualBases

/-- The two-dimensional space `ℚ²`. -/
abbrev vecTwo : FGModuleCat.{0} ℚ := FGModuleCat.of ℚ (Fin 2 → ℚ)

/-- The left dual `ᘁℚ² = (ℚ²)*` (the right dual through the braiding). -/
@[instance_reducible]
def vecTwoHasLeftDual : HasLeftDual vecTwo := BraidedCategory.hasLeftDualOfHasRightDual

attribute [local instance] vecTwoHasLeftDual

/-- `ᘁ𝟙 = 𝟙` (Mathlib's `hasLeftDualUnit`), and its dual is `𝟙` again. -/
abbrev hasLeftDualLeftDualUnit : HasLeftDual (ᘁ(𝟙_ (FGModuleCat.{0} ℚ)) : FGModuleCat.{0} ℚ) :=
  (inferInstance : HasLeftDual (𝟙_ (FGModuleCat.{0} ℚ)))

attribute [local instance] hasLeftDualLeftDualUnit

/-- The pivotal component at the unit, `𝟙 ≅ ᘁᘁ𝟙 = 𝟙`. -/
abbrev unitPivot : 𝟙_ (FGModuleCat.{0} ℚ) ≅ ᘁ(ᘁ(𝟙_ (FGModuleCat.{0} ℚ))) := Iso.refl _

/-- The basis `φ_i : 1 ↦ e_i` of `⟨ℚ²⟩ = Hom(𝟙, ℚ²)`. -/
def unitVecBasis : Basis (Fin 2) ℚ (𝟙_ (FGModuleCat.{0} ℚ) ⟶ vecTwo) :=
  (Pi.basisFun ℚ (Fin 2)).map (homUnitEquiv vecTwo).symm

/-- The basis `φ^i : 1 ↦ e_i^*` of `Hom(𝟙*, (ℚ²)*)`. -/
def unitVecDualBasis :
    Basis (Fin 2) ℚ ((ᘁ(𝟙_ (FGModuleCat.{0} ℚ)) : FGModuleCat.{0} ℚ) ⟶ (ᘁvecTwo : _)) :=
  (Pi.basisFun ℚ (Fin 2)).dualBasis.map (homUnitEquiv (FGModuleCat.FGModuleCatDual ℚ vecTwo)).symm

/-- Dual bases of `⟨ℚ²⟩ = Hom(𝟙, ℚ²)` and `Hom(𝟙*, (ℚ²)*)` in `Vec_ℚ` for the pairing `(1.6)`:
`φ_i = (1 ↦ e_i)` and `φ^j = (1 ↦ e_j^*)`, with `(φ_i, φ^j) = e_j^*(e_i) = δ_{ij}` (Kirillov–Balsam,
Equation (1.8), with `A = 𝟙`, `B = V = ℚ²`). -/
def vecTwoDualBases : HomDualBases ℚ (B := vecTwo) unitPivot (Fin 2) where
  basis := unitVecBasis
  dualBasis := unitVecDualBasis
  pairing_eq i j := by
    refine hom_ext_unit ?_
    have hε : ∀ (x : Fin 2 → ℚ) (f : Dual ℚ (Fin 2 → ℚ)),
        (ε_ (ᘁvecTwo : FGModuleCat.{0} ℚ) vecTwo).hom.hom (x ⊗ₜ[ℚ] f) = f x := fun x f => by
      change (FGModuleCat.FGModuleCatEvaluation ℚ vecTwo).hom.hom
        ((β_ vecTwo (FGModuleCat.FGModuleCatDual ℚ vecTwo)).hom.hom (x ⊗ₜ[ℚ] f)) = f x
      rfl
    have hη : (η_ (ᘁ(ᘁ(𝟙_ (FGModuleCat.{0} ℚ)) : FGModuleCat.{0} ℚ) : FGModuleCat.{0} ℚ)
        (ᘁ(𝟙_ (FGModuleCat.{0} ℚ)) : FGModuleCat.{0} ℚ)).hom.hom (1 : ℚ) =
        (1 : ℚ) ⊗ₜ[ℚ] (1 : ℚ) := rfl
    change (ε_ (ᘁvecTwo : FGModuleCat.{0} ℚ) vecTwo).hom.hom
      ((unitVecBasis i).hom.hom (1 : ℚ) ⊗ₜ[ℚ] (unitVecDualBasis j).hom.hom (1 : ℚ)) = _
    refine (hε _ _).trans ?_
    change ((1 : ℚ) • (Pi.basisFun ℚ (Fin 2)).dualBasis j) ((1 : ℚ) • Pi.basisFun ℚ (Fin 2) i) = _
    rw [one_smul, one_smul, Basis.dualBasis_apply_self]
    split_ifs <;> rfl

end DualBases

section Dimension

/-- `Vec_ℚ` is left rigid (right rigid and braided). -/
@[instance_reducible]
def fgModuleCatLeftRigid : LeftRigidCategory (FGModuleCat.{0} ℚ) :=
  BraidedCategory.leftRigidCategoryOfRightRigidCategory (C := FGModuleCat.{0} ℚ)

attribute [local instance] fgModuleCatLeftRigid

/-- The canonical pivotal structure of `Vec_ℚ`: `V ≅ V**`, `v ↦ (f ↦ f v)`. -/
def vecPivot (X : FGModuleCat.{0} ℚ) : X ≅ (ᘁ(ᘁX : FGModuleCat.{0} ℚ) : FGModuleCat.{0} ℚ) :=
  (Module.evalEquiv ℚ X).toFGModuleCatIso

/-- The dimension `d_X = (1_X, 1_{X*})` for the canonical pivotal structure is
`dim X · 1`. -/
theorem homPairing_vecPivot_id (X : FGModuleCat.{0} ℚ) :
    homPairing ℚ (vecPivot X) (𝟙 X) (𝟙 (ᘁX : FGModuleCat.{0} ℚ)) =
      (finrank ℚ X : ℚ) • 𝟙 (𝟙_ (FGModuleCat.{0} ℚ)) := by
  refine hom_ext_unit ?_
  let b := Basis.ofVectorSpace ℚ (Dual ℚ X)
  have hε : ∀ (x : X) (f : Dual ℚ X),
      (ε_ (ᘁX : FGModuleCat.{0} ℚ) X).hom.hom (x ⊗ₜ[ℚ] f) = f x := fun x f => rfl
  simp only [homPairing, LinearMap.mk₂_apply, id_tensorHom_id, Category.id_comp]
  have hcoev : (FGModuleCat.FGModuleCatCoevaluation ℚ
      (FGModuleCat.FGModuleCatDual ℚ X)).hom.hom (1 : ℚ) =
      (∑ i, b i ⊗ₜ[ℚ] b.coord i : TensorProduct ℚ (Dual ℚ X) (Dual ℚ (Dual ℚ X))) :=
    FGModuleCat.FGModuleCatCoevaluation_apply_one ℚ _
  change contractLeft ℚ X (TensorProduct.comm ℚ X (Dual ℚ X)
    (LinearMap.rTensor (Dual ℚ X) (evalEquiv ℚ X).symm.toLinearMap
      ((TensorProduct.comm ℚ (Dual ℚ (Dual ℚ X)) (Dual ℚ X)).symm
        ((FGModuleCat.FGModuleCatCoevaluation ℚ
          (FGModuleCat.FGModuleCatDual ℚ X)).hom.hom (1 : ℚ))))) =
    (finrank ℚ X : ℚ) • (1 : ℚ)
  rw [hcoev]
  simp only [map_sum, TensorProduct.comm_symm_tmul, LinearMap.rTensor_tmul,
    TensorProduct.comm_tmul, contractLeft_apply, LinearEquiv.coe_coe, apply_evalEquiv_symm_apply,
    Basis.coord_apply, Basis.repr_self, Finsupp.single_eq_same]
  rw [Finset.sum_const, Finset.card_univ, ← Module.finrank_eq_card_basis b,
    Subspace.dual_finrank_eq, nsmul_eq_mul, smul_eq_mul]

/-- A monomorphism of `Vec_ℚ` is injective. -/
theorem injective_of_mono {X Y : FGModuleCat.{0} ℚ} (f : X ⟶ Y) [Mono f] :
    Function.Injective f.hom.hom := by
  have : Mono ((forget₂ (FGModuleCat.{0} ℚ) (ModuleCat.{0} ℚ)).map f) := inferInstance
  exact (ModuleCat.mono_iff_injective _).1 this

/-- An injective morphism of `Vec_ℚ` is a monomorphism. -/
theorem mono_of_injective {X Y : FGModuleCat.{0} ℚ} (f : X ⟶ Y)
    (hf : Function.Injective f.hom.hom) : Mono f :=
  (forget₂ (FGModuleCat.{0} ℚ) (ModuleCat.{0} ℚ)).mono_of_mono_map
    ((ModuleCat.mono_iff_injective _).2 hf)

/-- A simple object of `Vec_ℚ` is a line: a nonzero vector `v` gives a nonzero mono
`ℚ ⟶ X`, which simplicity makes an isomorphism. -/
theorem finrank_eq_one_of_simple (X : FGModuleCat.{0} ℚ) [Simple X] : finrank ℚ X = 1 := by
  have hX : Nontrivial X := by
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    exact id_nonzero X (FGModuleCat.hom_ext (LinearMap.ext fun _ => Subsingleton.elim _ _))
  obtain ⟨v, hv⟩ := exists_ne (0 : X)
  let f : 𝟙_ (FGModuleCat.{0} ℚ) ⟶ X := (homUnitEquiv X).symm v
  have hinj : Function.Injective f.hom.hom := fun a c h =>
    smul_left_injective ℚ hv (show a • v = c • v from h)
  have : Mono f := mono_of_injective f hinj
  have hf : f ≠ 0 := fun h => hv (by
    have := congrArg (homUnitEquiv X) h
    rwa [LinearEquiv.apply_symm_apply, map_zero] at this)
  have : IsIso f := isIso_of_mono_of_nonzero hf
  rw [← (FGModuleCat.isoToLinearEquiv (asIso f)).finrank_eq]
  exact Module.finrank_self ℚ

/-- The unit `ℚ` of `Vec_ℚ` is simple. -/
theorem simple_unit : Simple (𝟙_ (FGModuleCat.{0} ℚ)) where
  mono_isIso_iff_nonzero {Y} f _ := by
    constructor
    · intro _ h
      subst h
      have h1 : 𝟙 (𝟙_ (FGModuleCat.{0} ℚ)) = 0 := by
        rw [← IsIso.inv_hom_id (0 : Y ⟶ 𝟙_ (FGModuleCat.{0} ℚ)), Limits.comp_zero]
      exact one_ne_zero (show (1 : ℚ) = 0 from
        congrArg (fun g : 𝟙_ (FGModuleCat.{0} ℚ) ⟶ _ => g.hom.hom (1 : ℚ)) h1)
    · intro hf
      have hinj := injective_of_mono f
      obtain ⟨y, hy⟩ : ∃ y, f.hom.hom y ≠ 0 := by
        by_contra h
        push Not at h
        exact hf (FGModuleCat.hom_ext (LinearMap.ext h))
      have hsurj : Function.Surjective f.hom.hom := by
        intro c
        refine ⟨((show ℚ from c) / (show ℚ from f.hom.hom y)) • y, ?_⟩
        rw [map_smul]
        exact div_mul_cancel₀ (show ℚ from c) (show (show ℚ from f.hom.hom y) ≠ 0 from hy)
      let e := LinearEquiv.ofBijective f.hom.hom ⟨hinj, hsurj⟩
      have he : f = (e.toFGModuleCatIso : FGModuleCat.of ℚ Y ≅ FGModuleCat.of ℚ ℚ).hom := by
        ext : 1
        rfl
      rw [he]
      infer_instance

/-- A simple object of `Vec_ℚ` is isomorphic to the unit. -/
def isoUnitOfSimple (X : FGModuleCat.{0} ℚ) [Simple X] : X ≅ 𝟙_ (FGModuleCat.{0} ℚ) :=
  (LinearEquiv.ofFinrankEq X ℚ (by rw [finrank_eq_one_of_simple, Module.finrank_self])
    ).toFGModuleCatIso

end Dimension

end QT.Witnesses.CategoryTheory.Monoidal.Fusion.Multiplicity
