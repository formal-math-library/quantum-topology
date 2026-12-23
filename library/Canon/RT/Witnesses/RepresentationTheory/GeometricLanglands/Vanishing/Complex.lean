import Canon.RepresentationTheory.GeometricLanglands.Vanishing.Complex
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.CategoryTheory.Monoidal.Closed.Basic

noncomputable section

open CategoryTheory MonoidalCategory Limits
open MonoidalCategory.MonoidalRightAction

namespace RT.Witnesses.RepresentationTheory.GeometricLanglands.Vanishing.Complex

universe v u w

section General

variable (C : Type u) [Category.{v} C] [MonoidalCategory C] (S : Type w)
  [HasColimitsOfShape (Discrete S) C]
  [∀ m : C, PreservesColimitsOfShape (Discrete S) (tensorLeft m)]

/-- The external product `C × ∏_{z ∈ S} C → ∏_{z ∈ S} C`, `m ⊠ (F_z)_z = (m ⊗ F_z)_z`. -/
abbrev pointsBoxtimes : C ⥤ (Discrete S ⥤ C) ⥤ (Discrete S ⥤ C) :=
  curriedTensor C ⋙ Functor.whiskeringRight (Discrete S) C C

/-- The comparison `⨁_z (m ⊗ F_z) ≅ m ⊗ ⨁_z F_z` is natural in `m`. -/
lemma preservesColimitIso_tensorLeft_inv_naturality {m m' : C} (g : m ⟶ m')
    (F : Discrete S ⥤ C) :
    colimMap (Functor.whiskerLeft F ((curriedTensor C).map g)) ≫
        (preservesColimitIso (tensorLeft m') F).inv =
      (preservesColimitIso (tensorLeft m) F).inv ≫ g ▷ colimit F := by
  apply colimit.hom_ext
  intro j
  rw [ι_colimMap_assoc, ι_preservesColimitIso_inv_assoc]
  erw [ι_preservesColimitIso_inv]
  exact (whisker_exchange _ _).symm

/-- The pure-tensor isomorphism `⨁_z (m ⊗ F_z) ≅ m ⊗ ⨁_z F_z`, natural in `m` and `F`. -/
def pointsPureIso :
    pointsBoxtimes C S ⋙ (Functor.whiskeringRight (Discrete S ⥤ C) (Discrete S ⥤ C) C).obj
        (colim : (Discrete S ⥤ C) ⥤ C) ≅
      (curriedAction C C).flip ⋙ (Functor.whiskeringLeft (Discrete S ⥤ C) C C).obj colim :=
  NatIso.ofComponents (fun m => (preservesColimitNatIso (tensorLeft m)).symm)
    (fun {m m'} g => by
      ext F
      exact preservesColimitIso_tensorLeft_inv_naturality C S g F)

/-- `Id_M ⊗ Γ_!` for `Z` the finite set of points `S`, `M = C` acting on itself: the direct sum
`(m_z)_z ↦ ⨁_z m_z`. -/
def pointsIdTensorFunctor [PreservesColimits (colim : (Discrete S ⥤ C) ⥤ C)] :
    IdTensorFunctor (pointsBoxtimes C S) (colim : (Discrete S ⥤ C) ⥤ C) where
  functor := colim
  pureIso := pointsPureIso C S

end General

/-- `Id_M ⊗ Γ_! : M ⊗ QCoh(Z) → M` for `Z = pt ⊔ pt` (two points, `QCoh(Z) = Vect × Vect`) and
`M = Vect = ModuleCat ℚ` acting on itself: `m ⊠ (F₁, F₂) = (m ⊗ F₁, m ⊗ F₂)`,
`Γ_!(F₁, F₂) = F₁ ⊕ F₂`, and `Id_M ⊗ Γ_!(m₁, m₂) = m₁ ⊕ m₂`.
See more: agkrrv-restricted-variation, §13.3.7, formula (13.15).
Catalogue: rt-con-functor-hecke-m-m-via. -/
def idTensorFunctorTwoPoints :
    IdTensorFunctor (pointsBoxtimes (ModuleCat.{0} ℚ) (Fin 2))
      (colim : (Discrete (Fin 2) ⥤ ModuleCat.{0} ℚ) ⥤ ModuleCat.{0} ℚ) :=
  pointsIdTensorFunctor (ModuleCat.{0} ℚ) (Fin 2)

end RT.Witnesses.RepresentationTheory.GeometricLanglands.Vanishing.Complex
