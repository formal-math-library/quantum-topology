import Canon.RepresentationTheory.CharacterSheaf.DrinfeldCenter
import Canon.RepresentationTheory.CharacterSheaf.DrinfeldCenter.Sanity
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.RingTheory.TensorProduct.Finite

open CategoryTheory MonoidalCategory

namespace RT.Witnesses.RepresentationTheory.CharacterSheaf.DrinfeldCenter

attribute [local instance] HasDerivedCategory.standard

/-- The case `G = {1}`: `Γ(G,-) = 𝟭 Vect` with the symmetry of `Vect_ℚ` as central structure. -/
def vectCentralStructure : (𝟭 (ModuleCat.{0} ℚ)).CentralStructure :=
  DrinfeldCenterSanity.braidedCentralStructure _

section Braided

variable (S : Type*) [Category S] [Abelian S] [MonoidalCategory S] [BraidedCategory S]
  [HasDerivedCategory S]

/-- `e : 𝟭 ⋙ 𝟭 ≅ (-)[0] ⋙ H⁰`. -/
noncomputable def heartIso :
    𝟭 S ⋙ 𝟭 S ≅ DerivedCategory.singleFunctor S 0 ⋙ DerivedCategory.homologyFunctor S 0 :=
  Functor.leftUnitor _ ≪≫ (DerivedCategory.singleFunctorCompHomologyFunctorIso _ 0).symm

/-- For braided abelian `S`, the central functor `H⁰ : D(S) ⥤ S` corestricts to the heart
as `𝟭 S`, with the braiding. -/
noncomputable def braidedHeartCorestriction :
    (DrinfeldCenterSanity.braidedCentralStructure
      (DerivedCategory.homologyFunctor S 0)).HeartCorestriction (𝟭 S) (𝟭 S) (heartIso S) where
  central := DrinfeldCenterSanity.braidedCentralStructure _
  compat X U := by
    have h := BraidedCategory.braiding_naturality_left ((heartIso S).app X).hom U
    dsimp [DrinfeldCenterSanity.braidedCentralStructure, Center.ofBraidedObj] at h ⊢
    rw [reassoc_of% h]
    simp [← whiskerLeft_comp]

end Braided

/-- Proposition 3.1 for `G = {1}`: the central functor `H⁰ : D(Vect_ℚ) ⥤ Vect_ℚ`, central through
the symmetry, corestricts to the heart as `𝟭 Vect_ℚ` with the symmetry. -/
noncomputable def vectHeartCorestriction :
    (DrinfeldCenterSanity.braidedCentralStructure
      (DerivedCategory.homologyFunctor (ModuleCat.{0} ℚ) 0)).HeartCorestriction
      (𝟭 (ModuleCat.{0} ℚ)) (𝟭 (ModuleCat.{0} ℚ)) (heartIso (ModuleCat.{0} ℚ)) :=
  braidedHeartCorestriction _

/-- Finite-dimensional `ℚ`-vector spaces: closed under `⊗`. -/
abbrev finDim : ObjectProperty (ModuleCat.{0} ℚ) := fun M => Module.Finite ℚ M

theorem finDim_tensor (M N : ModuleCat.{0} ℚ) (hM : finDim M) (hN : finDim N) :
    finDim (M ⊗ N) := by
  change Module.Finite ℚ (TensorProduct ℚ M N)
  infer_instance

/-- The inclusion of finite-dimensional spaces into `Vect_ℚ`, central through the symmetry. -/
def finDimCentralStructure : finDim.ι.CentralStructure :=
  DrinfeldCenterSanity.braidedCentralStructure _

/-- The central structure of `finDim.ι`, descended to the subquotient on `P = finDim`
(`q = finDim.ι`, `μ` the identity). -/
def finDimDescent :
    finDimCentralStructure.Descent (𝟭 finDim.FullSubcategory) finDim finDim_tensor finDim.ι
      (fun _ _ _ _ => Iso.refl _) (fun X => X.2) finDim.ι
      (Functor.leftUnitor _ ≪≫ (ObjectProperty.liftCompιIso _ _ _).symm) where
  central := finDimCentralStructure
  compat X U hU := by
    simp [finDimCentralStructure, DrinfeldCenterSanity.braidedCentralStructure,
      ObjectProperty.liftCompιIso]

/-- `B(F) = Γ F ⊗ 𝟙` for `G = {1}`: `Γ = 𝟭 Vect_ℚ`, `I = 𝟙`, `q = 𝟭`, with the symmetry. -/
theorem vectCellCenter :
    Nonempty ((DrinfeldCenterSanity.braidedCentralStructure (𝟭 (ModuleCat.{0} ℚ))).CellCenter
      (𝟙_ (ModuleCat.{0} ℚ)) ⊤ (fun _ => trivial) (⊤ : ObjectProperty (ModuleCat.{0} ℚ)).ι
      (fun M N _ _ _ => DrinfeldCenterSanity.unitComparison M N)
      (fun M N _ _ _ => DrinfeldCenterSanity.unitComparison' M N)) :=
  DrinfeldCenterSanity.nonempty_cellCenter_braided _

/-- The discrete braided monoidal category of the abelian group `ℤ/2`. -/
abbrev Z2 := Discrete (Multiplicative (ZMod 2))

/-- In `Z2` every half-braiding is the braiding: `Center.forget ⊣ Center.ofBraided`. -/
def z2Adj : Center.forget Z2 ⊣ Center.ofBraided Z2 :=
  Adjunction.mkOfHomEquiv
    { homEquiv _ _ :=
        { toFun f := ⟨f, fun _ => Subsingleton.elim _ _⟩
          invFun g := g.f
          left_inv _ := rfl
          right_inv _ := Center.ext _ _ rfl }
      homEquiv_naturality_left_symm _ _ := Subsingleton.elim _ _
      homEquiv_naturality_right _ _ := Center.ext _ _ (Subsingleton.elim _ _) }

/-- The commutator structure of `Center.ofBraided` on `Z2`, given by the braiding. -/
def z2Comm : (Center.ofBraided Z2).CommutatorStructure where
  comm M N := (Center.ofBraided Z2).mapIso (β_ M N)
  naturality _ _ := Center.ext _ _ (Subsingleton.elim _ _)
  comm_tensor _ _ _ := Center.ext _ _ (Subsingleton.elim _ _)

/-- `Ã = Center.forget : Z(Z2) ⥤ Z2` lifts `I ⋙ Center.forget` through the centre. -/
def z2CenterLift :
    Functor.CommutatorStructure.CenterLift (DrinfeldCenterSanity.commMap z2Comm (Center.forget Z2))
      z2Adj z2Comm where
  functor := Center.forget Z2
  iso := Iso.refl _
  comm_iso _ _ := Subsingleton.elim _ _

end RT.Witnesses.RepresentationTheory.CharacterSheaf.DrinfeldCenter

