import Canon.RingTheory.HopfAlgebra.QuasiHopf.Associator
import Mathlib.CategoryTheory.Action.Monoidal
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
import Mathlib.Algebra.Category.FGModuleCat.Limits
import Mathlib.Algebra.Category.FGModuleCat.Colimits

noncomputable section

open CategoryTheory MonoidalCategory

namespace AssociatorWideningNonRigidTwist

/-- The representation of the multiplicative monoid `(ℚ, ·)` on `ℚ` by scalars: `q` acts by
`q`, so `0` acts by `0`. -/
def scalarRep : Action (FGModuleCat.{0} ℚ) ℚ where
  V := 𝟙_ (FGModuleCat.{0} ℚ)
  ρ :=
    { toFun := fun q => q • 𝟙 (𝟙_ (FGModuleCat.{0} ℚ))
      map_one' := by
        rw [one_smul]
        rfl
      map_mul' := fun q r => by
        change _ = (r • 𝟙 (𝟙_ (FGModuleCat.{0} ℚ))) ≫ (q • 𝟙 (𝟙_ (FGModuleCat.{0} ℚ)))
        rw [Linear.smul_comp, Linear.comp_smul, Category.comp_id, smul_smul, mul_comm] }

/-- Multiplication by `2` as an automorphism of a finite-dimensional `ℚ`-space. -/
def scaleIso (X : FGModuleCat.{0} ℚ) : X ≅ X where
  hom := (2 : ℚ) • 𝟙 X
  inv := (2 : ℚ)⁻¹ • 𝟙 X
  hom_inv_id := by
    simp only [Linear.comp_smul, Category.comp_id, smul_smul]; norm_num
  inv_hom_id := by
    simp only [Linear.comp_smul, Category.comp_id, smul_smul]; norm_num

/-- The forgetful functor on representations of `(ℚ, ·)`, `F(1) = k`, `J = id`. -/
def forgetFiber : QuasiFiberFunctor ℚ (Action (FGModuleCat.{0} ℚ) ℚ) where
  toFunctor := Action.forget _ _
  unitIso := Iso.refl _
  tensorIso := NatIso.ofComponents (fun _ => Iso.refl _) (by
    rintro ⟨X, Y⟩ ⟨X', Y'⟩ ⟨f, g⟩
    change (f.hom ⊗ₘ g.hom) ≫ 𝟙 _ = 𝟙 _ ≫ (f.hom ⊗ₘ g.hom)
    rw [Category.comp_id, Category.id_comp])

/-- The same functor with `J_{X,Y} = 2 · id`, `F(1) = k`. -/
def scaledForget : QuasiFiberFunctor ℚ (Action (FGModuleCat.{0} ℚ) ℚ) where
  toFunctor := Action.forget _ _
  unitIso := Iso.refl _
  tensorIso := NatIso.ofComponents (fun XY => scaleIso (XY.1.V ⊗ XY.2.V)) (by
    rintro ⟨X, Y⟩ ⟨X', Y'⟩ ⟨f, g⟩
    change (f.hom ⊗ₘ g.hom) ≫ ((2 : ℚ) • 𝟙 _) = ((2 : ℚ) • 𝟙 _) ≫ (f.hom ⊗ₘ g.hom)
    rw [Linear.comp_smul, Linear.smul_comp, Category.comp_id, Category.id_comp])

/-- The twist `T = 2 · id` of `F ⊠ F` for the forgetful functor. -/
def scaleTwist : forgetFiber.toFunctor.prod forgetFiber.toFunctor ⋙ tensor (FGModuleCat.{0} ℚ) ≅
    forgetFiber.toFunctor.prod forgetFiber.toFunctor ⋙ tensor (FGModuleCat.{0} ℚ) :=
  NatIso.ofComponents (fun XY => scaleIso (XY.1.V ⊗ XY.2.V)) (by
    rintro ⟨X, Y⟩ ⟨X', Y'⟩ ⟨f, g⟩
    change (f.hom ⊗ₘ g.hom) ≫ ((2 : ℚ) • 𝟙 _) = ((2 : ℚ) • 𝟙 _) ≫ (f.hom ⊗ₘ g.hom)
    rw [Linear.comp_smul, Linear.smul_comp, Category.comp_id, Category.id_comp])

/-- `twistBy` at the instance: `(F, id)` twisted by `T = 2 · id` has `J_{X,Y} = 2 · id`. -/
theorem twistBy_scaleTwist_app (X Y : Action (FGModuleCat.{0} ℚ) ℚ) :
    (forgetFiber.twistBy scaleTwist).tensorIso.hom.app (X, Y) = (2 : ℚ) • 𝟙 (X.V ⊗ Y.V) :=
  Category.comp_id _

/-- `TwistEquivalent` at the instance: `(F, id)` and `(F, 2 · id)` are twist equivalent, by the
twist `T = 2 · id`. -/
theorem twistEquivalent_forgetFiber_scaledForget : forgetFiber.TwistEquivalent scaledForget := by
  refine ⟨scaleTwist, ?_⟩
  unfold scaledForget QuasiFiberFunctor.twistBy forgetFiber
  congr 1

/-- `scalarRep` has no right dual: every coevaluation `1 → scalarRep ⊗ Y` is `0`, since it
commutes with the action of `0`, and then the zigzag identity would give `id = 0` on `ℚ`. -/
theorem isEmpty_exactPairing_scalarRep (Y : Action (FGModuleCat.{0} ℚ) ℚ) :
    IsEmpty (ExactPairing scalarRep Y) := by
  constructor
  intro P
  have hη : P.coevaluation'.hom = 0 := by
    have h := P.coevaluation'.comm 0
    rw [Action.tensorUnit_ρ, Action.tensor_ρ] at h
    have h' : P.coevaluation'.hom = P.coevaluation'.hom ≫ (scalarRep.ρ 0 ⊗ₘ Y.ρ 0) :=
      (Category.id_comp _).symm.trans h
    have h0 : (scalarRep.ρ 0 : scalarRep.V ⟶ scalarRep.V) = 0 := by
      show (0 : ℚ) • 𝟙 (𝟙_ (FGModuleCat.{0} ℚ)) = 0
      exact zero_smul ℚ _
    have hz : scalarRep.ρ 0 ⊗ₘ Y.ρ 0 = 0 := by
      rw [h0, MonoidalCategory.tensorHom_def, MonoidalPreadditive.zero_whiskerRight,
        Limits.zero_comp]
    rw [h', hz, Limits.comp_zero]
  have e := congrArg Action.Hom.hom P.evaluation_coevaluation'
  rw [Action.comp_hom, Action.comp_hom, Action.whiskerRight_hom, hη,
    MonoidalPreadditive.zero_whiskerRight, Limits.zero_comp, Action.comp_hom,
    Action.leftUnitor_hom_hom, Action.rightUnitor_inv_hom] at e
  have e2 : 𝟙 scalarRep.V = 0 := by
    have e1 := congrArg (fun f => (λ_ scalarRep.V).inv ≫ f ≫ (ρ_ scalarRep.V).hom) e
    simp only [Limits.zero_comp, Limits.comp_zero, Category.assoc, Iso.inv_hom_id,
      Category.comp_id] at e1
    exact e1.symm
  have e3 := congrArg (fun f : scalarRep.V ⟶ scalarRep.V => f.hom.hom (1 : ℚ)) e2
  simp only [ObjectProperty.FullSubcategory.id_hom, ModuleCat.hom_id, LinearMap.id_coe,
    ObjectProperty.zero_hom, ModuleCat.hom_zero] at e3
  have e4 : (1 : ℚ) = 0 := e3
  exact one_ne_zero e4

/-- The source's assumption fails of the instance: the category of representations of `(ℚ, ·)`
is not rigid (it is not even right rigid), so it is no tensor category. -/
theorem isEmpty_rigidCategory : IsEmpty (RigidCategory (Action (FGModuleCat.{0} ℚ) ℚ)) :=
  ⟨fun R => (isEmpty_exactPairing_scalarRep
    (R.toRightRigidCategory.rightDual scalarRep).rightDual).false
      (R.toRightRigidCategory.rightDual scalarRep).exact⟩

end AssociatorWideningNonRigidTwist
