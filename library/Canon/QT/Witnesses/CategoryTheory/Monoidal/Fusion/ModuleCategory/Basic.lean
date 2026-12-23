import Canon.CategoryTheory.Monoidal.Fusion.ModuleCategory.Basic
import Canon.CategoryTheory.Monoidal.Fusion.ModuleCategory.Basic.Sanity
import Mathlib.CategoryTheory.Monoidal.Rigid.Braided
import Mathlib.LinearAlgebra.Matrix.ToLin


noncomputable section

open CategoryTheory MonoidalCategory Limits RepresentationTheory

namespace QT.Witnesses.CategoryTheory.Monoidal.Fusion.ModuleCategory.Basic

abbrev Vec := FGModuleCat.{0} ℚ

@[instance_reducible]
def vecRigid : RigidCategory Vec := BraidedCategory.rigidCategoryOfRightRigidCategory

lemma vec_injective_of_mono {X Y : Vec} (f : X ⟶ Y) [Mono f] :
    Function.Injective f.hom.hom := by
  have : Mono ((forget₂ Vec (ModuleCat.{0} ℚ)).map f) := inferInstance
  exact (ModuleCat.mono_iff_injective _).1 this

lemma vec_finrank_strictMono (X : Vec) :
    StrictMono fun S : Subobject X => Module.finrank ℚ (S : Vec).obj := by
  intro S T hST
  have : Module.Finite ℚ (T : Vec).obj := (T : Vec).property
  have : Module.Finite ℚ (S : Vec).obj := (S : Vec).property
  let g := Subobject.ofLE S T hST.le
  have hinj : Function.Injective g.hom.hom := vec_injective_of_mono g
  refine lt_of_le_of_ne (LinearMap.finrank_le_finrank_of_injective hinj) fun heq => hST.ne ?_
  have : IsIso ((forget₂ Vec (ModuleCat.{0} ℚ)).map g) :=
    (ConcreteCategory.isIso_iff_bijective _).2
      ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank heq).1 hinj⟩
  have : IsIso g := isIso_of_reflects_iso g (forget₂ Vec (ModuleCat.{0} ℚ))
  exact Subobject.eq_of_comm (asIso g) (Subobject.ofLE_arrow hST.le)

theorem vec_isLocallyFiniteAbelian : IsLocallyFiniteAbelian ℚ Vec where
  finiteDimensional_hom _ _ := inferInstance
  isFiniteLengthObject X := by
    have : Module.Finite ℚ X.obj := X.property
    let d : Subobject X → Fin (Module.finrank ℚ X.obj + 1) := fun S =>
      ⟨Module.finrank ℚ (S : Vec).obj, by
        have : Module.Finite ℚ (S : Vec).obj := (S : Vec).property
        exact Nat.lt_succ_of_le
          (LinearMap.finrank_le_finrank_of_injective (vec_injective_of_mono S.arrow))⟩
    have hd : StrictMono d := fun S T h => by
      change Module.finrank ℚ _ < Module.finrank ℚ _
      exact vec_finrank_strictMono X h
    exact ⟨(isArtinianObject_iff_not_strictAnti X).2 fun f hf =>
        not_strictAnti_of_wellFoundedLT (d ∘ f) (hd.comp_strictAnti hf),
      (isNoetherianObject_iff_not_strictMono X).2 fun f hf =>
        not_strictMono_of_wellFoundedGT (d ∘ f) (hd.comp hf)⟩

theorem vecSelfModule :
    IsLocallyFiniteLeftModuleCategory ℚ Vec Vec :=
  letI := vecRigid
  haveI := vec_isLocallyFiniteAbelian
  isLocallyFiniteLeftModuleCategory_self

theorem vecSummandSubcategory :
    ObjectProperty.IsLeftModuleSubcategory Vec (fun m : Vec × Vec => IsZero m.2) where
  prop_actionObj c m hm := by
    refine (IsZero.iff_id_eq_zero _).2 ?_
    change 𝟙 (c ⊗ m.2) = 0
    rw [← MonoidalCategory.whiskerLeft_id, hm.eq_of_src (𝟙 m.2) 0,
      MonoidalPreadditive.whiskerLeft_zero]

abbrev Klein := Multiplicative (ZMod 2 × ZMod 2)

def pauliX : Matrix (Fin 2) (Fin 2) ℚ := !![0, 1; 1, 0]

def pauliZ : Matrix (Fin 2) (Fin 2) ℚ := !![1, 0; 0, -1]

def pauliXUnit : (Matrix (Fin 2) (Fin 2) ℚ)ˣ :=
  ⟨pauliX, pauliX, by ext i j; fin_cases i <;> fin_cases j <;> simp [pauliX],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [pauliX]⟩

def pauliZUnit : (Matrix (Fin 2) (Fin 2) ℚ)ˣ :=
  ⟨pauliZ, pauliZ, by ext i j; fin_cases i <;> fin_cases j <;> simp [pauliZ],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [pauliZ]⟩

def pauliUnit (a b : ZMod 2) : (Matrix (Fin 2) (Fin 2) ℚ)ˣ :=
  pauliXUnit ^ a.val * pauliZUnit ^ b.val

def pauliSign (b c : ZMod 2) : ℚˣ := if b = 1 ∧ c = 1 then -1 else 1

lemma zmod2_val_zero : (0 : ZMod 2).val = 0 := rfl

lemma zmod2_val_one : (1 : ZMod 2).val = 1 := rfl

lemma zmod2_one_add_one : (1 : ZMod 2) + 1 = 0 := rfl

lemma pauliUnit_mul (a b c d : ZMod 2) :
    ((pauliUnit a b : Matrix (Fin 2) (Fin 2) ℚ) * pauliUnit c d) =
      ((pauliSign b c : ℚˣ) : ℚ) • (pauliUnit (a + c) (b + d) : Matrix (Fin 2) (Fin 2) ℚ) := by
  have h2 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  rcases h2 a with rfl | rfl <;> rcases h2 b with rfl | rfl <;> rcases h2 c with rfl | rfl <;>
    rcases h2 d with rfl | rfl <;>
    simp only [pauliUnit, pauliSign, Units.val_mul, zmod2_val_zero,
      zmod2_val_one, zmod2_one_add_one, add_zero, zero_add, pow_zero, pow_one] <;>
    ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [pauliXUnit, pauliZUnit, pauliX, pauliZ, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.one_apply]

def pauliCocycle : Klein × Klein → ℚˣ :=
  fun p => pauliSign (Multiplicative.toAdd p.1).2 (Multiplicative.toAdd p.2).1

def pauliRepresentation : ProjectiveRepresentation ℚ Klein (Fin 2 → ℚ) pauliCocycle where
  toFun g := Units.map (Matrix.toLinAlgEquiv' : Matrix (Fin 2) (Fin 2) ℚ ≃ₐ[ℚ] _).toMonoidHom
    (pauliUnit (Multiplicative.toAdd g).1 (Multiplicative.toAdd g).2)
  map_mul g h := by
    change Matrix.toLinAlgEquiv' _ * Matrix.toLinAlgEquiv' _ =
      ((pauliCocycle (g, h) : ℚˣ) : ℚ) • Matrix.toLinAlgEquiv' _
    rw [← map_mul, ← map_smul, pauliUnit_mul]
    rfl

def pauliProjRep : ProjRep.{0, 0, 0} ℚ Klein pauliCocycle :=
  ⟨Fin 2 → ℚ, pauliRepresentation⟩

def pauliTwoHom : ProjRep.Hom pauliProjRep pauliProjRep where
  toLinearMap := (2 : ℚ) • LinearMap.id
  comm g v := by simp

end QT.Witnesses.CategoryTheory.Monoidal.Fusion.ModuleCategory.Basic
