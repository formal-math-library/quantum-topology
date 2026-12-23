import Canon.CategoryTheory.Triangulated.Singularity
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.MonoidAlgebra.Grading
import Mathlib.Algebra.Polynomial.Degree.Operations

universe v u

open CategoryTheory

namespace RT.Witnesses.CategoryTheory.Triangulated.Singularity

variable (Γ : Type*) [Group Γ] (A : Type u) [CommRing A] [MulSemiringAction Γ A]

/-- The ring automorphism `a ↦ γ⁻¹ • a` attached to `i = γ` (pull-back of functions along `γ`). -/
def twist (i : Additive Γᵐᵒᵖ) : A →+* A :=
  MulSemiringAction.toRingHom Γ A (i.toMul.unop)⁻¹

theorem twist_zero : twist Γ A 0 = RingHom.id A := by
  ext a; simp [twist]

theorem twist_add (i j : Additive Γᵐᵒᵖ) :
    twist Γ A (i + j) = (twist Γ A i).comp (twist Γ A j) := by
  ext a; simp [twist, mul_smul]

theorem eqToHom_restrictScalars_apply {i j : Additive Γᵐᵒᵖ} (h : i = j) (X : ModuleCat.{v} A)
    (h' : (ModuleCat.restrictScalars (twist Γ A i)).obj X =
      (ModuleCat.restrictScalars (twist Γ A j)).obj X) (x : X) :
    (eqToHom h').hom x = x := by
  subst h; rfl

/-- The coherent family `γ ↦ γ_*` of restriction-of-scalars functors on `A`-modules. -/
noncomputable def shiftCore : ShiftMkCore (ModuleCat.{v} A) (Additive Γᵐᵒᵖ) where
  F i := ModuleCat.restrictScalars (twist Γ A i)
  zero := ModuleCat.restrictScalarsId' _ (twist_zero Γ A)
  add i j := ModuleCat.restrictScalarsComp' (twist Γ A j) (twist Γ A i) _ (twist_add Γ A i j)
  assoc_hom_app i j k X := by
    ext x
    simp only [ModuleCat.restrictScalarsComp'_hom_app, ModuleCat.hom_comp, LinearMap.coe_comp,
      Function.comp_apply]
    erw [eqToHom_restrictScalars_apply Γ A (add_assoc i j k)]
    rfl
  zero_add_hom_app i X := by
    ext x
    simp only [ModuleCat.restrictScalarsComp'_hom_app, ModuleCat.restrictScalarsId'_inv_app,
      ModuleCat.hom_comp, LinearMap.coe_comp, Function.comp_apply]
    erw [eqToHom_restrictScalars_apply Γ A (zero_add i)]
    rfl
  add_zero_hom_app i X := by
    ext x
    simp only [ModuleCat.restrictScalarsComp'_hom_app, ModuleCat.restrictScalarsId'_inv_app,
      ModuleCat.hom_comp, LinearMap.coe_comp, Function.comp_apply]
    erw [eqToHom_restrictScalars_apply Γ A (add_zero i)]
    rfl

/-- The canonical lift to `QCoh(Spec A) = A-Mod` of an action of `Γ` on `Spec A`: `T_γ = γ_*`,
restriction of scalars along `a ↦ γ⁻¹ • a`, which is semilinear over `a ↦ γ • a`. -/
noncomputable def restrictionLift : Linear.GroupActionLift Γ A (ModuleCat.{v} A) where
  shift := hasShiftMk _ _ (shiftCore Γ A)
  semilinear γ X Y a f := by
    ext x
    change (a • f).hom x = ((MulSemiringAction.toRingHom Γ A γ⁻¹)
      (MulSemiringAction.toRingHom Γ A γ a)) • f.hom x
    simp [← mul_smul]
    rfl

/-- The lift of the tautological action of `Aut(ℚ × ℚ)` on `Spec(ℚ × ℚ)` (two points, swapped by
the non-trivial automorphism) to `QCoh(Spec(ℚ × ℚ)) = (ℚ × ℚ)-Mod`: `T_σ = σ_*`. -/
noncomputable def ratProdRestrictionLift :
    Linear.GroupActionLift (RingAut (ℚ × ℚ)) (ℚ × ℚ) (ModuleCat.{0} (ℚ × ℚ)) :=
  restrictionLift _ _

section TrivShift

variable (C : Type*) [Category C]

/-- The trivial `ℤ`-shift: every shift functor is the identity. -/
def trivialShiftCore : ShiftMkCore C ℤ where
  F _ := 𝟭 C
  zero := Iso.refl _
  add _ _ := Iso.refl _

/-- A category with the trivial `ℤ`-shift (a type synonym, so the shift stays local). -/
def TrivShift (C : Type*) := C

instance : Category (TrivShift C) := inferInstanceAs (Category C)

instance : HasShift (TrivShift C) ℤ := hasShiftMk _ _ (trivialShiftCore C)

theorem trivShift_add'_inv_app (i j k : ℤ) (h : i + j = k) (X : TrivShift C) :
    (shiftFunctorAdd' (TrivShift C) i j k h).inv.app X = 𝟙 X := by
  subst h
  simp [shiftFunctorAdd'_eq_shiftFunctorAdd, ShiftMkCore.shiftFunctorAdd_eq, trivialShiftCore]
  rfl

theorem trivShift_add'_hom_app (i j k : ℤ) (h : i + j = k) (X : TrivShift C) :
    (shiftFunctorAdd' (TrivShift C) i j k h).hom.app X = 𝟙 X := by
  subst h
  simp [shiftFunctorAdd'_eq_shiftFunctorAdd, ShiftMkCore.shiftFunctorAdd_eq, trivialShiftCore]
  rfl

theorem trivShift_zero'_inv_app (i : ℤ) (h : i = 0) (X : TrivShift C) :
    (shiftFunctorZero' (TrivShift C) i h).inv.app X = 𝟙 X := by
  subst h
  simp only [shiftFunctorZero', ShiftMkCore.shiftFunctorZero_eq, trivialShiftCore, eqToIso_refl]
  exact Category.comp_id _

theorem trivShift_comm_hom_app (i j : ℤ) (X : TrivShift C) :
    (shiftFunctorComm (TrivShift C) i j).hom.app X = 𝟙 X := by
  rw [shiftFunctorComm_eq _ i j _ rfl, Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app,
    trivShift_add'_inv_app, trivShift_add'_hom_app]
  exact Category.comp_id _

end TrivShift

/-- The polynomial ring `ℚ[u] = ℚ[ℕ]`. -/
noncomputable abbrev PolyQ := AddMonoidAlgebra ℚ ℕ

/-- The grading of `ℚ[u]` by degree; index `n` stands for cohomological degree `2n`. -/
noncomputable def polyGrading : ℕ → AddSubgroup PolyQ :=
  fun n => (AddMonoidAlgebra.grade ℚ n).toAddSubgroup

noncomputable instance : GradedRing polyGrading :=
  { (inferInstance : GradedAlgebra (AddMonoidAlgebra.grade ℚ : ℕ → Submodule ℚ PolyQ)) with }

/-- `ℚ[u]`-modules with the trivial shift. -/
abbrev PolyMod := TrivShift (ModuleCat.{0} PolyQ)

noncomputable instance : Preadditive PolyMod := inferInstanceAs (Preadditive (ModuleCat.{0} PolyQ))

noncomputable instance : Linear PolyQ PolyMod :=
  inferInstanceAs (Linear PolyQ (ModuleCat.{0} PolyQ))

/-- `η_a = a • id : M ⟶ M = M[2n]` for `a` homogeneous of index `n`. -/
noncomputable def polyAct (n : ℕ) (a : polyGrading n) :
    𝟭 PolyMod ⟶ shiftFunctor PolyMod (2 * n : ℤ) where
  app X := (a : PolyQ) • 𝟙 X
  naturality X Y f := by
    change f ≫ ((a : PolyQ) • 𝟙 Y) = ((a : PolyQ) • 𝟙 X) ≫ f
    rw [Linear.comp_smul, Linear.smul_comp, Category.comp_id, Category.id_comp]

theorem polyAct_app (n : ℕ) (a : polyGrading n) (X : PolyMod) :
    (polyAct n a).app X = (a : PolyQ) • 𝟙 X := rfl

/-- The polynomial ring `ℚ[u]`, `u` in degree `2`, acting on the category of `ℚ[u]`-modules
with the trivial (`1`-periodic) shift, `a ∈ ℚ[u]` of degree `2n` acting by
`η_a = a • id : M ⟶ M = M[2n]`. By `not_isLocal_polyU` and `polyU_act_ne_zero` the degree-`2`
operator `η_u` is neither invertible nor zero on `ℚ[u]`.
Catalogue: rt-con-support-triangulated-category. -/
noncomputable def polyAction : Pretriangulated.EvenGradedAction PolyMod polyGrading where
  act := polyAct
  act_add n a b := by
    ext X : 2
    simp only [NatTrans.app_add, polyAct_app, AddSubgroup.coe_add, add_smul]
    rfl
  act_one := by
    ext X : 2
    rw [polyAct_app, trivShift_zero'_inv_app]
    exact one_smul _ _
  act_mul m n a b := by
    ext X : 2
    simp only [NatTrans.comp_app, polyAct_app]
    change ((a : PolyQ) * b) • 𝟙 X = ((b : PolyQ) • 𝟙 X) ≫ ((a : PolyQ) • 𝟙 X) ≫ 𝟙 X
    rw [Category.comp_id, Linear.smul_comp, Linear.comp_smul, Category.comp_id, smul_smul,
      mul_comm]
  act_shift n a X := by
    rw [trivShift_comm_hom_app, polyAct_app, polyAct_app]
    change (a : PolyQ) • 𝟙 X = ((a : PolyQ) • 𝟙 X) ≫ 𝟙 X
    rw [Category.comp_id]

/-- The generator `u ∈ ℚ[u]`, in degree `2` (index `1`). -/
noncomputable def polyU : polyGrading 1 :=
  ⟨AddMonoidAlgebra.single 1 1, AddMonoidAlgebra.single_mem_grade 1 1⟩

theorem not_isUnit_polyU : ¬ IsUnit (polyU : PolyQ) := by
  intro h
  apply Polynomial.not_isUnit_X (R := ℚ)
  have h' := h.map (Polynomial.toFinsuppIso ℚ).symm
  convert h' using 1
  apply (Polynomial.toFinsuppIso ℚ).injective
  simp [Polynomial.toFinsupp_X, polyU]

/-- `ℚ[u]` as a module over itself. -/
noncomputable abbrev polyFree : PolyMod := ModuleCat.of PolyQ PolyQ

/-- `u` does not act invertibly on `ℚ[u]`. -/
theorem not_isLocal_polyU : ¬ polyAction.IsLocal polyU polyFree := by
  intro h
  have hf : IsIso (((polyU : PolyQ) • 𝟙 polyFree : polyFree ⟶ polyFree)) := h
  obtain ⟨g, -, hg⟩ := hf.out
  have h1 := congr_arg (fun φ : polyFree ⟶ polyFree => (ModuleCat.Hom.hom φ) 1) hg
  apply not_isUnit_polyU
  refine IsUnit.of_mul_eq_one (ModuleCat.Hom.hom g 1) ?_
  exact h1

/-- `η_u ≠ 0`: the degree-`2` operator is non-zero on `ℚ[u]`. -/
theorem polyU_act_ne_zero : (polyAction.act 1 polyU).app polyFree ≠ 0 := by
  intro h
  have h1 := congr_arg (fun φ : polyFree ⟶ _ => (ModuleCat.Hom.hom φ) 1) h
  have h2 : (polyU : PolyQ) * 1 = 0 := h1
  rw [mul_one] at h2
  simp [polyU] at h2

end RT.Witnesses.CategoryTheory.Triangulated.Singularity

