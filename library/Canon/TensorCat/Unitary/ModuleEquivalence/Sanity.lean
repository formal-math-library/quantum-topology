import Canon.TensorCat.CStarModule
import Canon.TensorCat.ModuleCategory
import Canon.TensorCat.Unitary.ModuleEquivalence
import Canon.TensorCat.UnitaryEquivalence
import Canon.Lemmas.TensorCat.LineatorComp
import Canon.Lemmas.TensorCat.UnitaryIso
import Canon.Lemmas.TensorCat.UnitaryModuleDagger
import Canon.Lemmas.TensorCat.VecG.CStarPositive
import Canon.Lemmas.TensorCat.VecG.DaggerModels
import Canon.Lemmas.TensorCat.VecG.CharacterLineator
import Canon.Lemmas.TensorCat.VecG.RightTensorLineator
import Canon.Lemmas.TensorCat.VecG.Tensor
import Canon.Lemmas.TensorCat.VecG.UnitaryFunctor
import Canon.Lemmas.TensorCat.VecG.TwistedIdentity

/-!
# Tests for unitary module equivalences

Examples: the identity functor of any category with an action, in particular of a C*-module
category; on graded vector spaces acting on themselves, the tensor product on the right with an
invertible object, and the identity functor with lineators twisted by a character of absolute
value one.
Non-examples: the identity functor with lineators twisted by a character that is not of absolute
value one, a dagger equivalence whose lineators are not unitary; the tensor product on the right
with `δ₁ ⊕ δ₁`, a dagger functor with unitary lineators that is not an equivalence; the identity
functor between the adjoints for two families of inner products, an equivalence with unitary
lineators that is not a dagger functor.
Properties: for linear actions every additive module functor is linear; the adjoint of `δₗ` is `μₗ`; unitary module equivalences compose; every object of
the target is unitarily isomorphic to a value, when the target is a C*-module category.
-/

noncomputable section

namespace TensorCat.UnitaryModuleEquivalenceSanity

open CategoryTheory MonoidalCategory MonoidalLeftAction DaggerCategory groupCohomology
open Functor.LaxLeftLinear Functor.OplaxLeftLinear
open VecG (twistedLineator)

universe v u v₀ u₀

section General

variable {C : Type u₀} [Category.{v₀} C] [MonoidalCategory C]
  {M : Type u} [Category.{v} M] [Preadditive M] [Linear ℂ M] [DaggerCategory M]
  [MonoidalLeftAction C M]

/-- The dagger of `δₗ` is `μₗ`: the lineators are unitary on both sides. -/
theorem dagger_δₗ {N : Type u} [Category.{v} N] [Preadditive N] [Linear ℂ N] [DaggerCategory N]
    [MonoidalLeftAction C N] {F : M ⥤ N} [F.LeftLinear C] (h : IsUnitaryModuleEquivalence C F)
    (c : C) (m : M) : dagger (δₗ F c m) = μₗ F c m ∧ μₗ F c m ≫ dagger (μₗ F c m) = 𝟙 _ := by
  refine ⟨?_, ?_⟩
  · rw [← h.2.2.2.2 c m, dagger_dagger]
  · rw [h.2.2.2.2 c m, Functor.LeftLinear.μₗ_comp_δₗ]

end General

section Linearity

/-- For linear actions a module functor is linear, as the scalars act through the unit: the
linearity in the definition is a condition only on actions that are not linear. -/
theorem linear_of_actionLinear {C M N : Type*} [Category C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [Category M] [Preadditive M] [Linear ℂ M] [MonoidalLeftAction C M]
    [ActionLinear ℂ C M] [Category N] [Preadditive N] [Linear ℂ N] [MonoidalLeftAction C N]
    [ActionLinear ℂ C N] (F : M ⥤ N) [F.LeftLinear C] [F.Additive] : F.Linear ℂ := by
  refine ⟨fun {m m'} f r => ?_⟩
  have h1 : r • 𝟙 m = (λₗ[C] m).inv ≫ (r • 𝟙 (𝟙_ C)) ⊵ₗ m ≫ (λₗ[C] m).hom := by
    rw [ActionLinear.smul_actionHomLeft]
    simp
  have h2 : F.map ((r • 𝟙 (𝟙_ C)) ⊵ₗ m) = r • 𝟙 (F.obj (𝟙_ C ⊙ₗ m)) := by
    have e := μₗ_naturality_left F (r • 𝟙 (𝟙_ C)) m
    rw [ActionLinear.smul_actionHomLeft, id_actionHomLeft] at e
    have e' := congrArg (fun φ => δₗ F (𝟙_ C) m ≫ φ) e
    simpa using e'.symm
  have h3 : F.map (r • 𝟙 m) = r • 𝟙 (F.obj m) := by
    rw [h1, F.map_comp, F.map_comp, h2, Linear.smul_comp, Category.id_comp, Linear.comp_smul,
      ← F.map_comp, Iso.inv_hom_id, F.map_id]
  calc F.map (r • f) = F.map ((r • 𝟙 m) ≫ f) := by simp
    _ = r • F.map f := by rw [F.map_comp, h3, Linear.smul_comp, Category.id_comp]

end Linearity

section Identity

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
  {M : Type u} [Category.{v} M] [Preadditive M] [Linear ℂ M] [DaggerCategory M]
  [MonoidalLeftAction C M]

/-- The identity functor with identity lineators is a unitary module equivalence. -/
theorem isUnitaryModuleEquivalence_id :
    @IsUnitaryModuleEquivalence C _ _ M _ _ _ _ _ M _ _ _ _ _ (𝟭 M) leftLinearId :=
  ⟨inferInstance, inferInstance, inferInstance, fun _ _ _ => rfl,
    fun c m => DaggerCategory.dagger_id (c ⊙ₗ m)⟩

/-- Unitary module equivalences compose. -/
theorem isUnitaryModuleEquivalence_comp {N P : Type u} [Category.{v} N] [Preadditive N]
    [Linear ℂ N] [DaggerCategory N] [MonoidalLeftAction C N] [Category.{v} P] [Preadditive P]
    [Linear ℂ P] [DaggerCategory P] [MonoidalLeftAction C P] {F : M ⥤ N} [F.LeftLinear C]
    {G : N ⥤ P} [G.LeftLinear C] (hF : IsUnitaryModuleEquivalence C F)
    (hG : IsUnitaryModuleEquivalence C G) :
    @IsUnitaryModuleEquivalence C _ _ M _ _ _ _ _ P _ _ _ _ _ (F ⋙ G) (leftLinearComp F G) := by
  obtain ⟨hFa, hFl, hFe, hFd, hFμ⟩ := hF
  obtain ⟨hGa, hGl, hGe, hGd, hGμ⟩ := hG
  refine ⟨inferInstance, inferInstance, inferInstance,
    fun _ _ f => (congrArg G.map (hFd f)).trans (hGd _), fun c m => ?_⟩
  change dagger (μₗ G c (F.obj m) ≫ G.map (μₗ F c m)) = G.map (δₗ F c m) ≫ δₗ G c (F.obj m)
  rw [dagger_comp, hGμ, ← hGd, hFμ]

end Identity

section Target

variable {C : Type u₀} [Category.{v₀} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [IsFusion ℂ C] [DaggerCategory C] [IsCStarFusion C]
  {M : Type u} [Category.{v} M] [Preadditive M] [Linear ℂ M] [DaggerCategory M]
  [MonoidalLeftAction C M]
  {N : Type u} [Category.{v} N] [Preadditive N] [Linear ℂ N] [DaggerCategory N]
  [MonoidalLeftAction C N] [IsCStarModuleCategory C N]

/-- A unitary module equivalence into a C*-module category is a ∗-equivalence: every object is
unitarily isomorphic to a value. -/
theorem exists_unitary_preimage {F : M ⥤ N} [F.LeftLinear C]
    (h : IsUnitaryModuleEquivalence C F) (n : N) :
    ∃ (m : M) (u : F.obj m ≅ n), dagger u.hom = u.inv := by
  have := h.2.2.1
  have hm : IsUnitaryModuleCategory C N := IsCStarModuleCategory.toIsUnitaryModuleCategory
  have : IsLocallyFinite ℂ N := hm.toIsModuleCategory.toIsLocallyFinite
  exact ⟨F.objPreimage n,
    exists_unitary_iso_of_isCStarPositive (IsCStarModuleCategory.cstarPositive (C := C))
      (F.objObjPreimageIso n)⟩

end Target

section Twist

variable {G : Type} [Group G] (ω : mulCocycles₃ G ℂˣ) (χ : G →* ℂˣ)

/-- The entries of the character. -/
theorem mat_characterIso (c : VecG ℂ ω) (i j : c.ι) :
    VecG.mat ((VecG.characterIso ω χ).hom.app c) i j =
      (if i = j then (χ (c.deg i) : ℂ) else 0) ∧
    VecG.mat ((VecG.characterIso ω χ).inv.app c) i j =
      (if i = j then (((χ (c.deg i))⁻¹ : ℂˣ) : ℂ) else 0) :=
  ⟨rfl, rfl⟩

/-- The dagger equivalence with lineators twisted by a character is a unitary module equivalence
exactly when the character has absolute value one. -/
theorem isUnitaryModuleEquivalence_twist_iff :
    ∀ S : (𝟭 (VecG ℂ ω)).LeftLinear (VecG ℂ ω), S = twistedLineator ω χ →
      (@IsUnitaryModuleEquivalence (VecG ℂ ω) _ _ (VecG ℂ ω) _ _ _ _ _ (VecG ℂ ω) _ _ _ _ _
        (𝟭 (VecG ℂ ω)) S ↔ ∀ g, ‖(χ g : ℂ)‖ = 1) := by
  rintro _ rfl
  constructor
  · intro h g
    obtain ⟨-, -, -, -, hμ⟩ := h
    let X : VecG ℂ ω := VecG.single ℂ ω g
    let pt : PUnit.{1} × PUnit.{1} := (PUnit.unit, PUnit.unit)
    have e : VecG.adjoint ((VecG.characterIso ω χ).inv.app X ▷ X) =
        (VecG.characterIso ω χ).hom.app X ▷ X := hμ X X
    have e' := congrArg (fun f => VecG.mat f pt pt) e
    simp only [← tensorHom_id] at e'
    have e'' : star (((χ g)⁻¹ : ℂˣ) * (1 : ℂ)) = (χ g : ℂ) * 1 := by
      refine Eq.trans ?_ (e'.trans ?_)
      · exact congrArg star (congrArg₂ (· * ·)
          (((mat_characterIso ω χ X PUnit.unit PUnit.unit).2.trans (if_pos rfl)).symm)
          (VecG.mat_id_apply_self X PUnit.unit).symm)
      · exact congrArg₂ (· * ·)
          ((mat_characterIso ω χ X PUnit.unit PUnit.unit).1.trans (if_pos rfl))
          (VecG.mat_id_apply_self X PUnit.unit)
    rw [mul_one, mul_one, Units.val_inv_eq_inv_val] at e''
    have hn : ‖(χ g : ℂ)‖⁻¹ = ‖(χ g : ℂ)‖ := by
      simpa using congrArg norm e''
    have hpos : 0 < ‖(χ g : ℂ)‖ := norm_pos_iff.2 (χ g).ne_zero
    have := mul_inv_cancel₀ hpos.ne'
    rw [hn] at this
    nlinarith
  · intro hχ
    refine ⟨inferInstance, inferInstance, inferInstance, fun _ _ _ => rfl, fun c m => ?_⟩
    apply VecG.hom_ext
    intro p q
    change VecG.mat (VecG.adjoint ((VecG.characterIso ω χ).inv.app c ▷ m)) p q =
      VecG.mat ((VecG.characterIso ω χ).hom.app c ▷ m) p q
    rw [VecG.mat_adjoint_apply, ← tensorHom_id, ← tensorHom_id]
    change star (VecG.mat ((VecG.characterIso ω χ).inv.app c) q.1 p.1 *
        VecG.mat (𝟙 m) q.2 p.2) =
      VecG.mat ((VecG.characterIso ω χ).hom.app c) p.1 q.1 * VecG.mat (𝟙 m) p.2 q.2
    rw [star_mul', VecG.mat_id, Matrix.one_apply, Matrix.one_apply]
    rw [(mat_characterIso ω χ c q.1 p.1).2, (mat_characterIso ω χ c p.1 q.1).1]
    by_cases h1 : p.1 = q.1
    · by_cases h2 : p.2 = q.2
      · rw [if_pos h1.symm, if_pos h1, if_pos h2.symm, if_pos h2, star_one, ← h1,
          Units.val_inv_eq_inv_val, star_inv₀, Complex.star_def]
        congr 1
        refine inv_eq_of_mul_eq_one_right ?_
        rw [Complex.conj_mul', hχ, Complex.ofReal_one, one_pow]
      · simp [h2, Ne.symm h2]
    · simp [h1, Ne.symm h1]

/-- Over a finite group every character gives a unitary module equivalence of the C*-fusion
category with itself. -/
theorem isUnitaryModuleEquivalence_twist_of_finite [Finite G] :
    ∀ S : (𝟭 (VecG ℂ ω)).LeftLinear (VecG ℂ ω), S = twistedLineator ω χ →
      @IsUnitaryModuleEquivalence (VecG ℂ ω) _ _ (VecG ℂ ω) _ _ _ _ _ (VecG ℂ ω) _ _ _ _ _
        (𝟭 (VecG ℂ ω)) S := by
  intro S hS
  refine (isUnitaryModuleEquivalence_twist_iff ω χ S hS).2 fun g => ?_
  have hn : orderOf g ≠ 0 := (orderOf_pos g).ne'
  have h1 : (χ g : ℂ) ^ orderOf g = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← map_pow, pow_orderOf_eq_one, map_one, Units.val_one]
  exact Complex.norm_eq_one_of_pow_eq_one h1 hn

/-- Non-example: for the character `n ↦ 2ⁿ` of the integers. -/
theorem not_isUnitaryModuleEquivalence_twist_two :
    ∀ S : (𝟭 (VecG ℂ (1 : mulCocycles₃ (Multiplicative ℤ) ℂˣ))).LeftLinear
        (VecG ℂ (1 : mulCocycles₃ (Multiplicative ℤ) ℂˣ)),
      S = twistedLineator 1 (zpowersHom ℂˣ (Units.mk0 2 two_ne_zero)) →
        ¬ @IsUnitaryModuleEquivalence (VecG ℂ (1 : mulCocycles₃ (Multiplicative ℤ) ℂˣ)) _ _
          (VecG ℂ (1 : mulCocycles₃ (Multiplicative ℤ) ℂˣ)) _ _ _ _ _
          (VecG ℂ (1 : mulCocycles₃ (Multiplicative ℤ) ℂˣ)) _ _ _ _ _ (𝟭 _) S := by
  intro S hS
  rw [isUnitaryModuleEquivalence_twist_iff _ _ S hS]
  intro h
  have h1 := h (Multiplicative.ofAdd 1)
  simp at h1

end Twist

section RightTensor

variable {G : Type} [Group G] (ω : mulCocycles₃ G ℂˣ) [VecG.IsUnitaryCocycle ω]

/-- The tensor product on the right is a unitary module equivalence exactly when it is an
equivalence. -/
theorem isUnitaryModuleEquivalence_tensorRight_iff (X : VecG ℂ ω) :
    @IsUnitaryModuleEquivalence (VecG ℂ ω) _ _ (VecG ℂ ω) _ _ _ _ _ (VecG ℂ ω) _ _ _ _ _
      (tensorRight X) (rightTensorLineator X) ↔ (tensorRight X).IsEquivalence := by
  refine ⟨fun h => h.2.2.1, fun h => ⟨inferInstance, ?_, h, fun Y Z f => ?_, fun c m => ?_⟩⟩
  · exact ⟨fun f r => MonoidalLinear.smul_whiskerRight r f X⟩
  · change (VecG.adjoint f) ▷ X = VecG.adjoint (f ▷ X)
    rw [← tensorHom_id, ← tensorHom_id, VecG.adjoint_tensorHom, VecG.adjoint_id]
  · change VecG.adjoint (α_ c m X).inv = (α_ c m X).hom
    rw [← VecG.adjoint_associator_hom, VecG.adjoint_adjoint]

/-- The line in degree `g` has the line in degree `g⁻¹` as inverse. -/
def singleTensorIso (g h : G) (e : g * h = 1) :
    VecG.single ℂ ω g ⊗ VecG.single ℂ ω h ≅ 𝟙_ (VecG ℂ ω) :=
  VecG.monoIso (Equiv.punitProd PUnit.{1}) (fun _ => e.symm) (fun _ => 1)

/-- The tensor product on the right with the line in degree `g` is an equivalence, so a unitary
module equivalence. -/
theorem isUnitaryModuleEquivalence_tensorRight_single (g : G) :
    @IsUnitaryModuleEquivalence (VecG ℂ ω) _ _ (VecG ℂ ω) _ _ _ _ _ (VecG ℂ ω) _ _ _ _ _
      (tensorRight (VecG.single ℂ ω g)) (rightTensorLineator _) := by
  rw [isUnitaryModuleEquivalence_tensorRight_iff]
  let E : VecG ℂ ω ≌ VecG ℂ ω :=
    CategoryTheory.Equivalence.mk (tensorRight (VecG.single ℂ ω g))
      (tensorRight (VecG.single ℂ ω g⁻¹))
      ((rightUnitorNatIso (VecG ℂ ω)).symm ≪≫
        (tensoringRight (VecG ℂ ω)).mapIso (singleTensorIso ω g g⁻¹ (mul_inv_cancel g)).symm ≪≫
          tensorRightTensor _ _)
      ((tensorRightTensor _ _).symm ≪≫
        (tensoringRight (VecG ℂ ω)).mapIso (singleTensorIso ω g⁻¹ g (inv_mul_cancel g)) ≪≫
          rightUnitorNatIso (VecG ℂ ω))
  exact E.isEquivalence_functor

/-- Non-example: the tensor product on the right with `δ₁ ⊕ δ₁`, which is not full. -/
theorem not_isUnitaryModuleEquivalence_tensorRight_unitSum :
    ¬ @IsUnitaryModuleEquivalence (VecG ℂ ω) _ _ (VecG ℂ ω) _ _ _ _ _ (VecG ℂ ω) _ _ _ _ _
      (tensorRight VecG.unitSum) (rightTensorLineator _) := by
  intro h
  have := h.2.2.1
  let U : VecG ℂ ω := 𝟙_ (VecG ℂ ω) ⊗ VecG.unitSum
  let pr : U ⟶ U := VecG.ofMat (fun p q => if p.2 = 0 ∧ q.2 = 0 then 1 else 0) fun p q hpq =>
    absurd rfl hpq
  obtain ⟨f, hf⟩ := (tensorRight (VecG.unitSum (ω := ω))).map_surjective
    (X := 𝟙_ (VecG ℂ ω)) (Y := 𝟙_ (VecG ℂ ω)) pr
  have e : ∀ i : Fin 2, VecG.mat f PUnit.unit PUnit.unit = if i = 0 then 1 else 0 := fun i => by
    have e1 := congrArg (fun φ : U ⟶ U => VecG.mat φ (PUnit.unit, i) (PUnit.unit, i)) hf
    have e2 : VecG.mat f PUnit.unit PUnit.unit * VecG.mat (𝟙 (VecG.unitSum (ω := ω))) i i =
        if i = 0 ∧ i = 0 then 1 else 0 := by
      refine Eq.trans ?_ e1
      change _ = VecG.mat (f ▷ VecG.unitSum (ω := ω)) (PUnit.unit, i) (PUnit.unit, i)
      rw [← tensorHom_id]
      rfl
    rw [VecG.mat_id_apply_self, mul_one] at e2
    exact e2.trans (by simp only [and_self])
  have e0 := e 0
  rw [e 1] at e0
  simp at e0

end RightTensor

section Weighted

variable {G : Type} [Group G] (ω : mulCocycles₃ G ℂˣ)

/-- Non-example: the identity functor from the conjugate transpose to the adjoint for the
rescaled inner products is an equivalence with identity lineators and is not a dagger functor. -/
theorem not_isUnitaryModuleEquivalence_id_weighted :
    ∀ d : DaggerCategory (VecG ℂ ω), d = VecG.weightedDaggerCategory ω →
      ¬ @IsUnitaryModuleEquivalence (VecG ℂ ω) _ _ (VecG ℂ ω) _ _ _ VecG.instDaggerCategory _
        (VecG ℂ ω) _ _ _ d _ (𝟭 (VecG ℂ ω)) leftLinearId := by
  rintro _ rfl
  exact fun h => VecG.weightedAdjoint_unitDiag_ne (h.2.2.2.1 (VecG.unitDiag (ω := ω))).symm

end Weighted

end TensorCat.UnitaryModuleEquivalenceSanity

end
