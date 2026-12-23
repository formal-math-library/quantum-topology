import Canon.RepresentationTheory.GeometricLanglands.Whittaker.Glued
import Mathlib.CategoryTheory.Category.ULift
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Adjunction

namespace LieAlgebra.GluedSanity

open scoped TensorProduct ChangeOfRings
open LieAlgebra LieModule.Cohomology CategoryTheory

noncomputable section

/-- The coordinate `φ = id` on `ℚ((t))`. -/
abbrev φ₀ : LaurentSeries ℚ ≃ₐ[ℚ] LaurentSeries ℚ := AlgEquiv.refl

/-- The cocycle of `ψ_x` for `𝔫 = ℚ`. -/
abbrev c₀ := twoCocycleComap (AbelianLie.lieHom (φ₀.toLinearMap.rTensor (ℚ × Module.Dual ℚ ℚ)))
  (nilHeisenbergCocycle ℚ ℚ)

/-- `ψ_x ⊕ ĥ_{0,x}` for `𝔫 = 𝔥 = ℚ`. -/
abbrev L₀ : Type := NilHeisenbergAt ℚ φ₀ ℚ × HeisenbergAtLevelZero ℚ φ₀ ℚ

/-- The congruence part at `N`. -/
abbrev S₀ (N : ℕ) : Submodule ℚ L₀ :=
  (NilHeisenbergAt.congruencePart ℚ φ₀ ℚ N).prod (HeisenbergAtLevelZero.congruencePart ℚ φ₀ ℚ N)

/-- Membership in `m_x^N`. -/
theorem mem_maxIdealPowAt {N : ℕ} {f : LaurentSeries ℚ} :
    f ∈ maxIdealPowAt ℚ φ₀ N ↔ ∀ n : ℤ, n < N → f.coeff n = 0 := by
  simp only [maxIdealPowAt, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.coe_comp,
    LinearEquiv.coe_coe, AlgEquiv.toLinearEquiv_refl, Function.comp_apply,
    LinearEquiv.refl_apply, HahnSeries.coeff.linearMap_apply, ZeroHom.toFun_eq_coe,
    AddMonoidHom.toZeroHom_coe, HahnSeries.coeff.addMonoidHom_apply]

/-- `tᴺ ∈ m_x^N`. -/
theorem single_mem (N : ℕ) :
    (HahnSeries.single (N : ℤ) (1 : ℚ) : LaurentSeries ℚ) ∈ maxIdealPowAt ℚ φ₀ N :=
  mem_maxIdealPowAt.2 fun _ hn => HahnSeries.coeff_single_of_ne hn.ne

/-- The element `tᴺ ⊗ p` of `ψ_x`. -/
def nElt (N : ℕ) (p : ℚ × Module.Dual ℚ ℚ) : NilHeisenbergAt ℚ φ₀ ℚ :=
  ofProd c₀ ((AbelianLie.equiv ℚ _).symm (HahnSeries.single (N : ℤ) (1 : ℚ) ⊗ₜ p), 0)

/-- The element `tᴺ ⊗ 1` of `ĥ_{0,x}`. -/
def hElt (N : ℕ) : HeisenbergAtLevelZero ℚ φ₀ ℚ :=
  ofProd _ (HahnSeries.single (N : ℤ) (1 : ℚ) ⊗ₜ (AbelianLie.equiv ℚ ℚ).symm 1, 0)

/-- `(0, tᴺ ⊗ 1) ∈ S₀ N`. -/
theorem hElt_mem (N : ℕ) : ((0 : NilHeisenbergAt ℚ φ₀ ℚ), hElt N) ∈ S₀ N :=
  Submodule.mem_prod.2 ⟨Submodule.zero_mem _, Submodule.mem_comap.2 (Submodule.mem_prod.2
    ⟨⟨⟨_, single_mem N⟩ ⊗ₜ (AbelianLie.equiv ℚ ℚ).symm 1, by rw [LinearMap.rTensor_tmul]; rfl⟩,
      Submodule.zero_mem _⟩)⟩

/-- The `K_x ⊗ (𝔫 × 𝔫*)`-component of the `ψ_x`-part. -/
def psiFst : L₀ →ₗ[ℚ] LaurentSeries ℚ ⊗[ℚ] (ℚ × Module.Dual ℚ ℚ) :=
  (AbelianLie.equiv ℚ _).toLinearMap ∘ₗ LinearMap.fst ℚ _ _ ∘ₗ
    ((ofProd c₀).symm.linearEquiv ℚ).toLinearMap ∘ₗ LinearMap.fst ℚ _ _

/-- The `ĥ_{0,x}`-part, `(K_x ⊗ 𝔥) × k` read as `ℚ((t)) × ℚ`. -/
def hSnd : L₀ →ₗ[ℚ] LaurentSeries ℚ × ℚ :=
  LinearMap.prodMap ((TensorProduct.rid ℚ (LaurentSeries ℚ)).toLinearMap ∘ₗ
      (AbelianLie.equiv ℚ ℚ).toLinearMap.lTensor _)
    (TrivialLieModule.equiv ℚ _ ℚ).toLinearMap ∘ₗ
    ((ofProd _).symm.linearEquiv ℚ).toLinearMap ∘ₗ LinearMap.snd ℚ _ _

/-- Brackets have no `K_x ⊗ (𝔫 × 𝔫*)`-component. -/
theorem psiFst_lie (x y : L₀) : psiFst ⁅x, y⁆ = 0 := rfl

set_option maxSynthPendingDepth 3 in
/-- A negated two-cocycle evaluates to the negated value. -/
theorem twoCocycle_neg_apply {R L M : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M]
    (c : twoCocycle R L M) (x y : L) :
    ((-c : twoCocycle R L M) : L →ₗ[R] L →ₗ[R] M) x y = -(c : L →ₗ[R] L →ₗ[R] M) x y := rfl

/-- `ĥ_{0,x}` is abelian (its cocycle vanishes at `κ = 0`). -/
theorem heis_lie (x y : HeisenbergAtLevelZero ℚ φ₀ ℚ) : ⁅x, y⁆ = 0 := by
  rw [bracket_ofTwoCocycle, ← of_zero]
  congr 1
  refine Prod.ext ?_ ?_
  · change ⁅((ofProd _).symm x).1, ((ofProd _).symm y).1⁆ = 0
    generalize ((ofProd _).symm x).1 = a
    generalize ((ofProd _).symm y).1 = b
    induction a using TensorProduct.induction_on with
    | zero => exact zero_lie b
    | add a a' ha ha' => rw [add_lie, ha, ha', add_zero]
    | tmul f u =>
      induction b using TensorProduct.induction_on with
      | zero => exact lie_zero _
      | add b b' hb hb' => rw [lie_add, hb, hb', add_zero]
      | tmul g w =>
        exact (ExtendScalars.bracket_tmul ℚ _ _ _ f g u w).trans (TensorProduct.tmul_zero _ _)
  · have h0 : (LaurentSeries.residuePairing ℚ).tmul
        (0 : LinearMap.BilinForm ℚ (AbelianLie ℚ)) = 0 := by
      rw [LinearMap.BilinForm.tmul, TensorProduct.tmul_zero, map_zero]
    change _ + _ - _ = (0 : ℚ)
    generalize ((ofProd _).symm x).1 = a
    generalize ((ofProd _).symm y).1 = b
    simp only [pointKacMoodyCocycle, twoCocycleComap, kacMoodyCocycle, neg_zero, h0,
      twoCocycle_neg_apply, LinearMap.compl₁₂_apply, LinearMap.compr₂_apply,
      LinearMap.zero_apply, map_zero, trivial_lie_zero]
    exact (sub_zero _).trans (add_zero _)

/-- Brackets have no `ĥ_{0,x}`-component. -/
theorem hSnd_lie (x y : L₀) : hSnd ⁅x, y⁆ = 0 := by
  have h : (⁅x, y⁆ : L₀).2 = ⁅x.2, y.2⁆ := rfl
  simp only [hSnd, LinearMap.comp_apply, LinearMap.snd_apply, h, heis_lie, map_zero]

/-- A linear map `L → ℚ((t))` killing brackets. -/
structure LieChar (L : Type) [LieRing L] [LieAlgebra ℚ L] where
  /-- The map. -/
  toFun : L →ₗ[ℚ] LaurentSeries ℚ
  /-- It kills brackets. -/
  map_lie : ∀ x y : L, toFun ⁅x, y⁆ = 0

/-- `ℚ((t))` with `x` acting by multiplication by `χ x`. -/
def MulLine {L : Type} [LieRing L] [LieAlgebra ℚ L] (_χ : LieChar L) : Type := LaurentSeries ℚ

instance {L : Type} [LieRing L] [LieAlgebra ℚ L] (χ : LieChar L) : AddCommGroup (MulLine χ) :=
  inferInstanceAs (AddCommGroup (LaurentSeries ℚ))

instance {L : Type} [LieRing L] [LieAlgebra ℚ L] (χ : LieChar L) : LieRingModule L (MulLine χ) where
  bracket x m := χ.toFun x * @id (LaurentSeries ℚ) m
  add_lie x y m := by
    change χ.toFun (x + y) * @id (LaurentSeries ℚ) m =
      χ.toFun x * @id (LaurentSeries ℚ) m + χ.toFun y * @id (LaurentSeries ℚ) m
    rw [map_add, add_mul]
  lie_add x m m' := mul_add (χ.toFun x) (@id (LaurentSeries ℚ) m) m'
  leibniz_lie x y m := by
    change χ.toFun x * (χ.toFun y * @id (LaurentSeries ℚ) m) =
      χ.toFun ⁅x, y⁆ * @id (LaurentSeries ℚ) m + χ.toFun y * (χ.toFun x * @id (LaurentSeries ℚ) m)
    rw [χ.map_lie, zero_mul, zero_add, mul_left_comm]

/-- `MulLine χ` is smooth if `χ` vanishes on `S₀ N`. -/
theorem isSmooth_mulLine {χ : LieChar L₀} (N : ℕ) (h : ∀ x ∈ S₀ N, χ.toFun x = 0) :
    IsSmoothHeisenbergSumModule ℚ φ₀ ℚ ℚ (MulLine χ) := fun v =>
  ⟨N, fun x hx => by
    change χ.toFun x * @id (LaurentSeries ℚ) v = 0
    rw [h x hx, zero_mul]⟩

/-- `MulLine χ` is not smooth if `χ` vanishes on no `S₀ N`. -/
theorem not_isSmooth_mulLine {χ : LieChar L₀} (h : ∀ N : ℕ, ∃ x ∈ S₀ N, χ.toFun x ≠ 0) :
    ¬ IsSmoothHeisenbergSumModule ℚ φ₀ ℚ ℚ (MulLine χ) := fun hs => by
  obtain ⟨N, hN⟩ := hs (1 : LaurentSeries ℚ)
  obtain ⟨x, hx, hne⟩ := h N
  have h1 : χ.toFun x * @id (LaurentSeries ℚ) 1 = 0 := hN x hx
  rw [id, mul_one] at h1
  exact hne h1

/-- The character `x ↦ (coefficient of t⁰ in the 𝔥-part) + (central ĥ-coordinate)`. -/
def coeffZeroChar : LieChar L₀ where
  toFun := Algebra.linearMap ℚ (LaurentSeries ℚ) ∘ₗ
    ((HahnSeries.coeff.linearMap (0 : ℤ) : LaurentSeries ℚ →ₗ[ℚ] ℚ) ∘ₗ
      LinearMap.fst ℚ _ ℚ ∘ₗ hSnd + LinearMap.snd ℚ _ ℚ ∘ₗ hSnd)
  map_lie x y := by simp only [LinearMap.comp_apply, LinearMap.add_apply, hSnd_lie, map_zero,
    add_zero]

/-- The character `x ↦` the `𝔥`-part of `x` in `ℚ((t))`. -/
def cartanChar : LieChar L₀ where
  toFun := LinearMap.fst ℚ _ ℚ ∘ₗ hSnd
  map_lie x y := by simp only [LinearMap.comp_apply, hSnd_lie, LinearMap.fst_apply, Prod.fst_zero]

/-- The character `x ↦ g` applied to the `𝔫 × 𝔫*`-part of `x`, read in `ℚ((t))`. -/
def psiChar (g : ℚ × Module.Dual ℚ ℚ →ₗ[ℚ] ℚ) : LieChar L₀ where
  toFun := (TensorProduct.rid ℚ (LaurentSeries ℚ)).toLinearMap ∘ₗ g.lTensor _ ∘ₗ psiFst
  map_lie x y := by simp only [LinearMap.comp_apply, psiFst_lie, map_zero]

/-- `psiChar g` does not vanish at `tᴺ ⊗ p` when `g p = 1`. -/
theorem psiChar_nElt (g : ℚ × Module.Dual ℚ ℚ →ₗ[ℚ] ℚ) (N : ℕ) (p : ℚ × Module.Dual ℚ ℚ)
    (hp : g p = 1) : (psiChar g).toFun (nElt N p, 0) ≠ 0 := by
  have h : psiFst (nElt N p, 0) = HahnSeries.single (N : ℤ) (1 : ℚ) ⊗ₜ p := rfl
  simp only [psiChar, LinearMap.comp_apply, h, LinearMap.lTensor_tmul, LinearEquiv.coe_coe,
    TensorProduct.rid_tmul, hp, one_smul]
  exact HahnSeries.single_ne_zero one_ne_zero

/-- The trivial module `ℚ` (every element acting by `0`) is smooth.
Catalogue: rt-def-smooth-module-2. -/
theorem isSmooth_trivial :
    IsSmoothHeisenbergSumModule ℚ φ₀ ℚ ℚ (TrivialLieModule ℚ L₀ ℚ) :=
  fun v => ⟨0, fun x _ => trivial_lie_zero _ _ x v⟩

/-- The line on which `x` acts by the `t⁰`-coefficient of its `𝔥`-part plus its central
`ĥ_{0,x}`-coordinate is smooth (killed by the congruence part at `N = 1`, not at `N = 0`).
Catalogue: rt-def-smooth-module-2. -/
theorem isSmooth_coeffZeroChar :
    IsSmoothHeisenbergSumModule ℚ φ₀ ℚ ℚ (MulLine coeffZeroChar) := by
  have h0 (p : maxIdealPowAt ℚ φ₀ 1 ⊗[ℚ] AbelianLie ℚ) : ((TensorProduct.rid ℚ (LaurentSeries ℚ))
      ((AbelianLie.equiv ℚ ℚ).toLinearMap.lTensor _
        ((maxIdealPowAt ℚ φ₀ 1).subtype.rTensor (AbelianLie ℚ) p))).coeff 0 = 0 := by
    induction p using TensorProduct.induction_on with
    | zero => simp only [map_zero, HahnSeries.coeff_zero]
    | add a b ha hb => simp only [map_add, HahnSeries.coeff_add, ha, hb, add_zero]
    | tmul a c =>
      have ha : ∀ n : ℤ, n < ((1 : ℕ) : ℤ) → (a : LaurentSeries ℚ).coeff n = 0 := by
        have h := a.2
        simp only [maxIdealPowAt, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.coe_comp,
          LinearEquiv.coe_coe, AlgEquiv.toLinearEquiv_refl, Function.comp_apply,
          LinearEquiv.refl_apply, HahnSeries.coeff.linearMap_apply, ZeroHom.toFun_eq_coe,
          AddMonoidHom.toZeroHom_coe, HahnSeries.coeff.addMonoidHom_apply] at h
        exact h
      rw [LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, TensorProduct.rid_tmul,
        HahnSeries.coeff_smul, Submodule.subtype_apply, ha 0 (by norm_num), smul_zero]
  refine isSmooth_mulLine 1 fun x hx => ?_
  obtain ⟨⟨p, hp⟩, hc⟩ := Submodule.mem_prod.1 (Submodule.mem_comap.1 (Submodule.mem_prod.1 hx).2)
  have hc' : (hSnd x).2 = 0 :=
    (congrArg (TrivialLieModule.equiv ℚ _ ℚ) ((Submodule.mem_bot ℚ).1 hc)).trans (map_zero _)
  have hp' : (hSnd x).1 = (TensorProduct.rid ℚ (LaurentSeries ℚ))
      ((AbelianLie.equiv ℚ ℚ).toLinearMap.lTensor _
        ((maxIdealPowAt ℚ φ₀ 1).subtype.rTensor (AbelianLie ℚ) p)) := by
    rw [hp]; rfl
  simp only [coeffZeroChar, LinearMap.comp_apply, LinearMap.add_apply, LinearMap.fst_apply,
    LinearMap.snd_apply, HahnSeries.coeff.linearMap_apply, hp', hc', add_zero]
  exact (congrArg (Algebra.linearMap ℚ (LaurentSeries ℚ)) (h0 p)).trans (map_zero _)

/-- The module `ℚ((t))` on which `x` acts by multiplication by its `𝔥`-part is not smooth: `tᴺ ⊗ 1`
moves `1` for every `N`.
Catalogue: rt-def-smooth-module-2. -/
theorem not_isSmooth_cartanChar :
    ¬ IsSmoothHeisenbergSumModule ℚ φ₀ ℚ ℚ (MulLine cartanChar) :=
  not_isSmooth_mulLine fun N => ⟨_, hElt_mem N, by
    change (TensorProduct.rid ℚ (LaurentSeries ℚ)) ((AbelianLie.equiv ℚ ℚ).toLinearMap.lTensor _
      (HahnSeries.single (N : ℤ) (1 : ℚ) ⊗ₜ (AbelianLie.equiv ℚ ℚ).symm 1)) ≠ 0
    simp only [LinearMap.lTensor_tmul, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply,
      TensorProduct.rid_tmul, one_smul]
    exact HahnSeries.single_ne_zero one_ne_zero⟩

/-- The modules `ℚ((t))` on which `x` acts by multiplication by its `𝔫`-part, resp. by its
`𝔫*`-part evaluated at `1`, are not smooth.
Catalogue: rt-def-smooth-module-2. -/
theorem not_isSmooth_psiChar :
    ¬ IsSmoothHeisenbergSumModule ℚ φ₀ ℚ ℚ (MulLine (psiChar (LinearMap.fst ℚ ℚ _))) ∧
    ¬ IsSmoothHeisenbergSumModule ℚ φ₀ ℚ ℚ
      (MulLine (psiChar ((LinearMap.applyₗ (1 : ℚ) : Module.Dual ℚ ℚ →ₗ[ℚ] ℚ) ∘ₗ
        LinearMap.snd ℚ ℚ _))) := by
  have hmem (N : ℕ) (p : ℚ × Module.Dual ℚ ℚ) :
      (nElt N p, (0 : HeisenbergAtLevelZero ℚ φ₀ ℚ)) ∈ S₀ N :=
    Submodule.mem_prod.2 ⟨Submodule.mem_comap.2 (Submodule.mem_prod.2
      ⟨Submodule.mem_comap.2 ⟨⟨_, single_mem N⟩ ⊗ₜ p, by rw [LinearMap.rTensor_tmul]; rfl⟩,
        Submodule.zero_mem _⟩), Submodule.zero_mem _⟩
  exact ⟨not_isSmooth_mulLine fun N => ⟨_, hmem N (1, 0), psiChar_nElt _ N _ rfl⟩,
    not_isSmooth_mulLine fun N => ⟨_, hmem N (0, LinearMap.id), psiChar_nElt _ N _ rfl⟩⟩

end

end LieAlgebra.GluedSanity

namespace CategoryTheory.GluedSanity

universe u w' w₁'

open scoped TensorProduct ChangeOfRings
open Bicategory

/-- The constant prestack `Bℤ`, `R ↦ B(ℤ)`. -/
abbrev bInt : LocallyDiscrete (CommAlgCat.{0} ℚ) ⥤ᵖ Cat.{0, 0} :=
  ((Functor.const _).obj (Cat.of (SingleObj (Multiplicative ℤ)))).toPseudofunctor'

/-- The constant prestack `Bℤ` over `ℚ`, pointed by its object (an `H₂` with `A = Aut(1) = ℤ`).
Catalogue: rt-con-looped-pairing-associated-line-bundles-la-h1. -/
def bIntPointed : PointedPrestack.{0, 0, 0} ℚ where
  toPseudofunctor := bInt
  one _ := SingleObj.star (Multiplicative ℤ)
  mapOne _ := Iso.refl _
  mapOne_id _ := by ext; rfl
  mapOne_comp _ _ := by ext; rfl

/-- For the constant pointed prestack `Bℤ`, the pull-back `A(R) → A(S)` on `A = Aut(1) = ℤ` is the
identity.
Catalogue: rt-con-looped-pairing-associated-line-bundles-la-h1. -/
theorem unitAutMap_bIntPointed {R S : CommAlgCat.{0} ℚ} (f : R ⟶ S)
    (a : Aut (bIntPointed.one R)) : bIntPointed.unitAutMap f a = a := by
  ext
  exact (Category.id_comp _).trans (Category.comp_id _)

/-- The automorphism of the object of `B(ℤ)` given by `n`. -/
def intAut (R : CommAlgCat.{0} ℚ) (n : Multiplicative ℤ) : Aut (bIntPointed.one R) where
  hom := (n : SingleObj.star (Multiplicative ℤ) ⟶ SingleObj.star _)
  inv := (@id (Multiplicative ℤ) n⁻¹ : SingleObj.star (Multiplicative ℤ) ⟶ SingleObj.star _)
  hom_inv_id := inv_mul_cancel n
  inv_hom_id := mul_inv_cancel n

/-- The point `1 ∈ ℤ = A` of `A = Aut(1)` for `H₂ = Bℤ`: in every `R`, the generator of `ℤ` as an
automorphism of the object of `B(ℤ)`.
Catalogue: rt-con-looped-pairing-associated-line-bundles-la-h1. -/
def generatorPoint : bIntPointed.UnitAutPoint where
  aut R := intAut R (Multiplicative.ofAdd 1)
  map_aut f := unitAutMap_bIntPointed f _

/-- `zpowersHom` is multiplicative in the base. -/
theorem zpowersHom_mul (M : Type) [CommGroup M] (x y : M) (g : Multiplicative ℤ) :
    zpowersHom M (x * y) g = zpowersHom M x g * zpowersHom M y g := by
  simp only [zpowersHom_apply, mul_zpow]

section Poincare

noncomputable section

/-- An `eqToIso` between functors into `B M` has identity components. -/
theorem toNatIso_eqToIso_app_singleObj {C : Cat.{0, 0}} {M : Type} [Monoid M]
    {F G : C ⟶ Cat.of (SingleObj M)} (h : F = G) (X : C) :
    ((Cat.Hom.toNatIso (eqToIso h)).app X).hom = (1 : M) := by
  subst h; rfl

/-- The functor `R ↦ B(Rˣ)` (the one-object groupoid of units) on `CommAlgCat ℚ`. -/
def unitsCat : CommAlgCat.{0} ℚ ⥤ Cat.{0, 0} where
  obj R := Cat.of (SingleObj Rˣ)
  map f := (SingleObj.mapHom _ _ (Units.map f.hom.toRingHom.toMonoidHom)).toCatHom
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The pointed prestack `B𝔾ₘ`: `R ↦ B(Rˣ)`, pointed by its object, so `A = Aut(1) = 𝔾ₘ`.
Catalogue: rt-con-looped-pairing-associated-line-bundles-la-h1. -/
def bGm : PointedPrestack.{0, 0, 0} ℚ where
  toPseudofunctor := unitsCat.toPseudofunctor'
  one R := (SingleObj.star Rˣ : SingleObj Rˣ)
  mapOne _ := Iso.refl _
  mapOne_id _ := Iso.ext (toNatIso_eqToIso_app_singleObj _ _).symm
  mapOne_comp {_ _ T} f g := by
    apply Iso.ext
    change (1 : Tˣ) = (1 * Units.map g.hom.toRingHom.toMonoidHom 1) * _
    rw [one_mul, map_one]
    exact (mul_one (1 : Tˣ)).symm

/-- For `B𝔾ₘ` the pull-back `A(R) → A(S)` is `Units.map f`. -/
theorem unitAutMap_bGm {R S : CommAlgCat.{0} ℚ} (f : R ⟶ S) (a : Aut (bGm.one R)) :
    (bGm.unitAutMap f a).hom =
      (Units.map f.hom.toRingHom.toMonoidHom (show Rˣ from a.hom) : Sˣ) := by
  change (1 * (Units.map f.hom.toRingHom.toMonoidHom (show Rˣ from a.hom)) * 1 : Sˣ) = _
  rw [one_mul, mul_one]

attribute [local instance] uliftCategory

/-- `Bℤ`, lifted to `Type 1`. -/
abbrev BZ : Type 1 := ULift.{1} (SingleObj (Multiplicative ℤ))

/-- The constant prestack `Bℤ` over `CommAlgCat ℚ`, with values in `Cat.{0, 1}`. -/
abbrev bZ : LocallyDiscrete (CommAlgCat.{0} ℚ) ⥤ᵖ Cat.{0, 1} :=
  ((Functor.const _).obj (Cat.of BZ)).toPseudofunctor'

/-- `Rˣ` acting on the free module `R` by multiplication. -/
def unitsEnd (R : CommAlgCat.{0} ℚ) : Rˣ →* End (ModuleCat.of R R) where
  toFun u := ModuleCat.ofHom ((u : R) • LinearMap.id)
  map_one' := ModuleCat.hom_ext (LinearMap.ext fun _ => by
    simp only [Units.val_one, one_smul, ModuleCat.ofHom_id, ModuleCat.hom_id, LinearMap.id_coe,
      id_eq, End.one_def])
  map_mul' u v := ModuleCat.hom_ext (LinearMap.ext fun _ => by
    simp only [End.mul_def, ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom,
      LinearMap.smul_apply, LinearMap.id_apply, Units.val_mul, smul_eq_mul]
    ring)

/-- The trivial line `R` with monodromy: `B(Rˣ) ⥤ pt/𝔾ₘ(R)`, `u ↦ (u · -)`. -/
def lineAct (R : CommAlgCat.{0} ℚ) : SingleObj Rˣ ⥤ (lineBundlePrestack ℚ).obj (.mk R) :=
  Core.functorToCore (ObjectProperty.lift _ (SingleObj.functor (unitsEnd R))
    (fun _ => (inferInstance : Module.Invertible R R)))

/-- `Bℤ ⥤ B(Rˣ)`, `n ↦ uⁿ`. -/
def zpowF (R : CommAlgCat.{0} ℚ) (u : Rˣ) : BZ ⥤ SingleObj Rˣ :=
  ULift.downFunctor ⋙ SingleObj.mapHom _ _ (zpowersHom Rˣ u)

/-- The looped Poincaré pairing at `R`: `L_u` on `Bℤ` is the line `R` with monodromy `u`. -/
def pair (R : CommAlgCat.{0} ℚ) (a : Aut (bGm.one R)) :
    bZ.obj (.mk R) ⟶ (lineBundlePrestack ℚ).obj (.mk R) :=
  (zpowF R (show Rˣ from a.hom) ⋙ lineAct R).toCatHom

/-- `L_{uv} ≅ L_u ⊗ L_v`, by `R ≅ R ⊗_R R`. -/
def pairMul (R : CommAlgCat.{0} ℚ) (a b : Aut (bGm.one R)) :
    (pair R (a * b)).toFunctor ⋙ lineBundleInclusion R ≅
      ((pair R a).toFunctor ⋙ lineBundleInclusion R).prod'
        ((pair R b).toFunctor ⋙ lineBundleInclusion R) ⋙ MonoidalCategory.tensor _ :=
  NatIso.ofComponents (fun _ => (MonoidalCategory.leftUnitor (ModuleCat.of R R)).symm)
    (fun {x y} n => by
    ext
    change ((1 : R) ⊗ₜ[R] (((show Rˣ from a.hom) * (show Rˣ from b.hom)) ^
        Multiplicative.toAdd (show Multiplicative ℤ from n) • (1 : R)) : R ⊗[R] R) =
      ((show Rˣ from a.hom) ^ Multiplicative.toAdd (show Multiplicative ℤ from n) • (1 : R)) ⊗ₜ[R]
        ((show Rˣ from b.hom) ^ Multiplicative.toAdd (show Multiplicative ℤ from n) • (1 : R))
    rw [mul_zpow, mul_smul, TensorProduct.tmul_smul, TensorProduct.smul_tmul',
      TensorProduct.smul_tmul])

/-- The underlying commutative ring of a `ℚ`-algebra. -/
abbrev RC (R : CommAlgCat.{0} ℚ) : CommRingCat.{0} := (forget₂ (CommAlgCat.{0} ℚ) CommRingCat).obj R

/-- The underlying ring map of a `ℚ`-algebra map. -/
abbrev φ {R S : CommAlgCat.{0} ℚ} (f : R ⟶ S) : RC R →+* RC S :=
  ((forget₂ (CommAlgCat.{0} ℚ) CommRingCat).map f).hom

/-- Maps out of the free module of rank one agree if they agree at `1`. -/
theorem ext_one {S : CommAlgCat.{0} ℚ} {N : ModuleCat (RC S)}
    {g h : ModuleCat.of (RC S) (RC S) ⟶ N} (e : g (1 : RC S) = h (1 : RC S)) : g = h :=
  ModuleCat.hom_ext (LinearMap.ext_ring e)

/-- The unit `S → S ⊗_R R` of base change sends `s` to `s ⊗ 1`. -/
theorem ε_apply {R S : CommAlgCat.{0} ℚ} (f : R ⟶ S) (s : RC S) :
    (Functor.LaxMonoidal.ε (ModuleCat.extendScalars (φ f))) s =
      (s ⊗ₜ[RC R, φ f] (1 : RC R) :
        (ModuleCat.extendScalars (φ f)).obj (ModuleCat.of (RC R) (RC R))) :=
  rfl

/-- `f^* L_a ≅ L_{f^* a}`, by `S ≅ S ⊗_R R`. -/
def natIso {R S : CommAlgCat.{0} ℚ} (f : R ⟶ S) (a : Aut (bGm.one R)) (b : Aut (bGm.one S))
    (h : bGm.unitAutMap f a = b) :
    bZ.map f.toLoc ≫ pair S b ≅ pair R a ≫ (lineBundlePrestack ℚ).map f.toLoc :=
  Cat.Hom.isoMk (NatIso.ofComponents (fun _ => Core.isoMk (ObjectProperty.isoMk _
    (Functor.Monoidal.εIso (ModuleCat.extendScalars (φ f))))) (fun {x y} n => by
      apply Core.hom_ext
      apply ObjectProperty.hom_ext
      apply ext_one
      change (Functor.LaxMonoidal.ε (ModuleCat.extendScalars (φ f)))
          (((show Sˣ from b.hom) ^ Multiplicative.toAdd (show Multiplicative ℤ from n) : Sˣ) •
            (1 : RC S)) =
        (ModuleCat.extendScalars (φ f)).map ((unitsEnd R)
          ((show Rˣ from a.hom) ^ Multiplicative.toAdd (show Multiplicative ℤ from n)))
          ((Functor.LaxMonoidal.ε (ModuleCat.extendScalars (φ f))) (1 : RC S))
      rw [ε_apply, ε_apply]
      erw [ModuleCat.ExtendScalars.map_tmul]
      subst h
      change (((show Sˣ from (bGm.unitAutMap f a).hom) ^ Multiplicative.toAdd
          (show Multiplicative ℤ from n) : Sˣ) • (1 : RC S)) ⊗ₜ[RC R, φ f] (1 : RC R) =
        (1 : RC S) ⊗ₜ[RC R, φ f] ((((show Rˣ from a.hom) ^ Multiplicative.toAdd
          (show Multiplicative ℤ from n) : Rˣ) : RC R) • (1 : RC R))
      rw [unitAutMap_bGm, ← map_zpow]
      exact TensorProduct.smul_tmul (R := RC R) (R' := RC R)
        (M := (ModuleCat.restrictScalars (φ f)).obj (ModuleCat.of (RC S) (RC S)))
        (N := RC R) _ (1 : RC S) (1 : RC R)))

/-- An `eqToHom` endomorphism of a module acts as the identity. -/
theorem eqToHom_apply_self {A : CommRingCat.{0}} {M : ModuleCat.{0} A} (h : M = M) (x : M) :
    eqToHom h x = x := by
  simp only [eqToHom_refl, ModuleCat.hom_id, LinearMap.id_coe, id_eq]

/-- The underlying module of a point of `pt/𝔾ₘ`. -/
abbrev und {R : CommAlgCat.{0} ℚ} (y : (lineBundlePrestack ℚ).obj (.mk R)) : ModuleCat (RC R) :=
  y.of.obj

/-- The unitor of `pt/𝔾ₘ` sends `1 ⊗ m` to `m`. -/
theorem lb_mapId_apply (R : CommAlgCat.{0} ℚ) (y : (lineBundlePrestack ℚ).obj (.mk R))
    (m : und y) :
    (show (ModuleCat.extendScalars (φ (𝟙 R))).obj (und y) ⟶ und y from
      (((lineBundlePrestack ℚ).mapId (.mk R)).hom.toNatTrans.app y).iso.hom.hom)
      ((1 : RC R) ⊗ₜ[RC R, φ (𝟙 R)] m : (ModuleCat.extendScalars (φ (𝟙 R))).obj (und y)) = m := by
  change ((ModuleCat.extendScalarsId (RC R)).hom.app (und y))
    ((show (ModuleCat.extendScalars (φ (𝟙 R))).obj (und y) ⟶
        (ModuleCat.extendScalars (RingHom.id (RC R))).obj (und y) from
      (CommRingCat.moduleCatExtendScalarsPseudofunctor.map₂
      ((forget₂ (CommAlgCat.{0} ℚ) CommRingCat.{0}).toPseudofunctor.mapId
        (.mk R)).hom).toNatTrans.app
        (und y)) ((1 : RC R) ⊗ₜ[RC R, φ (𝟙 R)] m)) = m
  rw [Pseudofunctor.map₂_app_locallyDiscrete]
  erw [eqToHom_apply_self]
  exact ModuleCat.extendScalarsId_hom_app_one_tmul _ _

/-- The right side of `naturality_id` is the identity, objectwise. -/
theorem rhs_id (R : CommAlgCat.{0} ℚ) (a : Aut (bGm.one R)) (x : bZ.obj (.mk R)) :
    (((bZ.mapId (.mk R)).hom ▷ pair R a ≫ (λ_ (pair R a)).hom ≫ (ρ_ (pair R a)).inv).toNatTrans.app
      x) = 𝟙 _ := by
  change (pair R a).toFunctor.map (𝟙 x) ≫ 𝟙 _ ≫ 𝟙 _ = 𝟙 _
  rw [CategoryTheory.Functor.map_id, Category.id_comp, Category.id_comp]

/-- Extension of scalars along a `ℚ`-algebra map. -/
def ext' {R S : CommAlgCat.{0} ℚ} (f : R ⟶ S) (M : ModuleCat (RC R)) : ModuleCat (RC S) :=
  (ModuleCat.extendScalars (φ f)).obj M

/-- The element `s ⊗ m` of an extension of scalars. -/
def tm {R S : CommAlgCat.{0} ℚ} (f : R ⟶ S) {M : ModuleCat (RC R)} (s : RC S) (m : M) :
    ext' f M :=
  (s ⊗ₜ[RC R, φ f] m : (ModuleCat.extendScalars (φ f)).obj M)

/-- The compositor of `pt/𝔾ₘ` sends `1 ⊗ m` to `1 ⊗ (1 ⊗ m)`. -/
theorem lb_mapComp_apply {R S T : CommAlgCat.{0} ℚ} (f : R ⟶ S) (g : S ⟶ T)
    (y : (lineBundlePrestack ℚ).obj (.mk R)) (m : und y) :
    (show (ModuleCat.extendScalars (φ (f ≫ g))).obj (und y) ⟶
        (ModuleCat.extendScalars (φ g)).obj ((ModuleCat.extendScalars (φ f)).obj (und y)) from
      (((lineBundlePrestack ℚ).mapComp f.toLoc g.toLoc).hom.toNatTrans.app y).iso.hom.hom)
      ((1 : RC T) ⊗ₜ[RC R, φ (f ≫ g)] m : (ModuleCat.extendScalars (φ (f ≫ g))).obj (und y)) =
      tm g (1 : RC T) (tm f (1 : RC S) m) := by
  change ((ModuleCat.extendScalarsComp (φ f) (φ g)).hom.app (und y))
    ((show (ModuleCat.extendScalars (φ (f ≫ g))).obj (und y) ⟶
        (ModuleCat.extendScalars ((φ g).comp (φ f))).obj (und y) from
      (CommRingCat.moduleCatExtendScalarsPseudofunctor.map₂
      ((forget₂ (CommAlgCat.{0} ℚ) CommRingCat.{0}).toPseudofunctor.mapComp f.toLoc
        g.toLoc).hom).toNatTrans.app (und y)) ((1 : RC T) ⊗ₜ[RC R, φ (f ≫ g)] m)) = _
  rw [Pseudofunctor.map₂_app_locallyDiscrete]
  erw [eqToHom_apply_self]
  exact ModuleCat.extendScalarsComp_hom_app_one_tmul _ _ _ _

/-- The right side of `naturality_comp`, objectwise. -/
theorem rhs_comp {R S T : CommAlgCat.{0} ℚ} (f : R ⟶ S) (g : S ⟶ T) (a : Aut (bGm.one R))
    (b : Aut (bGm.one S)) (c : Aut (bGm.one T)) (hab : bGm.unitAutMap f a = b)
    (hbc : bGm.unitAutMap g b = c) (x : bZ.obj (.mk R)) :
    ((bZ.mapComp f.toLoc g.toLoc).hom ▷ pair T c ≫ (α_ _ _ _).hom ≫
        bZ.map f.toLoc ◁ (natIso g b c hbc).hom ≫ (α_ _ _ _).inv ≫
        (natIso f a b hab).hom ▷ (lineBundlePrestack ℚ).map g.toLoc ≫
          (α_ _ _ _).hom).toNatTrans.app x =
      (natIso g b c hbc).hom.toNatTrans.app x ≫
        ((lineBundlePrestack ℚ).map g.toLoc).toFunctor.map
          ((natIso f a b hab).hom.toNatTrans.app x) := by
  change (pair T c).toFunctor.map (𝟙 x) ≫ 𝟙 _ ≫ (natIso g b c hbc).hom.toNatTrans.app x ≫ 𝟙 _ ≫
    ((lineBundlePrestack ℚ).map g.toLoc).toFunctor.map ((natIso f a b hab).hom.toNatTrans.app x) ≫
      𝟙 _ = _
  erw [CategoryTheory.Functor.map_id]
  simp only [Category.id_comp, Category.comp_id]
  rfl

/-- The unit line `R ∈ pt/𝔾ₘ(R)`. -/
abbrev unitLine (R : CommAlgCat.{0} ℚ) : (lineBundlePrestack ℚ).obj (.mk R) :=
  (lineAct R).obj (SingleObj.star _)

/-- `f^* R ≅ S`, the inverse of the unit `S → S ⊗_R R` of base change. -/
def unitLineIso {R S : CommAlgCat.{0} ℚ} (f : R ⟶ S) :
    ((lineBundlePrestack ℚ).map f.toLoc).toFunctor.obj (unitLine R) ≅ unitLine S :=
  Core.isoMk (ObjectProperty.isoMk _ (Functor.Monoidal.εIso (ModuleCat.extendScalars (φ f))).symm)

/-- Maps out of `S ⊗_R R` agree if they agree at `1 ⊗ 1`. -/
theorem ext_tm_one {R S : CommAlgCat.{0} ℚ} (f : R ⟶ S) {N : ModuleCat (RC S)}
    {g h : (ModuleCat.extendScalars (φ f)).obj (ModuleCat.of (RC R) (RC R)) ⟶ N}
    (e : g (tm f (1 : RC S) (1 : RC R)) = h (tm f (1 : RC S) (1 : RC R))) : g = h := by
  rw [← cancel_epi (Functor.Monoidal.εIso (ModuleCat.extendScalars (φ f))).hom]
  exact ext_one e

/-- The inverse of the unit `S → S ⊗_R R` sends `1 ⊗ 1` to `1`. -/
theorem εInv_tm_one {R S : CommAlgCat.{0} ℚ} (f : R ⟶ S) :
    (Functor.Monoidal.εIso (ModuleCat.extendScalars (φ f))).inv (tm f (1 : RC S) (1 : RC R)) =
      (1 : RC S) := by
  change (Functor.Monoidal.εIso (ModuleCat.extendScalars (φ f))).inv
    ((Functor.Monoidal.εIso (ModuleCat.extendScalars (φ f))).hom (1 : RC S)) = _
  rw [← ModuleCat.comp_apply, Iso.hom_inv_id]
  rfl

/-- The pointed prestack `pt/𝔾ₘ` over `ℚ`: the prestack of line bundles, pointed by the unit line
`unitLine`.
Catalogue: rt-con-looped-pairing-associated-line-bundles-la-h1. -/
def ptGm : PointedPrestack.{0, 1, 0} ℚ where
  toPseudofunctor := lineBundlePrestack ℚ
  one := unitLine
  mapOne := unitLineIso
  mapOne_id R := by
    apply Iso.ext
    apply Core.hom_ext
    apply ObjectProperty.hom_ext
    apply ext_tm_one
    change (Functor.Monoidal.εIso (ModuleCat.extendScalars (φ (𝟙 R)))).inv
      (tm (𝟙 R) (1 : RC R) (1 : RC R)) = _
    rw [εInv_tm_one]
    exact (lb_mapId_apply R (unitLine R) (1 : RC R)).symm
  mapOne_comp f g := by
    apply Iso.ext
    apply Core.hom_ext
    apply ObjectProperty.hom_ext
    apply ext_tm_one
    refine (εInv_tm_one (f ≫ g)).trans ?_
    change (1 : RC _) = (Functor.Monoidal.εIso (ModuleCat.extendScalars (φ g))).inv
      ((ModuleCat.extendScalars (φ g)).map
        (Functor.Monoidal.εIso (ModuleCat.extendScalars (φ f))).inv
        ((show ext' (f ≫ g) (ModuleCat.of (RC _) (RC _)) ⟶
            ext' g (ext' f (ModuleCat.of (RC _) (RC _))) from
          (((lineBundlePrestack ℚ).mapComp f.toLoc g.toLoc).hom.toNatTrans.app
            (unitLine _)).iso.hom.hom) (tm (f ≫ g) (1 : RC _) (1 : RC _))))
    erw [lb_mapComp_apply f g (unitLine _) (1 : RC _)]
    erw [ModuleCat.ExtendScalars.map_tmul]
    erw [εInv_tm_one f]
    exact (εInv_tm_one g).symm

/-- The scalar `e(1) ∈ R` by which an endomorphism `e` of the unit line acts. -/
def lineScalar {R : CommAlgCat.{0} ℚ} (e : unitLine R ⟶ unitLine R) : RC R :=
  (show ModuleCat.of (RC R) (RC R) ⟶ ModuleCat.of (RC R) (RC R) from e.iso.hom.hom) (1 : RC R)

/-- An endomorphism of the unit line is multiplication by `lineScalar`. -/
theorem lineScalar_apply {R : CommAlgCat.{0} ℚ} (e : unitLine R ⟶ unitLine R) (x : RC R) :
    (show ModuleCat.of (RC R) (RC R) ⟶ ModuleCat.of (RC R) (RC R) from e.iso.hom.hom) x =
      x * lineScalar e := by
  conv_lhs => rw [← mul_one x]
  exact (show ModuleCat.of (RC R) (RC R) ⟶ ModuleCat.of (RC R) (RC R) from
    e.iso.hom.hom).hom.map_smul x (1 : RC R)

/-- `lineScalar` is multiplicative. -/
theorem lineScalar_comp {R : CommAlgCat.{0} ℚ} (a b : unitLine R ⟶ unitLine R) :
    lineScalar (a ≫ b) = lineScalar a * lineScalar b :=
  lineScalar_apply b (lineScalar a)

/-- `lineScalar` of the identity is `1`. -/
theorem lineScalar_id (R : CommAlgCat.{0} ℚ) : lineScalar (𝟙 (unitLine R)) = 1 :=
  rfl

/-- The automorphism ⸢multiplication by `u`⸣ of the unit line. -/
def unitLineAut (R : CommAlgCat.{0} ℚ) (u : Rˣ) : Aut (unitLine R) :=
  (lineAct R).mapIso (Groupoid.isoEquivHom _ _ |>.symm (show Rˣ from u))

/-- Multiplication by `u` has scalar `u`. -/
theorem lineScalar_unitLineAut (R : CommAlgCat.{0} ℚ) (u : Rˣ) :
    lineScalar (unitLineAut R u).hom = u := by
  change (u : RC R) • (1 : RC R) = _
  exact mul_one _

/-- `A(R) = Aut(1_R) ≃* Rˣ` for `pt/𝔾ₘ` pointed by the unit line. -/
def unitLineAutEquiv (R : CommAlgCat.{0} ℚ) : Aut (ptGm.one R) ≃* Rˣ where
  toFun a := ⟨lineScalar a.hom, lineScalar a.inv,
    (lineScalar_comp _ _).symm.trans ((congrArg lineScalar a.hom_inv_id).trans (lineScalar_id R)),
    (lineScalar_comp _ _).symm.trans ((congrArg lineScalar a.inv_hom_id).trans (lineScalar_id R))⟩
  invFun := unitLineAut R
  left_inv a := by
    apply Iso.ext
    apply Core.hom_ext
    apply ObjectProperty.hom_ext
    apply ext_one
    exact lineScalar_unitLineAut R _
  right_inv u := Units.ext (lineScalar_unitLineAut R u)
  map_mul' a b := Units.ext ((lineScalar_comp b.hom a.hom).trans (mul_comm _ _))

/-- `1 ⊗ r = f(r) ⊗ 1` in `S ⊗_R R`. -/
theorem tm_one_eq {R S : CommAlgCat.{0} ℚ} (f : R ⟶ S) (r : RC R) :
    tm (M := ModuleCat.of (RC R) (RC R)) f (1 : RC S) r =
      tm (M := ModuleCat.of (RC R) (RC R)) f (φ f r) (1 : RC R) := by
  have h := TensorProduct.smul_tmul (R := RC R) (R' := RC R)
    (M := (ModuleCat.restrictScalars (φ f)).obj (ModuleCat.of (RC S) (RC S))) (N := RC R)
    r (1 : RC S) (1 : RC R)
  rw [smul_eq_mul, mul_one] at h
  refine h.symm.trans ?_
  change ((φ f r * 1 : RC S) ⊗ₜ[RC R, φ f] (1 : RC R) :
    (ModuleCat.extendScalars (φ f)).obj (ModuleCat.of (RC R) (RC R))) = _
  rw [mul_one]
  rfl

/-- On `pt/𝔾ₘ` pointed by `R`, under `A(R) ≃* Rˣ` the pull-back `unitAutMap f` is
`Units.map f`. -/
theorem unitAutMap_ptGm {R S : CommAlgCat.{0} ℚ} (f : R ⟶ S) (a : Aut (ptGm.one R)) :
    unitLineAutEquiv S (ptGm.unitAutMap f a) =
      Units.map f.hom.toRingHom.toMonoidHom (unitLineAutEquiv R a) := by
  apply Units.ext
  change (Functor.Monoidal.εIso (ModuleCat.extendScalars (φ f))).inv
    ((ModuleCat.extendScalars (φ f)).map
      (show ModuleCat.of (RC R) (RC R) ⟶ ModuleCat.of (RC R) (RC R) from a.hom.iso.hom.hom)
      (tm f (1 : RC S) (1 : RC R))) = φ f (lineScalar a.hom)
  erw [ModuleCat.ExtendScalars.map_tmul]
  change (Functor.Monoidal.εIso (ModuleCat.extendScalars (φ f))).inv
    (tm f (1 : RC S) (lineScalar a.hom)) = _
  rw [tm_one_eq]
  change (Functor.Monoidal.εIso (ModuleCat.extendScalars (φ f))).inv
    ((Functor.Monoidal.εIso (ModuleCat.extendScalars (φ f))).hom (φ f (lineScalar a.hom))) = _
  rw [← ModuleCat.comp_apply, Iso.hom_inv_id]
  rfl

/-- Catalogue: rt-con-looped-pairing-associated-line-bundles-la-h1. -/
theorem unitAut_ptGm_eq_units :
    ∃ e : ∀ R : CommAlgCat.{0} ℚ, Aut (ptGm.one R) ≃* Rˣ,
      ∀ {R S : CommAlgCat.{0} ℚ} (f : R ⟶ S) (a : Aut (ptGm.one R)),
        e S (ptGm.unitAutMap f a) = Units.map f.hom.toRingHom.toMonoidHom (e R a) :=
  ⟨unitLineAutEquiv, unitAutMap_ptGm⟩

/-- The unit `2 ∈ Rˣ` of a `ℚ`-algebra `R`. -/
abbrev two (R : CommAlgCat.{0} ℚ) : Rˣ :=
  Units.map (algebraMap ℚ R).toMonoidHom (Units.mk0 2 two_ne_zero)

/-- The unit `2 ∈ Rˣ`, as an automorphism of the object of `B(Rˣ)`. -/
def twoAut (R : CommAlgCat.{0} ℚ) : Aut (bGm.one R) where
  hom := (show Rˣ from two R)
  inv := (show Rˣ from (two R)⁻¹)
  hom_inv_id := inv_mul_cancel (two R)
  inv_hom_id := mul_inv_cancel (two R)

/-- The point `2 ∈ 𝔾ₘ = A` of `A = Aut(1)` for `H₂ = B𝔾ₘ`: the unit `2` in every `ℚ`-algebra,
compatible with pull-back because `f 2 = 2` for every `ℚ`-algebra map `f` (`unitAutMap` is
`Units.map f` here, not the identity).
Catalogue: rt-con-looped-pairing-associated-line-bundles-la-h1. -/
def twoPoint : bGm.UnitAutPoint where
  aut := twoAut
  map_aut {R _} f :=
    Iso.ext ((unitAutMap_bGm f (twoAut R)).trans (Units.ext (f.hom.commutes 2)))

/-- The line `R` on `Bℤ` with monodromy `-u`, `u = a_R`: `n` acts by `(-u)ⁿ`. -/
def negPair (R : CommAlgCat.{0} ℚ) (a : Aut (bGm.one R)) :
    bZ.obj (.mk R) ⟶ (lineBundlePrestack ℚ).obj (.mk R) :=
  (zpowF R (-(show Rˣ from a.hom)) ⋙ lineAct R).toCatHom

/-- The generator of `ℤ`, as an endomorphism of the object of `Bℤ`. -/
def gen : (⟨SingleObj.star _⟩ : BZ) ⟶ ⟨SingleObj.star _⟩ :=
  (Multiplicative.ofAdd 1 : Multiplicative ℤ)

/-- Over a nontrivial `ℚ`-algebra `R`, there is no natural isomorphism
`L⁻_{ab} ≅ L⁻_a ⊗ L⁻_b` for the lines `L⁻_u` with monodromy `-u`: the generator acts on the left by
`-ab` and on the right by `(-a)(-b) = ab`, so the isomorphism kills `1`, as `2ab` is a unit. -/
theorem not_negPair_mul (R : CommAlgCat.{0} ℚ) [Nontrivial R] (a b : Aut (bGm.one R)) :
    IsEmpty ((negPair R (a * b)).toFunctor ⋙ lineBundleInclusion R ≅
      ((negPair R a).toFunctor ⋙ lineBundleInclusion R).prod'
        ((negPair R b).toFunctor ⋙ lineBundleInclusion R) ⋙ MonoidalCategory.tensor _) := by
  refine ⟨fun e => ?_⟩
  let u : Rˣ := show Rˣ from a.hom
  let w : Rˣ := show Rˣ from b.hom
  let x : bZ.obj (.mk R) := ⟨SingleObj.star _⟩
  have hG : ∀ t, ((((negPair R a).toFunctor ⋙ lineBundleInclusion R).prod'
      ((negPair R b).toFunctor ⋙ lineBundleInclusion R) ⋙
        MonoidalCategory.tensor _).map gen).hom t = ((u * w : Rˣ) : R) • t := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => rw [map_zero, smul_zero]
    | add s t hs ht => rw [map_add, hs, ht, smul_add]
    | tmul r s =>
      change ((-u) ^ Multiplicative.toAdd (Multiplicative.ofAdd (1 : ℤ)) • r) ⊗ₜ[R]
        ((-w) ^ Multiplicative.toAdd (Multiplicative.ofAdd (1 : ℤ)) • s) = _
      rw [toAdd_ofAdd, zpow_one, zpow_one, Units.smul_def, Units.smul_def,
        TensorProduct.tmul_smul, TensorProduct.smul_tmul', smul_smul, Units.val_neg,
        Units.val_neg, neg_mul_neg, Units.val_mul, mul_comm (w : R)]
      exact (TensorProduct.smul_tmul' _ _ _).symm
  have hF : (((negPair R (a * b)).toFunctor ⋙ lineBundleInclusion R).map gen).hom (1 : R) =
      ((-(u * w) : Rˣ) : R) • (1 : R) := by
    change ((-(u * w)) ^ Multiplicative.toAdd (Multiplicative.ofAdd (1 : ℤ)) : Rˣ) • (1 : R) = _
    rw [toAdd_ofAdd, zpow_one, Units.smul_def]
  have hn : (e.hom.app x).hom
      ((((negPair R (a * b)).toFunctor ⋙ lineBundleInclusion R).map gen).hom (1 : R)) =
      ((((negPair R a).toFunctor ⋙ lineBundleInclusion R).prod'
        ((negPair R b).toFunctor ⋙ lineBundleInclusion R) ⋙
          MonoidalCategory.tensor _).map gen).hom ((e.hom.app x).hom (1 : R)) :=
    congrArg (fun g => g.hom (1 : R)) (e.hom.naturality gen)
  have h2 : (e.hom.app x).hom (((-(u * w) : Rˣ) : R) • (1 : R)) =
      ((-(u * w) : Rˣ) : R) • (e.hom.app x).hom (1 : R) :=
    (e.hom.app x).hom.map_smul _ _
  rw [hF, hG, h2] at hn
  have hz : ((u * w : Rˣ) : R) • (e.hom.app x).hom (1 : R) +
      ((u * w : Rˣ) : R) • (e.hom.app x).hom (1 : R) = 0 := by
    nth_rewrite 1 [← hn]
    rw [Units.val_neg, neg_smul, neg_add_cancel]
  have hval : ((two R : Rˣ) : R) = 2 := by
    simp only [two, RingHom.toMonoidHom_eq_coe, Units.coe_map, Units.val_mk0, MonoidHom.coe_coe]
    exact map_ofNat _ 2
  have hy : (e.hom.app x).hom (1 : R) = 0 := by
    rw [← smul_eq_zero_iff_eq (two R * (u * w)), Units.smul_def, Units.val_mul, mul_smul, hval,
      two_smul]
    exact hz
  have h1 : (e.inv.app x).hom ((e.hom.app x).hom (1 : R)) = (show R from 1) :=
    congrArg (fun g => g.hom (1 : R)) (e.hom_inv_id_app x)
  rw [hy, map_zero] at h1
  exact zero_ne_one (α := R) h1

/-- Multiplication by a unit, on all values of a functor to modules. -/
def scaleIso {C : Type*} [Category C] {R : Type} [CommRing R] (G : C ⥤ ModuleCat.{0} R) (u : Rˣ) :
    G ≅ G :=
  NatIso.ofComponents (fun _ => (LinearEquiv.smulOfUnit u).toModuleIso)
    fun f => ModuleCat.hom_ext (LinearMap.ext fun v => ((G.map f).hom.map_smul (u : R) v).symm)

open Classical in
/-- The unit `2` at `a = 1`, and `1` at all other `a`. -/
def factor {R : CommAlgCat.{0} ℚ} (a : Aut (bGm.one R)) : Rˣ := if a = 1 then two R else 1

end

end Poincare

end CategoryTheory.GluedSanity

