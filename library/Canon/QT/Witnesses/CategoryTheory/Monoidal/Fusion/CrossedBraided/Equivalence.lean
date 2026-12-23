import Canon.CategoryTheory.Monoidal.Fusion.CrossedBraided.Equivalence
import Canon.CategoryTheory.Monoidal.Fusion.CrossedBraided.Equivalence.Sanity
import Mathlib.Algebra.Category.FGModuleCat.Abelian
import Mathlib.CategoryTheory.Limits.Pi
import Mathlib.CategoryTheory.Monoidal.Rigid.Braided
import Mathlib.CategoryTheory.Preadditive.Schur
import Mathlib.RepresentationTheory.FDRep
import Mathlib.Tactic.Module

open CategoryTheory MonoidalCategory Limits
open CategoryTheory.CrossedBraidedEquivalenceSanity.ShModel

namespace QT.Witnesses.CategoryTheory.Monoidal.Fusion.CrossedBraided.Equivalence

/-- **`K3` model for `G = ℤ/2` over `ℚ`**: `Sh(ℤ/2)` with `ℤ/2 × ℤ/2` acting by two-sided
translations, `𝟙 = δ_0 ⊕ δ_1`, relative braiding the symmetry of `Sh(ℤ/2)` (DGNO Definition 4.45,
Remarks 4.46(ii)). -/
noncomputable def shK3ZModTwo :
    TwoSidedRelativeBraiding ℚ (Multiplicative (ZMod 2)) (Sh ℚ (Multiplicative (ZMod 2))) :=
  shK3 ℚ _

namespace VecZ2

open _root_.CategoryTheory.Functor.LaxMonoidal _root_.ZeroObject TensorProduct

/-- `ℤ/2`, written multiplicatively. -/
abbrev Z2 : Type := Multiplicative (ZMod 2)

/-- The generator `u` of `ℤ/2`. -/
def gen : Z2 := Multiplicative.ofAdd 1

theorem gen_mul_gen : gen * gen = 1 := rfl

theorem gen_ne_one : gen ≠ 1 := by decide

theorem z2_cases (g : Z2) : g = 1 ∨ g = gen := by
  obtain ⟨a, rfl⟩ : ∃ a : ZMod 2, Multiplicative.ofAdd a = g := ⟨Multiplicative.toAdd g, rfl⟩
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

section Elements

variable {X Y : FDRep ℂ Z2}

theorem hom_ρ_apply (f : X ⟶ Y) (g : Z2) (x : X) :
    f.hom.hom.hom (X.ρ g x) = Y.ρ g (f.hom.hom.hom x) :=
  congr($(f.comm g).hom.hom x)

theorem hom_ext' {f g : X ⟶ Y} (h : ∀ x, f.hom.hom.hom x = g.hom.hom.hom x) : f = g := by
  ext : 2
  exact LinearMap.ext h

end Elements

/-- A linear map commuting with `u` is a morphism of `ℤ/2`-representations. -/
noncomputable def mkHom {S X : FDRep ℂ Z2} (φ : S →ₗ[ℂ] X)
    (h : ∀ s, φ (S.ρ gen s) = X.ρ gen (φ s)) : S ⟶ X where
  hom := FGModuleCat.ofHom φ
  comm g := by
    rcases z2_cases g with rfl | rfl
    · simp
    · ext s
      exact h s

/-- The sign character `ℤ/2 → ℂ`, `1 ↦ 1`, `u ↦ -1`. -/
noncomputable def sgn (g : Z2) : ℂ := if g = 1 then 1 else -1

theorem sgn_one : sgn 1 = 1 := if_pos rfl

theorem sgn_gen : sgn gen = -1 := if_neg gen_ne_one

theorem sgn_mul (g h : Z2) : sgn (g * h) = sgn g * sgn h := by
  rcases z2_cases g with rfl | rfl <;> rcases z2_cases h with rfl | rfl <;>
    simp [gen_mul_gen, sgn_one, sgn_gen]

theorem sgn_mul_self (g : Z2) : sgn g * sgn g = 1 := by
  rw [← sgn_mul]
  rcases z2_cases g with rfl | rfl
  · exact sgn_one
  · rw [gen_mul_gen, sgn_one]

theorem sgn_injective {g h : Z2} (hgh : g ≠ h) : sgn g ≠ sgn h := by
  rcases z2_cases g with rfl | rfl <;> rcases z2_cases h with rfl | rfl <;>
    simp_all [sgn_one, sgn_gen] <;> norm_num

/-- `ℤ/2` acting on `V` through the character `sgn g`: `u ↦ sgn g • id`. -/
noncomputable def chiRep (V : Type) [AddCommGroup V] [Module ℂ V] (g : Z2) :
    Representation ℂ Z2 V where
  toFun h := if h = 1 then LinearMap.id else sgn g • LinearMap.id
  map_one' := if_pos rfl
  map_mul' a b := by
    rcases z2_cases a with rfl | rfl <;> rcases z2_cases b with rfl | rfl
    · simp [Module.End.mul_eq_comp]
    · simp [gen_ne_one, Module.End.mul_eq_comp]
    · simp [gen_ne_one, Module.End.mul_eq_comp]
    · rw [gen_mul_gen, if_pos rfl, if_neg gen_ne_one]
      refine LinearMap.ext fun x => ?_
      simp [Module.End.mul_apply, smul_smul, sgn_mul_self]

theorem chiRep_gen (V : Type) [AddCommGroup V] [Module ℂ V] (g : Z2) (x : V) :
    chiRep V g gen x = sgn g • x := by
  rw [chiRep]
  dsimp only [MonoidHom.coe_mk, OneHom.coe_mk]
  rw [if_neg gen_ne_one]
  rfl

/-- The homogeneous component `Vec_{ℤ/2}` in degree `g`: `u` acts by the scalar `sgn g`. -/
def comp (g : Z2) : ObjectProperty (FDRep ℂ Z2) := fun X => ∀ x : X, X.ρ gen x = sgn g • x

theorem tensor_ρ_gen (X Y : FDRep ℂ Z2) (x : X) (y : Y) :
    (X ⊗ Y).ρ gen (x ⊗ₜ y) = X.ρ gen x ⊗ₜ Y.ρ gen y := rfl

theorem comp_tensor {g h : Z2} {X Y : FDRep ℂ Z2} (hX : comp g X) (hY : comp h Y) :
    comp (g * h) (X ⊗ Y) := by
  intro z
  have key : (X ⊗ Y).ρ gen = sgn (g * h) • (LinearMap.id : (X ⊗ Y : FDRep ℂ Z2) →ₗ[ℂ] _) :=
    TensorProduct.ext' fun x y => by
      rw [tensor_ρ_gen, hX, hY, sgn_mul, smul_tmul_smul]
      rfl
  rw [key]
  rfl

theorem comp_of_iso (g : Z2) {X Y : FDRep ℂ Z2} (e : X ≅ Y) (hX : comp g X) : comp g Y := by
  intro y
  have hy : e.hom.hom.hom.hom (e.inv.hom.hom.hom y) = y := congr($(e.inv_hom_id).hom.hom.hom y)
  rw [← hy, ← hom_ρ_apply, hX, map_smul]

/-- The `g`-eigenspace `{x | u x = sgn g • x}` of `X`. -/
noncomputable def eig (X : FDRep ℂ Z2) (g : Z2) : Submodule ℂ X :=
  LinearMap.ker (X.ρ gen - sgn g • LinearMap.id)

theorem mem_eig {X : FDRep ℂ Z2} {g : Z2} {x : X} : x ∈ eig X g ↔ X.ρ gen x = sgn g • x := by
  rw [eig, LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero]
  rfl

/-- The `g`-eigenspace as a representation. -/
noncomputable abbrev eigObj (X : FDRep ℂ Z2) (g : Z2) : FDRep ℂ Z2 :=
  FDRep.of (chiRep (eig X g) g)

theorem comp_eigObj (X : FDRep ℂ Z2) (g : Z2) : comp g (eigObj X g) := fun x =>
  chiRep_gen _ g x

theorem ρ_ρ (X : FDRep ℂ Z2) (x : X) : X.ρ gen (X.ρ gen x) = x := by
  rw [← Module.End.mul_apply, ← map_mul, gen_mul_gen, map_one, Module.End.one_apply]

/-- The projection `x ↦ (x + sgn g • u x) / 2` onto the `g`-eigenspace. -/
noncomputable def projLin (X : FDRep ℂ Z2) (g : Z2) : X →ₗ[ℂ] eig X g :=
  LinearMap.codRestrict (eig X g) ((1 / 2 : ℂ) • (LinearMap.id + sgn g • X.ρ gen)) fun x => by
    rw [mem_eig]
    simp only [LinearMap.smul_apply, LinearMap.add_apply, LinearMap.id_apply, map_smul,
      map_add, ρ_ρ]
    rcases z2_cases g with rfl | rfl <;> simp only [sgn_one, sgn_gen] <;> module

theorem projLin_apply (X : FDRep ℂ Z2) (g : Z2) (x : X) :
    (projLin X g x : X) = (1 / 2 : ℂ) • (x + sgn g • X.ρ gen x) := rfl

/-- The projection onto the `g`-eigenspace, a map of representations. -/
noncomputable def proj (X : FDRep ℂ Z2) (g : Z2) : X ⟶ eigObj X g :=
  mkHom (projLin X g) fun x => by
    refine Subtype.ext ?_
    change (projLin X g (X.ρ gen x) : X) = chiRep (eig X g) g gen (projLin X g x)
    rw [chiRep_gen, Submodule.coe_smul, projLin_apply, projLin_apply, ρ_ρ]
    rcases z2_cases g with rfl | rfl <;> simp only [sgn_one, sgn_gen] <;> module

/-- The inclusion of the `g`-eigenspace, a map of representations. -/
noncomputable def incl (X : FDRep ℂ Z2) (g : Z2) : eigObj X g ⟶ X :=
  mkHom (eig X g).subtype fun x => by
    change ((chiRep (eig X g) g gen x : eig X g) : X) = X.ρ gen x
    rw [chiRep_gen, Submodule.coe_smul, (mem_eig.1 x.2)]

theorem incl_proj_self (X : FDRep ℂ Z2) (g : Z2) : incl X g ≫ proj X g = 𝟙 _ :=
  hom_ext' fun x => Subtype.ext <| by
    change (projLin X g x : X) = x
    rw [projLin_apply, mem_eig.1 x.2, smul_smul, sgn_mul_self]
    module

theorem incl_proj_ne (X : FDRep ℂ Z2) {g h : Z2} (hgh : g ≠ h) : incl X g ≫ proj X h = 0 :=
  hom_ext' fun x => Subtype.ext <| by
    change (projLin X h x : X) = 0
    rw [projLin_apply, mem_eig.1 x.2, smul_smul]
    rcases z2_cases g with rfl | rfl <;> rcases z2_cases h with rfl | rfl
    · exact absurd rfl hgh
    · simp only [sgn_one, sgn_gen]; module
    · simp only [sgn_one, sgn_gen]; module
    · exact absurd rfl hgh

theorem proj_incl_sum (X : FDRep ℂ Z2) (x : X) :
    (incl X 1).hom.hom.hom ((proj X 1).hom.hom.hom x) +
      (incl X gen).hom.hom.hom ((proj X gen).hom.hom.hom x) = x := by
  change (projLin X 1 x : X) + (projLin X gen x : X) = x
  rw [projLin_apply, projLin_apply, sgn_one, sgn_gen]
  module

/-- `Rep(ℤ/2)` has finite biproducts (it is preadditive with finite limits). -/
instance hasFiniteBiproductsFDRepZ2 : HasFiniteBiproducts (FDRep ℂ Z2) :=
  HasFiniteBiproducts.of_hasFiniteProducts

theorem not_isZero_chi (g : Z2) : ¬ IsZero (FDRep.of (chiRep ℂ g)) := fun h => by
  have h1 := congr($(h.eq_of_src (𝟙 _) 0).hom.hom.hom (1 : ℂ))
  change (1 : ℂ) = 0 at h1
  exact one_ne_zero h1

theorem comp_zero (g : Z2) : comp g (0 : FDRep ℂ Z2) := fun x => by
  have hx : ∀ y : (0 : FDRep ℂ Z2), y = 0 := fun y =>
    congr($((isZero_zero (FDRep ℂ Z2)).eq_of_src (𝟙 _) 0).hom.hom.hom y)
  rw [hx x, map_zero, smul_zero]

/-- `X ≅ X_1 ⊕ X_u`, the sum of its two eigenspaces. -/
noncomputable def isoBiproduct (X : FDRep ℂ Z2) :
    X ≅ ⨁ (fun i : (Finset.univ : Finset Z2) => eigObj X i.1) where
  hom := biproduct.lift fun i => proj X i.1
  inv := biproduct.desc fun i => incl X i.1
  hom_inv_id := by
    rw [biproduct.lift_desc, Finset.sum_coe_sort Finset.univ (fun u => proj X u ≫ incl X u),
      Fintype.sum_eq_add 1 gen gen_ne_one.symm (fun j hj =>
        absurd (z2_cases j) (by tauto))]
    exact hom_ext' fun x => proj_incl_sum X x
  inv_hom_id := biproduct.hom_ext' _ _ fun j => biproduct.hom_ext _ _ fun i => by
    simp only [biproduct.ι_desc_assoc, Category.assoc, biproduct.lift_π, Category.id_comp]
    by_cases hij : j = i
    · subst hij
      rw [biproduct.ι_π_self, incl_proj_self]
    · rw [biproduct.ι_π_ne _ hij, incl_proj_ne X fun h => hij (Subtype.ext h)]

/-- The grading `Vec_{ℤ/2} = (Vec_{ℤ/2})_1 ⊕ (Vec_{ℤ/2})_u` of `Rep(ℤ/2)` by the sign
character (`-1 ∈ ℂ` the eigenvalue of `u`). -/
noncomputable def signGrading : GroupGrading Z2 (FDRep ℂ Z2) where
  component := comp
  isClosedUnderIsomorphisms g := ⟨fun e h => comp_of_iso g e h⟩
  containsZero g := ⟨⟨0, isZero_zero _, comp_zero g⟩⟩
  hom_eq_zero {g h} hgh {X Y} hX hY f := hom_ext' fun x => by
    have h1 := hom_ρ_apply f gen x
    rw [hX, map_smul, hY] at h1
    have h2 : (sgn h - sgn g) • f.hom.hom.hom x = 0 := by rw [sub_smul, h1, sub_self]
    rcases smul_eq_zero.1 h2 with h3 | h3
    · exact absurd (sub_eq_zero.1 h3).symm (sgn_injective hgh)
    · exact h3
  exists_iso_biproduct X :=
    ⟨Finset.univ, fun i => eigObj X i.1, fun i => comp_eigObj X i.1, ⟨isoBiproduct X⟩⟩
  tensor_mem := comp_tensor

/-- The sign grading is faithful: `ℂ` with `u` acting by `sgn g` is a nonzero object of
degree `g`. -/
theorem signGrading_isFaithful : signGrading.IsFaithful := fun g =>
  ⟨FDRep.of (chiRep ℂ g), fun x => chiRep_gen ℂ g x, not_isZero_chi g⟩

/-- The conjugation action of `ℤ/2` on `Vec_{ℤ/2}`, `T_g = 𝟭` (`ℤ/2` is abelian), tensorators
`λ_`. -/
noncomputable def conjAction : TensorAction ℂ Z2 (FDRep ℂ Z2) where
  action := (Functor.const _).obj (𝟙_ _)
  actionMonoidal := Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun _ _ => λ_ (𝟙_ _)
      μIso_hom_natural_left := by
        intros
        simp only [Functor.const_obj_obj, Functor.const_obj_map, whiskerRight_id,
          Category.id_comp, Iso.hom_inv_id, unitors_equal, Category.comp_id]
      μIso_hom_natural_right := by
        intros
        simp only [Functor.const_obj_obj, Functor.const_obj_map, whiskerLeft_id, unitors_equal,
          Category.id_comp, Category.comp_id]
      associativity := by
        intros
        simp only [Functor.const_obj_map, Functor.const_obj_obj, Category.comp_id,
          leftUnitor_whiskerRight, Category.assoc, MonoidalCategory.leftUnitor_naturality]
      left_unitality := by
        intros
        simp only [Functor.const_obj_obj, unitors_equal, Iso.refl_hom, whiskerRight_id,
          Category.id_comp, Iso.hom_inv_id, Discrete.monoidal_leftUnitor, eqToIso.hom,
          Functor.const_obj_map, Category.comp_id]
      right_unitality := by
        intros
        simp only [Functor.const_obj_obj, Iso.refl_hom, whiskerLeft_id, unitors_equal,
          Discrete.monoidal_rightUnitor, eqToIso.hom, Functor.const_obj_map, Category.comp_id,
          Category.id_comp] }
  isStrong _ := (LaxMonoidalFunctor.isStrong (FDRep ℂ Z2)).prop_unit
  isLinear _ := (LaxMonoidalFunctor.isLinear ℂ (FDRep ℂ Z2)).prop_unit

end VecZ2

open VecZ2 in
/-- **`Vec_{ℤ/2}` as a braided `ℤ/2`-crossed category** (DGNO Remarks 4.42(ii), Proposition 4.61
at `G = ℤ/2`; EGNO Definition 8.24.1): `Rep(ℤ/2) ≃ Vec_{ℤ/2}` over `ℂ` with the faithful sign
grading, the conjugation action `T_g = 𝟭` and crossed braiding `c_{X,Y} = β_{X,Y}`, the swap
`x ⊗ y ↦ y ⊗ x`. -/
noncomputable def vecZ2Crossed : BraidedGCrossedCategory ℂ Z2 (FDRep ℂ Z2) where
  toGroupGrading := signGrading
  toTensorAction := conjAction
  component_act {g h X} hX := by
    change comp (g * h * g⁻¹) X
    rwa [mul_inv_cancel_comm]
  braiding {_ X} _ Y := β_ X Y
  braiding_naturality_left _ _ f Y := BraidedCategory.braiding_naturality_left f Y
  braiding_naturality_right {_ X} _ _ _ f := BraidedCategory.braiding_naturality_right X f
  hexagon_right {_ X} _ Y Z := by
    change (β_ X (Y ⊗ Z)).hom = (α_ X Y Z).inv ≫ (β_ X Y).hom ▷ Z ≫ (α_ Y X Z).hom ≫
      Y ◁ (β_ X Z).hom ≫ (α_ Y Z X).inv ≫ 𝟙 (Y ⊗ Z) ▷ X
    rw [id_whiskerRight, Category.comp_id, BraidedCategory.braiding_tensor_right_hom]
  hexagon_left {_ _ X Y} _ _ Z := by
    change (β_ (X ⊗ Y) Z).hom = (α_ X Y Z).hom ≫ X ◁ (β_ Y Z).hom ≫ (α_ X Z Y).inv ≫
      (β_ X Z).hom ▷ Y ≫ (α_ Z X Y).hom ≫ 𝟙 Z ▷ (X ⊗ Y)
    rw [id_whiskerRight, Category.comp_id, BraidedCategory.braiding_tensor_left_hom]
  braiding_act _ {_ X} _ Y := by
    change 𝟙 _ ≫ (β_ X Y).hom = (β_ X Y).hom ≫ (𝟙 Y ≫ 𝟙 Y ≫ 𝟙 Y) ▷ X ≫ 𝟙 _
    rw [Category.id_comp, Category.id_comp, Category.id_comp, id_whiskerRight,
      Category.comp_id, Category.comp_id]

/-- The grading of `vecZ2Crossed` is faithful: both `(Vec_{ℤ/2})_1` and `(Vec_{ℤ/2})_u` are
nonzero, so the model is not concentrated in degree `1`. -/
theorem vecZ2Crossed_isFaithful : vecZ2Crossed.toGroupGrading.IsFaithful :=
  VecZ2.signGrading_isFaithful

end QT.Witnesses.CategoryTheory.Monoidal.Fusion.CrossedBraided.Equivalence
