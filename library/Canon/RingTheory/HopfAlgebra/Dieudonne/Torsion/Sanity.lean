import Canon.RingTheory.HopfAlgebra.Dieudonne.Torsion
import Canon.RingTheory.HopfAlgebra.Dieudonne.Connected.Sanity
import Canon.RingTheory.HopfAlgebra.Dieudonne.Ring.Sanity
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Adjunction
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.CategoryTheory.Monoidal.Action.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

noncomputable section

universe u v

open CategoryTheory Limits WithConv CommCocommBialgCat
open scoped TensorProduct

namespace DieudonneTorsionSanity

section Tensoring

variable {A : Type u} [Category.{v} A]

open ZeroObject

/-- `0 ⊗ C` is initial: the tensoring preserves the empty colimit in the `Ab` variable.
Catalogue: ht-con-tensoring-of-an-abelian-category-over-abelian-groups. -/
theorem abTensoring_zero_left_isInitial (T : AbTensoring A) (C : A) :
    Nonempty (IsInitial ((T.tensor.obj 0).obj C)) := by
  have := T.preservesColimits_left C
  exact ⟨IsInitial.isInitialObj (G := T.tensor.flip.obj C) (X := 0)
    (isZero_zero (ModuleCat.{0} ℤ)).isInitial⟩

/-- `M ⊗ 0` is initial: the tensoring preserves the empty colimit in the `A` variable.
Catalogue: ht-con-tensoring-of-an-abelian-category-over-abelian-groups. -/
theorem abTensoring_zero_right_isInitial [HasZeroObject A] (T : AbTensoring A)
    (M : ModuleCat.{0} ℤ) :
    Nonempty (IsInitial ((T.tensor.obj M).obj 0)) := by
  have := T.preservesColimits_right M
  exact ⟨IsInitial.isInitialObj (G := T.tensor.obj M) (X := 0) (isZero_zero A).isInitial⟩

/-- `ℤ ⊗ C ≅ C`, naturally in `C`.
Catalogue: ht-con-tensoring-of-an-abelian-category-over-abelian-groups. -/
theorem abTensoring_int_tensor (T : AbTensoring A) (C : A) :
    Nonempty ((T.tensor.obj (ModuleCat.of ℤ ℤ)).obj C ≅ C) := ⟨T.unitIso.app C⟩

/-- Small colimits, not only finite ones, are preserved in the `Ab` variable: `ℕ`-indexed
coproducts, `(⊕ₙ Mₙ) ⊗ C ≅ ⊕ₙ (Mₙ ⊗ C)`.
Catalogue: ht-con-tensoring-of-an-abelian-category-over-abelian-groups. -/
theorem abTensoring_preservesCoproducts_nat (T : AbTensoring A) (C : A) :
    PreservesColimitsOfShape (Discrete ℕ) (T.tensor.flip.obj C) :=
  have := T.preservesColimits_left C
  inferInstance

end Tensoring

section Linear

/-- `Mod_{ℤ/pⁿℤ}` is `ℤ/pⁿℤ`-linear.
Catalogue: ht-def-z-p-nz-linear-abelian-category. -/
theorem isZModLinear_moduleCat_zmod (p n : ℕ) :
    IsZModLinear (ModuleCat.{0} (ZMod (p ^ n))) p n := by
  intro M N f
  ext x
  change (p ^ n) • f.hom x = 0
  rw [← Nat.cast_smul_eq_nsmul (ZMod (p ^ n)), ZMod.natCast_self, zero_smul]

/-- `Ab` is not `ℤ/pⁿℤ`-linear: `pⁿ · id_ℤ ≠ 0`.
Catalogue: ht-def-z-p-nz-linear-abelian-category. -/
theorem not_isZModLinear_moduleCat_int (p n : ℕ) [Fact p.Prime] :
    ¬ IsZModLinear (ModuleCat.{0} ℤ) p n := by
  intro h
  have h1 := congrArg (fun f : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ ℤ => f.hom (1 : ℤ))
    (h (𝟙 (ModuleCat.of ℤ ℤ)))
  change (p ^ n) • (1 : ℤ) = 0 at h1
  rw [nsmul_eq_mul, mul_one] at h1
  have hp : (p : ℤ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  exact pow_ne_zero n hp (by exact_mod_cast h1)

/-- A `ℤ/p⁰ℤ = 0`-linear category has only zero objects.
Catalogue: ht-def-z-p-nz-linear-abelian-category. -/
theorem isZero_of_isZModLinear_zero {A : Type u} [Category.{v} A] [Preadditive A] (p : ℕ)
    (h : IsZModLinear A p 0) (C : A) : IsZero C := by
  rw [IsZero.iff_id_eq_zero]
  simpa only [pow_zero, one_smul] using h (𝟙 C)

/-- Agreement with Mathlib: `A` is `ℤ/pⁿℤ`-linear iff it carries a `CategoryTheory.Linear (ZMod pⁿ)`
structure (the `ZMod pⁿ`-module structure on a `pⁿ`-torsion group is `AddCommGroup.zmodModule`).
Catalogue: ht-def-z-p-nz-linear-abelian-category. -/
theorem isZModLinear_iff_nonempty_linear {A : Type u} [Category.{v} A] [Preadditive A]
    (p n : ℕ) : IsZModLinear A p n ↔ Nonempty (Linear (ZMod (p ^ n)) A) := by
  constructor
  · intro h
    let : ∀ X Y : A, Module (ZMod (p ^ n)) (X ⟶ Y) := fun X Y =>
      AddCommGroup.zmodModule (fun f : X ⟶ Y => h f)
    refine ⟨{ smul_comp := fun X Y Z r f g => ?_, comp_smul := fun X Y Z f r g => ?_ }⟩
    · obtain ⟨k, rfl⟩ := ZMod.intCast_surjective r
      rw [Int.cast_smul_eq_zsmul, Int.cast_smul_eq_zsmul, Preadditive.zsmul_comp]
    · obtain ⟨k, rfl⟩ := ZMod.intCast_surjective r
      rw [Int.cast_smul_eq_zsmul, Int.cast_smul_eq_zsmul, Preadditive.comp_zsmul]
  · rintro ⟨L⟩ X Y f
    rw [← Nat.cast_smul_eq_nsmul (ZMod (p ^ n)), ZMod.natCast_self, zero_smul]

/-- The induced tensoring sees the `ℤ/pⁿ`-module: `0 ⊗ C` is initial for the zero module.
Catalogue: ht-def-z-p-nz-linear-abelian-category. -/
theorem zmodTensor_zero_isInitial {A : Type u} [Category.{v} A] (T : AbTensoring A) (p n : ℕ)
    (C : A) : Nonempty (IsInitial (((T.zmodTensor p n).obj (ModuleCat.of _ PUnit)).obj C)) := by
  have := T.preservesColimits_left C
  have hz : IsZero ((ModuleCat.restrictScalars (Int.castRingHom (ZMod (p ^ n)))).obj
      (ModuleCat.of (ZMod (p ^ n)) PUnit)) :=
    @ModuleCat.isZero_of_subsingleton ℤ _ _ (inferInstanceAs (Subsingleton PUnit))
  exact ⟨IsInitial.isInitialObj (G := T.tensor.flip.obj C) (X := _) hz.isInitial⟩

/-- `T(ℤ → ℤ/pⁿ, C)` is an isomorphism on a `ℤ/pⁿℤ`-linear `A` (the case `M = ℤ` of
`M ⊗ C ≅ (M/pⁿM) ⊗ C`): `T(-, C)` is additive and carries the cokernel of `pⁿ` to a cokernel of `0`.
Catalogue: ht-def-z-p-nz-linear-abelian-category. -/
theorem isIso_tensor_map_zmodπ {A : Type u} [Category.{v} A] [Preadditive A]
    [HasBinaryCoproducts A] [HasZeroObject A] (p n : ℕ) (T : AbTensoring A)
    (hA : IsZModLinear A p n) (C : A) : IsIso ((T.tensor.map (Unitalization.zmodπ p n)).app C) := by
  have := T.preservesColimits_left C
  have : (T.tensor.flip.obj C).Additive := by
    have : HasBinaryBiproducts A := HasBinaryBiproducts.of_hasBinaryCoproducts
    have := preservesBinaryBiproducts_of_preservesBinaryCoproducts (T.tensor.flip.obj C)
    exact Functor.additive_of_preservesBinaryBiproducts _
  have hc := CokernelCofork.mapIsColimit _ (Unitalization.zmodπIsColimit p n) (T.tensor.flip.obj C)
  exact CokernelCofork.IsColimit.isIso_π _ hc (by
    rw [Functor.map_nsmul]
    exact hA _)

end Linear

section Unitalization

variable {A : Type u} [Category.{v} A] [Preadditive A] [HasBinaryCoproducts A] (p n : ℕ)
  (T : AbTensoring A) {S : A ⥤ A ⥤ A} (hS : Unitalization.TensorHypotheses p n S)

open ZeroObject

/-- The `Mod`-part of `(ℤ/pⁿ, 0) ⊗⁺ (ℤ/pⁿ, 0)` is `ℤ/pⁿ ⊗ ℤ/pⁿ ≅ ℤ/pⁿ`.
Catalogue: ht-con-unitalization-of-a-nonunital-symmetric-monoidal-z-p-nz-linea. -/
theorem unit_tensor_unit_fst [HasZeroObject A] :
    Nonempty ((((Unitalization.tensor p n T S hS).obj (Unitalization.unit A p n)).obj
      (Unitalization.unit A p n)).1 ≅ (Unitalization.unit A p n).1) :=
  ⟨MonoidalCategory.leftUnitor (ModuleCat.of (ZMod (p ^ n)) (ZMod (p ^ n)))⟩

/-- The `A`-part of `(M, C) ⊗⁺ (M', C')` is `(M ⊗ C' ⊕ M' ⊗ C) ⊕ S(C, C')`.
Catalogue: ht-con-unitalization-of-a-nonunital-symmetric-monoidal-z-p-nz-linea. -/
theorem tensor_obj_snd (M M' : ModuleCat.{0} (ZMod (p ^ n))) (C C' : A) :
    (((Unitalization.tensor p n T S hS).obj (M, C)).obj (M', C')).2 =
      ((((T.zmodTensor p n).obj M).obj C' ⨿ ((T.zmodTensor p n).obj M').obj C) ⨿
        (S.obj C).obj C') := rfl

/-- Unit law of `⊗⁺` (Construction 1.4.2): `(ℤ/pⁿ, 0) ⊗⁺ X ≅ X`; its `A`-part
`(ℤ/pⁿ ⊗ C ⊕ M ⊗ 0) ⊕ S(0, C) ≅ C` uses that `A` is `ℤ/pⁿℤ`-linear and `S` preserves colimits.
Catalogue: ht-con-unitalization-of-a-nonunital-symmetric-monoidal-z-p-nz-linea. -/
theorem unit_tensor_iso [HasZeroObject A] (X : Unitalization A p n) :
    Nonempty (((Unitalization.tensor p n T S hS).obj (Unitalization.unit A p n)).obj X ≅ X) :=
  ⟨(Unitalization.leftUnitor p n T hS).app X⟩

/-- Unit law of `⊗⁺` on the right: `X ⊗⁺ (ℤ/pⁿ, 0) ≅ X`.
Catalogue: ht-con-unitalization-of-a-nonunital-symmetric-monoidal-z-p-nz-linea. -/
theorem tensor_unit_iso [HasZeroObject A] (X : Unitalization A p n) :
    Nonempty (((Unitalization.tensor p n T S hS).obj X).obj (Unitalization.unit A p n) ≅ X) :=
  ⟨(Unitalization.rightUnitor p n T hS).app X⟩

omit [Preadditive A] [HasBinaryCoproducts A] in
/-- The inclusion `A → A⁺` lands in `Mod`-part `0`.
Catalogue: ht-con-unitalization-of-a-nonunital-symmetric-monoidal-z-p-nz-linea. -/
theorem incl_obj_fst_isZero (C : A) : IsZero ((Unitalization.incl A p n).obj C).1 :=
  isZero_zero (ModuleCat.{0} (ZMod (p ^ n)))

omit [HasBinaryCoproducts A] in
/-- Degenerate case `n = 0`: on a `ℤ/p⁰ℤ`-linear `A`, every object of `A⁺ = Mod_{ℤ/p⁰} × A` is a
zero object (`ℤ/p⁰ = 0`, and `A` has only zero objects).
Catalogue: ht-con-unitalization-of-a-nonunital-symmetric-monoidal-z-p-nz-linea. -/
theorem isZero_unitalization_zero (hA : IsZModLinear A p 0) (X : Unitalization A p 0) :
    IsZero X := by
  have : Subsingleton (ZMod (p ^ 0)) := ZMod.subsingleton_iff.2 (pow_zero p)
  have : Subsingleton X.1 := Module.subsingleton (ZMod (p ^ 0)) X.1
  have h1 : IsZero X.1 := ModuleCat.isZero_of_subsingleton X.1
  have h2 : IsZero X.2 := isZero_of_isZModLinear_zero p hA X.2
  exact ⟨fun Y => ⟨⟨⟨(h1.to_ Y.1, h2.to_ Y.2)⟩, fun f => Prod.ext (h1.eq_of_src _ _)
      (h2.eq_of_src _ _)⟩⟩,
    fun Y => ⟨⟨⟨(h1.from_ Y.1, h2.from_ Y.2)⟩, fun f => Prod.ext (h1.eq_of_tgt _ _)
      (h2.eq_of_tgt _ _)⟩⟩⟩

/-- An extension along `A → A⁺` sends `(0, C)` to `F(C)`.
Catalogue: ht-con-unitalization-of-a-nonunital-symmetric-monoidal-z-p-nz-linea. -/
theorem tensorExtension_obj_zero {B : Type*} [Category B] {tensorB : B ⥤ B ⥤ B} {F : A ⥤ B}
    (E : Unitalization.TensorExtension p n T S hS tensorB F) (C : A) :
    Nonempty (E.functor.obj ((0 : ModuleCat.{0} (ZMod (p ^ n))), C) ≅ F.obj C) :=
  ⟨E.extendIso.app C⟩

/-- The braiding of `⊗⁺` is symmetric: `X ⊗⁺ Y ≅ Y ⊗⁺ X ≅ X ⊗⁺ Y` is the identity (the braidings
of `Mod_{ℤ/pⁿℤ}`, of `⨿` and of `S` are involutions).
Catalogue: ht-con-unitalization-of-a-nonunital-symmetric-monoidal-z-p-nz-linea. -/
theorem braidingIso_symmetry [HasZeroObject A] (hM : Unitalization.MonoidalHypotheses p n T hS)
    (X Y : Unitalization A p n) :
    (Unitalization.braidingIso p n hM X Y).hom ≫ (Unitalization.braidingIso p n hM Y X).hom =
      𝟙 _ := by
  refine Prod.ext (SymmetricCategory.symmetry X.1 Y.1) ?_
  change coprod.map (coprod.braiding _ _).hom ((hM.braiding.hom.app X.2).app Y.2) ≫
      coprod.map (coprod.braiding _ _).hom ((hM.braiding.hom.app Y.2).app X.2) = 𝟙 _
  rw [coprod.map_map, coprod.symmetry, hM.symmetry, coprod.map_id_id]

/-- The braiding of `⊗⁺` is natural in both variables (from `Unitalization.braidingNatIso`).
Catalogue: ht-con-unitalization-of-a-nonunital-symmetric-monoidal-z-p-nz-linea. -/
theorem braidingIso_natural [HasZeroObject A] (hM : Unitalization.MonoidalHypotheses p n T hS)
    {X X' Y Y' : Unitalization A p n} (f : X ⟶ X') (g : Y ⟶ Y') :
    ((Unitalization.tensor p n T S hS).map f).app Y ≫
        ((Unitalization.tensor p n T S hS).obj X').map g ≫
        (Unitalization.braidingIso p n hM X' Y').hom =
      (Unitalization.braidingIso p n hM X Y).hom ≫
        ((Unitalization.tensor p n T S hS).map g).app X ≫
        ((Unitalization.tensor p n T S hS).obj Y').map f := by
  have h₁ : ((Unitalization.tensor p n T S hS).map f).app Y ≫
      (Unitalization.braidingIso p n hM X' Y).hom = (Unitalization.braidingIso p n hM X Y).hom ≫
        ((Unitalization.tensor p n T S hS).obj Y).map f :=
    congrArg (fun t => NatTrans.app t Y) ((Unitalization.braidingNatIso p n hM).hom.naturality f)
  have h₂ : ((Unitalization.tensor p n T S hS).obj X').map g ≫
      (Unitalization.braidingIso p n hM X' Y').hom = (Unitalization.braidingIso p n hM X' Y).hom ≫
        ((Unitalization.tensor p n T S hS).map g).app X' :=
    ((Unitalization.braidingNatIso p n hM).hom.app X').naturality g
  rw [h₂, reassoc_of% h₁, ((Unitalization.tensor p n T S hS).map g).naturality f]

/-- The `Mod`-part of the associator of `⊗⁺` is the associator of `Mod_{ℤ/pⁿℤ}`.
Catalogue: ht-con-unitalization-of-a-nonunital-symmetric-monoidal-z-p-nz-linea. -/
theorem associatorIso_fst [HasZeroObject A] (hM : Unitalization.MonoidalHypotheses p n T hS)
    (X Y Z : Unitalization A p n) :
    (Unitalization.associatorIso p n hM X Y Z).hom.1 =
      (MonoidalCategory.associator X.1 Y.1 Z.1).hom :=
  rfl

end Unitalization

section Agreement

open MonoidalCategory

variable (C : Type u) [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]

/-- Agreement with Mathlib: the associator, braiding and unitors of a symmetric monoidal category
(`MonoidalCategory` + `SymmetricCategory`) are `UnitalSymmetricMonoidal` data on its curried
tensor.
Catalogue: ht-con-unitalization-of-a-nonunital-symmetric-monoidal-z-p-nz-linea. -/
def unitalSymmetricMonoidalOfSymmetric : UnitalSymmetricMonoidal (curriedTensor C) where
  associator := curriedAssociatorNatIso C
  braiding := BraidedCategory.curriedBraidingNatIso C
  pentagon a b c d := MonoidalCategory.pentagon a b c d
  hexagon a b c := BraidedCategory.hexagon_forward a b c
  symmetry a b := SymmetricCategory.symmetry a b
  unit := 𝟙_ C
  leftUnitor := NatIso.ofComponents (fun X => λ_ X) fun f => leftUnitor_naturality f
  rightUnitor := NatIso.ofComponents (fun X => ρ_ X) fun f => rightUnitor_naturality f
  triangle a b := MonoidalCategory.triangle a b

end Agreement

section Converse

open MonoidalCategory

variable {A : Type u} [Category.{v} A] {S : A ⥤ A ⥤ A} (σ : UnitalSymmetricMonoidal S)

/-- The component `S(S(X, Y), Z) ⟶ S(X, S(Y, Z))` of the associator of `σ`, typed through `S`.
Catalogue: ht-con-unitalization-of-a-nonunital-symmetric-monoidal-z-p-nz-linea. -/
abbrev assocHom (X Y Z : A) : (S.obj ((S.obj X).obj Y)).obj Z ⟶ (S.obj X).obj ((S.obj Y).obj Z) :=
  ((σ.associator.hom.app X).app Y).app Z

/-- The monoidal structure data `X ⊗ Y = S X Y` of `UnitalSymmetricMonoidal S`.
Catalogue: ht-con-unitalization-of-a-nonunital-symmetric-monoidal-z-p-nz-linea. -/
abbrev monoidalCategoryStructOfUnital : MonoidalCategoryStruct A where
  tensorObj X Y := (S.obj X).obj Y
  whiskerLeft X _ _ g := (S.obj X).map g
  whiskerRight f Y := (S.map f).app Y
  tensorHom f g := (S.map f).app _ ≫ (S.obj _).map g
  tensorUnit := σ.unit
  associator X Y Z := ((σ.associator.app X).app Y).app Z
  leftUnitor X := σ.leftUnitor.app X
  rightUnitor X := σ.rightUnitor.app X

/-- Agreement with Mathlib, converse direction: `UnitalSymmetricMonoidal S` is a `MonoidalCategory`
with `X ⊗ Y = S X Y`.
Catalogue: ht-con-unitalization-of-a-nonunital-symmetric-monoidal-z-p-nz-linea. -/
@[instance_reducible]
def monoidalCategoryOfUnital : MonoidalCategory A :=
  letI := monoidalCategoryStructOfUnital σ
  MonoidalCategory.ofTensorHom
    (id_tensorHom_id := fun X₁ X₂ => by
      change (S.map (𝟙 X₁)).app X₂ ≫ (S.obj X₁).map (𝟙 X₂) = 𝟙 _
      simp only [CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp])
    (id_tensorHom := fun X _ _ f => by
      change (S.map (𝟙 X)).app _ ≫ (S.obj X).map f = (S.obj X).map f
      simp only [CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp])
    (tensorHom_id := fun f Y => by
      change (S.map f).app Y ≫ (S.obj _).map (𝟙 Y) = (S.map f).app Y
      simp only [CategoryTheory.Functor.map_id, Category.comp_id])
    (tensorHom_comp_tensorHom := fun {X₁ Y₁ Z₁ X₂ Y₂ Z₂} f₁ f₂ g₁ g₂ => by
      change ((S.map f₁).app X₂ ≫ (S.obj Y₁).map f₂) ≫ ((S.map g₁).app Y₂ ≫ (S.obj Z₁).map g₂) =
        (S.map (f₁ ≫ g₁)).app X₂ ≫ (S.obj Z₁).map (f₂ ≫ g₂)
      simp only [CategoryTheory.Functor.map_comp, NatTrans.comp_app, Category.assoc,
        NatTrans.naturality_assoc])
    (associator_naturality := fun {X₁ X₂ X₃ Y₁ Y₂ Y₃} f₁ f₂ f₃ => by
      have h₁ : (S.map ((S.map f₁).app X₂)).app X₃ ≫ (assocHom σ Y₁ X₂ X₃) =
          (assocHom σ X₁ X₂ X₃) ≫ (S.map f₁).app ((S.obj X₂).obj X₃) :=
        congrArg (fun t => NatTrans.app (NatTrans.app t X₂) X₃) (σ.associator.hom.naturality f₁)
      have h₂ : (S.map ((S.obj Y₁).map f₂)).app X₃ ≫ (assocHom σ Y₁ Y₂ X₃) =
          (assocHom σ Y₁ X₂ X₃) ≫ (S.obj Y₁).map ((S.map f₂).app X₃) :=
        congrArg (fun t => NatTrans.app t X₃) ((σ.associator.hom.app Y₁).naturality f₂)
      have h₃ : (S.obj ((S.obj Y₁).obj Y₂)).map f₃ ≫ (assocHom σ Y₁ Y₂ Y₃) =
          (assocHom σ Y₁ Y₂ X₃) ≫ (S.obj Y₁).map ((S.obj Y₂).map f₃) :=
        ((σ.associator.hom.app Y₁).app Y₂).naturality f₃
      change ((S.map ((S.map f₁).app X₂ ≫ (S.obj Y₁).map f₂)).app X₃ ≫
          (S.obj ((S.obj Y₁).obj Y₂)).map f₃) ≫ (assocHom σ Y₁ Y₂ Y₃) =
        (assocHom σ X₁ X₂ X₃) ≫
          ((S.map f₁).app ((S.obj X₂).obj X₃) ≫ (S.obj Y₁).map ((S.map f₂).app X₃ ≫
            (S.obj Y₂).map f₃))
      rw [CategoryTheory.Functor.map_comp, NatTrans.comp_app, Category.assoc, Category.assoc, h₃,
        reassoc_of% h₂, reassoc_of% h₁, CategoryTheory.Functor.map_comp])
    (leftUnitor_naturality := fun {X Y} f => by
      change ((S.map (𝟙 σ.unit)).app X ≫ (S.obj σ.unit).map f) ≫ σ.leftUnitor.hom.app Y =
        σ.leftUnitor.hom.app X ≫ f
      rw [CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp]
      exact σ.leftUnitor.hom.naturality f)
    (rightUnitor_naturality := fun {X Y} f => by
      change ((S.map f).app σ.unit ≫ (S.obj Y).map (𝟙 σ.unit)) ≫ σ.rightUnitor.hom.app Y =
        σ.rightUnitor.hom.app X ≫ f
      rw [CategoryTheory.Functor.map_id, Category.comp_id]
      exact σ.rightUnitor.hom.naturality f)
    (pentagon := fun W X Y Z => by
      change ((S.map ((assocHom σ W X Y))).app Z ≫
          (S.obj _).map (𝟙 Z)) ≫ (assocHom σ W ((S.obj X).obj Y) Z) ≫
          ((S.map (𝟙 W)).app _ ≫ (S.obj W).map ((assocHom σ X Y Z))) =
        (assocHom σ ((S.obj W).obj X) Y Z) ≫
          (assocHom σ W X ((S.obj Y).obj Z))
      simp only [CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp, Category.comp_id]
      exact σ.pentagon W X Y Z)
    (triangle := fun X Y => by
      change assocHom σ X σ.unit Y ≫
          ((S.map (𝟙 X)).app _ ≫ (S.obj X).map (σ.leftUnitor.hom.app Y)) =
        (S.map (σ.rightUnitor.hom.app X)).app Y ≫ (S.obj _).map (𝟙 Y)
      simp only [CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp, Category.comp_id]
      exact σ.triangle X Y)

/-- Agreement with Mathlib, converse direction: the braiding of `UnitalSymmetricMonoidal S` makes
`monoidalCategoryOfUnital σ` a `SymmetricCategory` (the reverse hexagon follows from the forward
one and symmetry).
Catalogue: ht-con-unitalization-of-a-nonunital-symmetric-monoidal-z-p-nz-linea. -/
@[instance_reducible]
def symmetricCategoryOfUnital :
    letI := monoidalCategoryOfUnital σ
    SymmetricCategory A :=
  letI := monoidalCategoryOfUnital σ
  have sb : ∀ a b, (σ.braiding.hom.app a).app b = ((σ.braiding.app b).app a).inv :=
    fun a b => (Iso.inv_ext (σ.symmetry b a)).symm
  { braiding := fun X Y => (σ.braiding.app X).app Y
    braiding_naturality_right := fun X {Y Z} f => by
      change (S.obj X).map f ≫ (σ.braiding.hom.app X).app Z =
        (σ.braiding.hom.app X).app Y ≫ (S.map f).app X
      exact (σ.braiding.hom.app X).naturality f
    braiding_naturality_left := fun {X Y} f Z => by
      change (S.map f).app Z ≫ (σ.braiding.hom.app Y).app Z =
        (σ.braiding.hom.app X).app Z ≫ (S.obj Z).map f
      exact congrArg (fun t => NatTrans.app t Z) (σ.braiding.hom.naturality f)
    hexagon_forward := fun X Y Z => σ.hexagon X Y Z
    hexagon_reverse := fun X Y Z => by
      have H : (((σ.associator.app Z).app X).app Y ≪≫ (σ.braiding.app Z).app ((S.obj X).obj Y)) ≪≫
          ((σ.associator.app X).app Y).app Z = ((S.mapIso ((σ.braiding.app Z).app X)).app Y ≪≫
          ((σ.associator.app X).app Z).app Y) ≪≫ (S.obj X).mapIso ((σ.braiding.app Z).app Y) :=
        Iso.ext ((Category.assoc _ _ _).trans
          ((σ.hexagon Z X Y).trans (Category.assoc _ _ _).symm))
      change ((σ.associator.inv.app X).app Y).app Z ≫
          (σ.braiding.hom.app ((S.obj X).obj Y)).app Z ≫ ((σ.associator.inv.app Z).app X).app Y =
        (S.obj X).map ((σ.braiding.hom.app Y).app Z) ≫ ((σ.associator.inv.app X).app Z).app Y ≫
          (S.map ((σ.braiding.hom.app X).app Z)).app Y
      rw [sb ((S.obj X).obj Y) Z, sb Y Z, sb X Z]
      exact congrArg Iso.inv H
    symmetry := fun X Y => σ.symmetry X Y }

/-- `monoidalCategoryOfUnital σ` has tensor `X ⊗ Y = S X Y` (agreement on objects).
Catalogue: ht-con-unitalization-of-a-nonunital-symmetric-monoidal-z-p-nz-linea. -/
theorem monoidalCategoryOfUnital_tensorObj (X Y : A) :
    (letI := monoidalCategoryOfUnital σ; X ⊗ Y) = (S.obj X).obj Y :=
  rfl

end Converse

section Action

open MonoidalCategory MonoidalLeftAction

variable {A : Type u} [Category.{v} A] [Preadditive A] [HasBinaryCoproducts A] [HasZeroObject A]
  (p n : ℕ) {T : AbTensoring A} {S : A ⥤ A ⥤ A} {hS : Unitalization.TensorHypotheses p n S}
  (hM : Unitalization.MonoidalHypotheses p n T hS)

/-- The component `(M ⊗ M') ⊗ C ⟶ M ⊗ (M' ⊗ C)` of `hM.actionAssoc`, typed through `zmodTensor`.
Catalogue: ht-con-unitalization-of-a-nonunital-symmetric-monoidal-z-p-nz-linea. -/
abbrev actAssocHom (M M' : ModuleCat.{0} (ZMod (p ^ n))) (C : A) :
    ((T.zmodTensor p n).obj (M ⊗ M')).obj C ⟶
      ((T.zmodTensor p n).obj M).obj (((T.zmodTensor p n).obj M').obj C) :=
  ((hM.actionAssoc.hom.app M).app M').app C

/-- Agreement with Mathlib: the action fields of `MonoidalHypotheses` (`actionAssoc`, the action
pentagon and the unit laws against `zmodUnitIso`) make the `Mod_{ℤ/pⁿℤ}`-tensoring a
`MonoidalLeftAction`, with `M ⊙ₗ C = (T.zmodTensor p n).obj M).obj C`.
Catalogue: ht-con-unitalization-of-a-nonunital-symmetric-monoidal-z-p-nz-linea. -/
@[instance_reducible]
def monoidalLeftActionOfHypotheses : MonoidalLeftAction (ModuleCat.{0} (ZMod (p ^ n))) A where
  actionObj M C := ((T.zmodTensor p n).obj M).obj C
  actionHomLeft f C := ((T.zmodTensor p n).map f).app C
  actionHomRight M _ _ g := ((T.zmodTensor p n).obj M).map g
  actionAssocIso M M' C := ((hM.actionAssoc.app M).app M').app C
  actionUnitIso C := (Unitalization.zmodUnitIso p n T hS.isZModLinear).app C
  actionHom_def _ _ := rfl
  actionHomRight_id M C := CategoryTheory.Functor.map_id _ _
  id_actionHomLeft M C := by
    simp only [CategoryTheory.Functor.map_id, NatTrans.id_app]
  actionHom_comp f₁ f₂ g₁ g₂ := by
    simp only [CategoryTheory.Functor.map_comp, NatTrans.comp_app, Category.assoc,
      NatTrans.naturality_assoc]
  actionAssocIso_hom_naturality {c₁ c₂ c₃ c₄ d₁ d₂} f g h := by
    have h₁ : ((T.zmodTensor p n).map (f ▷ c₃)).app d₁ ≫ actAssocHom p n hM c₂ c₃ d₁ =
        actAssocHom p n hM c₁ c₃ d₁ ≫ ((T.zmodTensor p n).map f).app
          (((T.zmodTensor p n).obj c₃).obj d₁) :=
      congrArg (fun t => NatTrans.app (NatTrans.app t c₃) d₁) (hM.actionAssoc.hom.naturality f)
    have h₂ : ((T.zmodTensor p n).map (c₂ ◁ g)).app d₁ ≫ actAssocHom p n hM c₂ c₄ d₁ =
        actAssocHom p n hM c₂ c₃ d₁ ≫ ((T.zmodTensor p n).obj c₂).map
          (((T.zmodTensor p n).map g).app d₁) :=
      congrArg (fun t => NatTrans.app t d₁) ((hM.actionAssoc.hom.app c₂).naturality g)
    have h₃ : ((T.zmodTensor p n).obj (c₂ ⊗ c₄)).map h ≫ actAssocHom p n hM c₂ c₄ d₂ =
        actAssocHom p n hM c₂ c₄ d₁ ≫ ((T.zmodTensor p n).obj c₂).map
          (((T.zmodTensor p n).obj c₄).map h) :=
      ((hM.actionAssoc.hom.app c₂).app c₄).naturality h
    change (((T.zmodTensor p n).map (f ⊗ₘ g)).app d₁ ≫ ((T.zmodTensor p n).obj (c₂ ⊗ c₄)).map h) ≫
        actAssocHom p n hM c₂ c₄ d₂ = actAssocHom p n hM c₁ c₃ d₁ ≫
          (((T.zmodTensor p n).map f).app _ ≫ ((T.zmodTensor p n).obj c₂).map
            (((T.zmodTensor p n).map g).app d₁ ≫ ((T.zmodTensor p n).obj c₄).map h))
    rw [Category.assoc, h₃, tensorHom_def, CategoryTheory.Functor.map_comp, NatTrans.comp_app,
      Category.assoc, reassoc_of% h₂, reassoc_of% h₁, CategoryTheory.Functor.map_comp]
  actionUnitIso_hom_naturality f :=
    ((Unitalization.zmodUnitIso p n T hS.isZModLinear).hom.naturality f).symm
  whiskerLeft_actionHomLeft c {c' c''} f d := by
    have h : ((T.zmodTensor p n).map (c ◁ f)).app d ≫ actAssocHom p n hM c c'' d =
        actAssocHom p n hM c c' d ≫ ((T.zmodTensor p n).obj c).map
          (((T.zmodTensor p n).map f).app d) :=
      congrArg (fun t => NatTrans.app t d) ((hM.actionAssoc.hom.app c).naturality f)
    change ((T.zmodTensor p n).map (c ◁ f)).app d = actAssocHom p n hM c c' d ≫
      ((T.zmodTensor p n).obj c).map (((T.zmodTensor p n).map f).app d) ≫
        (((hM.actionAssoc.app c).app c'').app d).inv
    exact ((Iso.eq_comp_inv (((hM.actionAssoc.app c).app c'').app d)).mpr h).trans
      (Category.assoc _ _ _)
  whiskerRight_actionHomLeft {c c'} c'' f d := by
    have h : ((T.zmodTensor p n).map (f ▷ c'')).app d ≫ actAssocHom p n hM c' c'' d =
        actAssocHom p n hM c c'' d ≫ ((T.zmodTensor p n).map f).app
          (((T.zmodTensor p n).obj c'').obj d) :=
      congrArg (fun t => NatTrans.app (NatTrans.app t c'') d) (hM.actionAssoc.hom.naturality f)
    change ((T.zmodTensor p n).map (f ▷ c'')).app d = actAssocHom p n hM c c'' d ≫
      ((T.zmodTensor p n).map f).app (((T.zmodTensor p n).obj c'').obj d) ≫
        (((hM.actionAssoc.app c').app c'').app d).inv
    exact ((Iso.eq_comp_inv (((hM.actionAssoc.app c').app c'').app d)).mpr h).trans
      (Category.assoc _ _ _)
  associator_actionHom c₁ c₂ c₃ d := hM.actionPentagon c₁ c₂ c₃ d
  leftUnitor_actionHom c d := (hM.actionUnit_left c d).symm
  rightUnitor_actionHom c d := (hM.actionUnit_right c d).symm

/-- The action of `monoidalLeftActionOfHypotheses` on objects is `zmodTensor`.
Catalogue: ht-con-unitalization-of-a-nonunital-symmetric-monoidal-z-p-nz-linea. -/
theorem monoidalLeftActionOfHypotheses_actionObj (M : ModuleCat.{0} (ZMod (p ^ n))) (C : A) :
    (monoidalLeftActionOfHypotheses p n hM).actionObj M C = ((T.zmodTensor p n).obj M).obj C :=
  rfl

end Action

section Augmentation

open MonoidalCategory

variable (R : Type) [CommRing R]

/-- `tensorRight C` on `Mod_R` preserves colimits (it is `tensorLeft C` up to the braiding). -/
theorem preservesColimits_tensorRight (C : ModuleCat.{0} R) :
    PreservesColimitsOfSize.{0, 0} ((curriedTensor (ModuleCat.{0} R)).flip.obj C) :=
  have := (ihom.adjunction C).leftAdjoint_preservesColimits
  preservesColimits_of_natIso (F := tensorLeft C) (G := (curriedTensor _).flip.obj C)
    (NatIso.ofComponents (fun X => β_ C X)
    fun f => BraidedCategory.braiding_naturality_right C f)

/-- `Mod_R` tensored over `Ab` by `M ⊗ C = (R ⊗_ℤ M) ⊗_R C`. -/
def moduleTensoring : AbTensoring (ModuleCat.{0} R) where
  tensor := ModuleCat.extendScalars (Int.castRingHom R) ⋙ curriedTensor _
  unitIso := NatIso.ofComponents
    (fun C => whiskerRightIso
        (Functor.Monoidal.εIso (ModuleCat.extendScalars (Int.castRingHom R))).symm C ≪≫ λ_ C)
    fun f => by
      simp only [Functor.comp_obj, curriedTensor_obj_obj, Functor.id_obj, curriedTensor_obj_map,
        Iso.trans_hom, whiskerRightIso_hom, Iso.symm_hom, Functor.id_map, Category.assoc]
      rw [whisker_exchange_assoc, leftUnitor_naturality]
  preservesColimits_left C :=
    have := preservesColimits_tensorRight R C
    have : PreservesColimitsOfSize.{0, 0} (ModuleCat.extendScalars (Int.castRingHom R)) :=
      (ModuleCat.extendRestrictScalarsAdj _).leftAdjoint_preservesColimits
    inferInstanceAs (PreservesColimitsOfSize.{0, 0}
      (ModuleCat.extendScalars (Int.castRingHom R) ⋙ (curriedTensor _).flip.obj C))
  preservesColimits_right M := (ihom.adjunction _).leftAdjoint_preservesColimits

variable (p n : ℕ)

/-- `Mod_{ℤ/pⁿ}` with `⊗_{ℤ/pⁿ}` satisfies the hypotheses of Construction 1.4.2. -/
theorem zmodTensorHypotheses :
    Unitalization.TensorHypotheses p n (curriedTensor (ModuleCat.{0} (ZMod (p ^ n)))) where
  isZModLinear M N f := by
    ext x
    change (p ^ n) • f.hom x = 0
    rw [← Nat.cast_smul_eq_nsmul (ZMod (p ^ n)), ZMod.natCast_self, zero_smul]
  preservesColimits_left C := preservesColimits_tensorRight _ C
  preservesColimits_right C := (ihom.adjunction C).leftAdjoint_preservesColimits

/-- Restriction along `ℤ → ℤ/pⁿ` is full (every additive map is `ℤ/pⁿ`-linear). -/
instance : (ModuleCat.restrictScalars.{0} (Int.castRingHom (ZMod (p ^ n)))).Full where
  map_surjective {M N} g := ⟨ModuleCat.ofHom
    { toFun := g.hom
      map_add' := g.hom.map_add
      map_smul' := fun r m => by
        obtain ⟨k, rfl⟩ := ZMod.intCast_surjective r
        exact g.hom.map_smul k m }, rfl⟩

/-- `ℤ/pⁿ ⊗_ℤ M ≅ M` for a `ℤ/pⁿ`-module `M` (counit of extension of scalars). -/
def zmodCounitIso (M : ModuleCat.{0} (ZMod (p ^ n))) :
    (ModuleCat.extendScalars (Int.castRingHom (ZMod (p ^ n)))).obj
      ((ModuleCat.restrictScalars (Int.castRingHom (ZMod (p ^ n)))).obj M) ≅ M :=
  asIso ((ModuleCat.extendRestrictScalarsAdj (Int.castRingHom (ZMod (p ^ n)))).counit.app M)

/-- The augmentation `Mod_{ℤ/pⁿ}⁺ → Mod_{ℤ/pⁿ}`, `(M, C) ↦ M ⊕ C`. -/
@[simps]
def augmentation : Unitalization (ModuleCat.{0} (ZMod (p ^ n))) p n ⥤
    ModuleCat.{0} (ZMod (p ^ n)) where
  obj X := X.1 ⨿ X.2
  map f := coprod.map f.1 f.2
  map_id _ := coprod.map_id_id
  map_comp _ _ := (coprod.map_map _ _ _ _).symm

/-- Distributivity `(M ⊗ M') ⊕ ((M ⊗ C' ⊕ M' ⊗ C) ⊕ C ⊗ C') → (M ⊕ C) ⊗ (M' ⊕ C')`. -/
def augTensorHom (X Y : Unitalization (ModuleCat.{0} (ZMod (p ^ n))) p n) :
    (augmentation p n).obj
      (((Unitalization.tensor p n (moduleTensoring _) _ (zmodTensorHypotheses p n)).obj X).obj Y) ⟶
      (augmentation p n).obj X ⊗ (augmentation p n).obj Y :=
  coprod.desc (coprod.inl ⊗ₘ coprod.inl) (coprod.desc (coprod.desc
    ((zmodCounitIso p n X.1).hom ▷ Y.2 ≫ (coprod.inl ⊗ₘ coprod.inr))
    ((zmodCounitIso p n Y.1).hom ▷ X.2 ≫ (β_ Y.1 X.2).hom ≫ (coprod.inr ⊗ₘ coprod.inl)))
    (coprod.inr ⊗ₘ coprod.inr))

/-- The distributivity map through the coproduct comparisons of `- ⊗ -`. -/
theorem augTensorHom_eq (X Y : Unitalization (ModuleCat.{0} (ZMod (p ^ n))) p n) :
    augTensorHom p n X Y =
      coprod.map (𝟙 _) (coprod.map (coprod.map ((zmodCounitIso p n X.1).hom ▷ Y.2)
        ((zmodCounitIso p n Y.1).hom ▷ X.2 ≫ (β_ Y.1 X.2).hom)) (𝟙 _)) ≫
      coprod.map (𝟙 _) (coprod.associator _ _ _).hom ≫ (coprod.associator _ _ _).inv ≫
      coprod.map (coprodComparison (tensorLeft X.1) Y.1 Y.2)
        (coprodComparison (tensorLeft X.2) Y.1 Y.2) ≫
      coprodComparison ((curriedTensor _).flip.obj (Y.1 ⨿ Y.2)) X.1 X.2 := by
  dsimp [augTensorHom, augmentation, Unitalization.tensor, Functor.curryObj, Functor.uncurry,
    coprod.functor]
  refine coprod.hom_ext ?_ (coprod.hom_ext (coprod.hom_ext ?_ ?_) ?_)
  all_goals simp only [coprod.inl_desc, coprod.inr_desc, Category.assoc,
    coprod.inl_map_assoc, coprod.inr_map_assoc, coprod.inl_desc_assoc, coprod.inr_desc_assoc,
    Category.id_comp, coprod.associator_hom, coprod.associator_inv, coprod.map_desc,
    coprodComparison, coprod.desc_comp, tensorHom_def', Functor.flip_obj_map,
    curriedTensor_map_app, curriedTensor_obj_map]
  all_goals rfl

/-- The distributivity map is an isomorphism. -/
instance (X Y : Unitalization (ModuleCat.{0} (ZMod (p ^ n))) p n) :
    IsIso (augTensorHom p n X Y) := by
  have := preservesColimits_tensorRight _ (Y.1 ⨿ Y.2)
  have : PreservesColimitsOfSize.{0, 0} (tensorLeft X.1) :=
    (ihom.adjunction X.1).leftAdjoint_preservesColimits
  have : PreservesColimitsOfSize.{0, 0} (tensorLeft X.2) :=
    (ihom.adjunction X.2).leftAdjoint_preservesColimits
  rw [augTensorHom_eq]
  have : IsIso ((zmodCounitIso p n Y.1).hom ▷ X.2 ≫ (β_ Y.1 X.2).hom) := inferInstance
  have : IsIso ((zmodCounitIso p n X.1).hom ▷ Y.2) := inferInstance
  have : IsIso (coprodComparison (tensorLeft X.1) Y.1 Y.2) := inferInstance
  have : IsIso (coprodComparison (tensorLeft X.2) Y.1 Y.2) := inferInstance
  have hT : IsIso (coprodComparison
      ((curriedTensor (ModuleCat.{0} (ZMod (p ^ n)))).flip.obj (Y.1 ⨿ Y.2)) X.1 X.2) :=
    inferInstance
  refine IsIso.comp_isIso' ?_ (IsIso.comp_isIso' ?_ (IsIso.comp_isIso' ?_
    (IsIso.comp_isIso' ?_ ?_)))
  · exact (coprod.mapIso (Iso.refl _) (coprod.mapIso (coprod.mapIso
      (asIso ((zmodCounitIso p n X.1).hom ▷ Y.2))
      (asIso ((zmodCounitIso p n Y.1).hom ▷ X.2 ≫ (β_ Y.1 X.2).hom))) (Iso.refl _))).isIso_hom
  · exact (coprod.mapIso (Iso.refl _) (coprod.associator _ _ _)).isIso_hom
  · infer_instance
  · exact (coprod.mapIso (asIso (coprodComparison (tensorLeft X.1) Y.1 Y.2))
      (asIso (coprodComparison (tensorLeft X.2) Y.1 Y.2))).isIso_hom
  · exact hT

/-- Naturality of the distributivity map in the second variable. -/
theorem augTensorHom_natural_right (X : Unitalization (ModuleCat.{0} (ZMod (p ^ n))) p n)
    {Y Y' : Unitalization (ModuleCat.{0} (ZMod (p ^ n))) p n} (g : Y ⟶ Y') :
    (augmentation p n).map (((Unitalization.tensor p n (moduleTensoring _) _
        (zmodTensorHypotheses p n)).obj X).map g) ≫ augTensorHom p n X Y' =
      augTensorHom p n X Y ≫ ((augmentation p n).obj X ◁ (augmentation p n).map g) := by
  dsimp [augTensorHom, augmentation, Unitalization.tensor, Functor.curryObj, Functor.uncurry,
    coprod.functor, moduleTensoring, AbTensoring.zmodTensor, zmodCounitIso]
  refine coprod.hom_ext ?_ (coprod.hom_ext (coprod.hom_ext ?_ ?_) ?_)
  all_goals simp only [coprod.map_desc, coprod.inl_desc, coprod.inr_desc, Category.assoc,
    coprod.inl_desc_assoc, coprod.inr_desc_assoc, Category.id_comp]
  all_goals simp only [← tensorHom_id, ← id_tensorHom, tensorHom_comp_tensorHom,
    tensorHom_comp_tensorHom_assoc,
    Category.id_comp, Category.comp_id, Category.assoc, coprod.inl_map, coprod.inr_map,
    Adjunction.counit_naturality, Adjunction.counit_naturality_assoc, coprod.map_map,
    BraidedCategory.braiding_naturality_assoc]

/-- Naturality of the distributivity map in the first variable. -/
theorem augTensorHom_natural_left {X X' : Unitalization (ModuleCat.{0} (ZMod (p ^ n))) p n}
    (f : X ⟶ X') (Y : Unitalization (ModuleCat.{0} (ZMod (p ^ n))) p n) :
    (augmentation p n).map (((Unitalization.tensor p n (moduleTensoring _) _
        (zmodTensorHypotheses p n)).map f).app Y) ≫ augTensorHom p n X' Y =
      augTensorHom p n X Y ≫ ((augmentation p n).map f ▷ (augmentation p n).obj Y) := by
  dsimp [augTensorHom, augmentation, Unitalization.tensor, Functor.curryObj, Functor.uncurry,
    coprod.functor, moduleTensoring, AbTensoring.zmodTensor, zmodCounitIso]
  refine coprod.hom_ext ?_ (coprod.hom_ext (coprod.hom_ext ?_ ?_) ?_)
  all_goals simp only [coprod.map_desc, coprod.inl_desc, coprod.inr_desc, Category.assoc,
    coprod.inl_desc_assoc, coprod.inr_desc_assoc, Category.id_comp]
  all_goals simp only [← tensorHom_id, ← id_tensorHom, tensorHom_comp_tensorHom,
    tensorHom_comp_tensorHom_assoc,
    Category.id_comp, Category.comp_id, Category.assoc, coprod.inl_map, coprod.inr_map,
    Adjunction.counit_naturality, Adjunction.counit_naturality_assoc, coprod.map_map,
    BraidedCategory.braiding_naturality_assoc]

/-- The augmentation is left adjoint to the diagonal `C ↦ (C, C)`. -/
def diagAdjunction :
    augmentation p n ⊣
      (𝟭 (ModuleCat.{0} (ZMod (p ^ n)))).prod' (𝟭 (ModuleCat.{0} (ZMod (p ^ n)))) :=
  Adjunction.mkOfHomEquiv
    { homEquiv X Y :=
        { toFun f := (coprod.inl ≫ f, coprod.inr ≫ f)
          invFun g := coprod.desc g.1 g.2
          left_inv f := coprod.hom_ext (coprod.inl_desc _ _) (coprod.inr_desc _ _)
          right_inv g := Prod.ext (coprod.inl_desc _ _) (coprod.inr_desc _ _) }
      homEquiv_naturality_left_symm f g := by
        change coprod.desc (f.1 ≫ g.1) (f.2 ≫ g.2) = (augmentation p n).map f ≫ coprod.desc g.1 g.2
        refine coprod.hom_ext ?_ ?_ <;> simp only [Functor.prod'_obj, Functor.id_obj, augmentation,
          prod_Hom, coprod.map_desc]
      homEquiv_naturality_right f g := by
        change (coprod.inl ≫ f ≫ g, coprod.inr ≫ f ≫ g) =
          ((coprod.inl ≫ f) ≫ g, (coprod.inr ≫ f) ≫ g)
        exact Prod.ext (Category.assoc _ _ _).symm (Category.assoc _ _ _).symm }

/-- MODEL (non-degenerate) of `TensorExtension`: the augmentation `Mod_{ℤ/pⁿ}⁺ → Mod_{ℤ/pⁿ}`,
`(M, C) ↦ M ⊕ C`, extends the identity of `Mod_{ℤ/pⁿ}` and carries `⊗⁺` (for `S = ⊗`) to `⊗` by
distributivity.
Catalogue: ht-con-unitalization-of-a-nonunital-symmetric-monoidal-z-p-nz-linea. -/
def augmentationTensorExtension :
    Unitalization.TensorExtension p n (moduleTensoring _)
      (curriedTensor (ModuleCat.{0} (ZMod (p ^ n))))
      (zmodTensorHypotheses p n) (curriedTensor (ModuleCat.{0} (ZMod (p ^ n)))) (𝟭 _) where
  functor := augmentation p n
  extendIso := NatIso.ofComponents
    (fun C => Unitalization.initialCoprodIso (isZero_zero _).isInitial)
    fun f => coprod.hom_ext ((isZero_zero _).isInitial.hom_ext _ _) (by
      simp only [augmentation, Unitalization.incl, Unitalization.initialCoprodIso, Functor.comp_map,
        Functor.uncurry_obj_map, Functor.prod'_map, Functor.id_map, Category.assoc,
        coprod.functor_map_app, coprod.functor_obj_map, Functor.id_obj, Functor.comp_obj]
      simp only [augmentation_map, Functor.comp_map, Unitalization.incl,
        Unitalization.initialCoprodIso,
        Functor.prod'_map, Functor.const_obj_map, Functor.id_map, coprod.map_desc]
      erw [coprod.inr_desc, coprod.inr_desc_assoc, Category.id_comp, Category.comp_id])
  tensorIso := NatIso.ofComponents (fun X => NatIso.ofComponents
      (fun Y => asIso (augTensorHom p n X Y))
      (fun g => augTensorHom_natural_right p n X g))
    (fun f => NatTrans.ext (funext fun Y => augTensorHom_natural_left p n f Y))
  preservesColimits := (diagAdjunction p n).leftAdjoint_preservesColimits

/-- The augmentation model at `p = 2`, `n = 1`.
Catalogue: ht-con-unitalization-of-a-nonunital-symmetric-monoidal-z-p-nz-linea. -/
theorem augmentation_tensorExtension :
    Nonempty (Unitalization.TensorExtension 2 1 (moduleTensoring (ZMod (2 ^ 1)))
      (curriedTensor (ModuleCat.{0} (ZMod (2 ^ 1)))) (zmodTensorHypotheses 2 1)
      (curriedTensor (ModuleCat.{0} (ZMod (2 ^ 1)))) (𝟭 _)) :=
  ⟨augmentationTensorExtension 2 1⟩

end Augmentation

namespace ZModHyp

section Hypotheses

open MonoidalCategory
open scoped ChangeOfRings

variable (p n : ℕ)

local notation "R" => ZMod (p ^ n)

/-- `ℤ/pⁿ ⊗_ℤ M ≅ M`, naturally in `M`. -/
def zmodCounitNatIso :
    ModuleCat.restrictScalars.{0} (Int.castRingHom (ZMod (p ^ n))) ⋙
      ModuleCat.extendScalars (Int.castRingHom (ZMod (p ^ n))) ≅ 𝟭 _ :=
  NatIso.ofComponents (DieudonneTorsionSanity.zmodCounitIso p n)
    fun f =>
      (ModuleCat.extendRestrictScalarsAdj (Int.castRingHom (ZMod (p ^ n)))).counit.naturality f

/-- The tensoring `(ℤ/pⁿ ⊗_ℤ M) ⊗ C` is `M ⊗ C`. -/
def zmodTensorIso :
    (DieudonneTorsionSanity.moduleTensoring (ZMod (p ^ n))).zmodTensor p n ≅
      curriedTensor (ModuleCat.{0} (ZMod (p ^ n))) :=
  (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight (zmodCounitNatIso p n) _ ≪≫
    Functor.leftUnitor _

/-- The induced `Mod_{ℤ/pⁿ}`-tensoring of `moduleTensoring`. -/
abbrev zT := (DieudonneTorsionSanity.moduleTensoring (ZMod (p ^ n))).zmodTensor p n

/-- `ℤ/pⁿ ⊗_ℤ M`. -/
abbrev E (M : ModuleCat.{0} (ZMod (p ^ n))) : ModuleCat.{0} (ZMod (p ^ n)) :=
  (ModuleCat.restrictScalars (Int.castRingHom (ZMod (p ^ n))) ⋙
    ModuleCat.extendScalars (Int.castRingHom (ZMod (p ^ n)))).obj M

/-- `1 ⊗ m ∈ ℤ/pⁿ ⊗_ℤ M`. -/
def one {M : ModuleCat.{0} (ZMod (p ^ n))} (m : M) : E p n M :=
  (1 : ZMod (p ^ n)) ⊗ₜ[ℤ, Int.castRingHom (ZMod (p ^ n))] m

theorem counit_one {M : ModuleCat.{0} (ZMod (p ^ n))} (m : M) :
    ((ModuleCat.extendRestrictScalarsAdj (Int.castRingHom (ZMod (p ^ n)))).counit.app M).hom
      (one p n m) = m :=
  ModuleCat.extendRestrictScalarsAdj_counit_app_apply_one_tmul _ M m

/-- `ℤ/pⁿ ⊗_ℤ M ≅ M`. -/
abbrev counitIso (M : ModuleCat.{0} (ZMod (p ^ n))) : E p n M ≅ M :=
  DieudonneTorsionSanity.zmodCounitIso p n M

theorem counitIso_inv_apply {M : ModuleCat.{0} (ZMod (p ^ n))} (m : M) :
    (counitIso p n M).inv.hom m = one p n m := by
  have h : ∀ x y : E p n M, (counitIso p n M).hom.hom x = (counitIso p n M).hom.hom y → x = y :=
    fun x y hxy => by
      have hx := congrArg (fun φ => φ.hom x) (counitIso p n M).hom_inv_id
      have hy := congrArg (fun φ => φ.hom y) (counitIso p n M).hom_inv_id
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_id,
        LinearMap.id_apply] at hx hy
      rw [← hx, ← hy, hxy]
  apply h
  have := congrArg (fun φ => φ.hom m) (counitIso p n M).inv_hom_id
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_id,
    LinearMap.id_apply] at this
  rw [this]
  exact (counit_one p n m).symm

theorem E_ext {M N : ModuleCat.{0} (ZMod (p ^ n))} {f g : E p n M ⟶ N}
    (h : ∀ m, f.hom (one p n m) = g.hom (one p n m)) : f = g :=
  ModuleCat.ExtendScalars.hom_ext h

section Elements

theorem comp_hom_apply {X Y Z : ModuleCat.{0} (ZMod (p ^ n))} (f : X ⟶ Y) (g : Y ⟶ Z) (x : X) :
    (f ≫ g).hom x = g.hom (f.hom x) := rfl

variable {M N K : ModuleCat.{0} (ZMod (p ^ n))}

theorem wr_tmul (f : M ⟶ N) (m : M) (k : K) : (f ▷ K).hom (m ⊗ₜ k) = f.hom m ⊗ₜ k := rfl

theorem lu_tmul (r : ZMod (p ^ n)) (m : M) :
    (λ_ M).hom.hom (r ⊗ₜ[ZMod (p ^ n)] m) = r • m :=
  ModuleCat.MonoidalCategory.leftUnitor_hom_apply r m

theorem ru_tmul (r : ZMod (p ^ n)) (m : M) :
    (ρ_ M).hom.hom (m ⊗ₜ[ZMod (p ^ n)] r) = r • m :=
  ModuleCat.MonoidalCategory.rightUnitor_hom_apply m r

end Elements

/-- The generator `(1 ⊗ m) ⊗ c` of `M ⊗ C = (ℤ/pⁿ ⊗_ℤ M) ⊗_{ℤ/pⁿ} C`. -/
def gen {M C : ModuleCat.{0} (ZMod (p ^ n))} (m : M) (c : C) : ((zT p n).obj M).obj C :=
  (one p n m ⊗ₜ[ZMod (p ^ n)] c : E p n M ⊗ C)

theorem gen_ext {M C N : ModuleCat.{0} (ZMod (p ^ n))} {f g : ((zT p n).obj M).obj C ⟶ N}
    (h : ∀ m c, f.hom (gen p n m c) = g.hom (gen p n m c)) : f = g := by
  refine ModuleCat.MonoidalCategory.tensor_ext (M₁ := E p n M) fun x c => ?_
  have := E_ext p n (N := N) (f := ((MonoidalClosed.curry f).hom c : E p n M ⟶ N))
    (g := ((MonoidalClosed.curry g).hom c : E p n M ⟶ N)) (fun m => h m c)
  exact congrArg (fun φ => φ.hom x) this

theorem zmodTensorIso_hom_gen {M C : ModuleCat.{0} (ZMod (p ^ n))} (m : M) (c : C) :
    (((zmodTensorIso p n).hom.app M).app C).hom (gen p n m c) = m ⊗ₜ c := by
  change ((counitIso p n M).hom ▷ C).hom (one p n m ⊗ₜ[ZMod (p ^ n)] c) = _
  rw [ModuleCat.MonoidalCategory.whiskerRight_apply]
  exact congrArg (· ⊗ₜ c) (counit_one p n m)

theorem zmodTensorIso_inv_tmul {M C : ModuleCat.{0} (ZMod (p ^ n))} (m : M) (c : C) :
    (((zmodTensorIso p n).inv.app M).app C).hom (m ⊗ₜ c) = gen p n m c := by
  change ((counitIso p n M).inv ▷ C).hom (m ⊗ₜ[ZMod (p ^ n)] c) = _
  rw [ModuleCat.MonoidalCategory.whiskerRight_apply, counitIso_inv_apply]
  rfl

theorem zT_map_gen {M M' C : ModuleCat.{0} (ZMod (p ^ n))} (f : M ⟶ M') (m : M) (c : C) :
    (((zT p n).map f).app C).hom (gen p n m c) = gen p n (f.hom m) c := rfl

theorem zT_obj_map_gen {M C C' : ModuleCat.{0} (ZMod (p ^ n))} (g : C ⟶ C') (m : M) (c : C) :
    (((zT p n).obj M).map g).hom (gen p n m c) = gen p n m (g.hom c) := rfl

theorem gen_smul_left {M C : ModuleCat.{0} (ZMod (p ^ n))} (r : ZMod (p ^ n)) (m : M) (c : C) :
    gen p n (r • m) c = r • gen p n m c := by
  rw [← zmodTensorIso_inv_tmul, ← zmodTensorIso_inv_tmul, ← map_smul, TensorProduct.smul_tmul']

theorem gen_smul_right {M C : ModuleCat.{0} (ZMod (p ^ n))} (r : ZMod (p ^ n)) (m : M) (c : C) :
    gen p n m (r • c) = r • gen p n m c := by
  rw [← zmodTensorIso_inv_tmul, ← zmodTensorIso_inv_tmul, ← map_smul, TensorProduct.tmul_smul]

/-- `(M ⊗ M') ⊗ C ≅ M ⊗ (M' ⊗ C)`: the associator of `⊗_{ℤ/pⁿ}` through `ℤ/pⁿ ⊗_ℤ M ≅ M`. -/
def actionAssoc : bifunctorComp₁₂ (curriedTensor (ModuleCat.{0} (ZMod (p ^ n)))) (zT p n) ≅
    bifunctorComp₂₃ (zT p n) (zT p n) :=
  (bifunctorComp₁₂Functor.obj (curriedTensor _)).mapIso (zmodTensorIso p n) ≪≫
    curriedAssociatorNatIso _ ≪≫
    ((bifunctorComp₂₃Functor.mapIso (zmodTensorIso p n)).app _ ≪≫
      (bifunctorComp₂₃Functor.obj (curriedTensor _)).mapIso (zmodTensorIso p n)).symm

/-- `(M ⊗ C) ⊗ C' ≅ M ⊗ (C ⊗ C')`. -/
def actionCompat : bifunctorComp₁₂ (zT p n) (curriedTensor (ModuleCat.{0} (ZMod (p ^ n)))) ≅
    bifunctorComp₂₃ (zT p n) (curriedTensor (ModuleCat.{0} (ZMod (p ^ n)))) :=
  (bifunctorComp₁₂Functor.mapIso (zmodTensorIso p n)).app _ ≪≫
    curriedAssociatorNatIso _ ≪≫ ((bifunctorComp₂₃Functor.mapIso (zmodTensorIso p n)).app _).symm

theorem actionAssoc_hom_gen {M M' C : ModuleCat.{0} (ZMod (p ^ n))} (m : M) (m' : M') (c : C) :
    ((((actionAssoc p n).hom.app M).app M').app C).hom (gen p n (m ⊗ₜ m') c) =
      gen p n m (gen p n m' c) := by
  change (((zmodTensorIso p n).hom.app (M ⊗ M')).app C ≫ (α_ M M' C).hom ≫
    (M ◁ ((zmodTensorIso p n).inv.app M').app C) ≫
    ((zmodTensorIso p n).inv.app M).app (((zT p n).obj M').obj C)).hom (gen p n (m ⊗ₜ m') c) = _
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, zmodTensorIso_hom_gen]
  have h := zmodTensorIso_inv_tmul p n m' c
  exact (congrArg (fun x => (((zmodTensorIso p n).inv.app M).app
    (((zT p n).obj M').obj C)).hom (m ⊗ₜ x)) h).trans (zmodTensorIso_inv_tmul p n m _)

theorem actionCompat_hom_gen {M C C' : ModuleCat.{0} (ZMod (p ^ n))} (m : M) (c : C) (c' : C') :
    ((((actionCompat p n).hom.app M).app C).app C').hom (gen p n m c ⊗ₜ c') =
      gen p n m (c ⊗ₜ c') := by
  change (((zmodTensorIso p n).hom.app M).app C ▷ C' ≫ (α_ M C C').hom ≫
    ((zmodTensorIso p n).inv.app M).app (C ⊗ C')).hom (gen p n m c ⊗ₜ c') = _
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, wr_tmul, zmodTensorIso_hom_gen]
  exact zmodTensorIso_inv_tmul p n (C := C ⊗ C') m (c ⊗ₜ c')

theorem iso_inv_apply {X Y : ModuleCat.{0} (ZMod (p ^ n))} (e : X ≅ Y) {x : X} {y : Y}
    (h : e.hom.hom x = y) : e.inv.hom y = x := by
  rw [← h]
  exact congrArg (fun φ => φ.hom x) e.hom_inv_id

theorem actionAssoc_inv_gen {M M' C : ModuleCat.{0} (ZMod (p ^ n))} (m : M) (m' : M') (c : C) :
    ((((actionAssoc p n).inv.app M).app M').app C).hom (gen p n m (gen p n m' c)) =
      gen p n (m ⊗ₜ m') c :=
  iso_inv_apply p n (((actionAssoc p n).app M).app M' |>.app C) (actionAssoc_hom_gen p n m m' c)

/-- Maps out of `X ⊗ C` agree if their curried maps `X ⟶ N` agree at each `c`. -/
theorem tensor_ext_left {X C N : ModuleCat.{0} (ZMod (p ^ n))} {f g : X ⊗ C ⟶ N}
    (h : ∀ c : C, ((MonoidalClosed.curry f).hom c : X ⟶ N) = (MonoidalClosed.curry g).hom c) :
    f = g :=
  ModuleCat.MonoidalCategory.tensor_ext fun x c => congrArg (fun φ => φ.hom x) (h c)

/-- Maps out of `X ⊗ C = (ℤ/pⁿ ⊗_ℤ X) ⊗ C` agree if they agree on the `(1 ⊗ x) ⊗ c`, checked
through the curried maps `X ⟶ N`. -/
theorem zT_ext {X C N : ModuleCat.{0} (ZMod (p ^ n))} {f g : ((zT p n).obj X).obj C ⟶ N}
    (h : ∀ c : C, ((MonoidalClosed.curry (((zmodTensorIso p n).inv.app X).app C ≫ f)).hom c :
      X ⟶ N) = (MonoidalClosed.curry (((zmodTensorIso p n).inv.app X).app C ≫ g)).hom c) :
    f = g :=
  (cancel_epi _).1 (tensor_ext_left p n h)

theorem zmodUnitIso_gen {C : ModuleCat.{0} (ZMod (p ^ n))} (r : ZMod (p ^ n)) (c : C) :
    ((Unitalization.zmodUnitIso p n (DieudonneTorsionSanity.moduleTensoring (ZMod (p ^ n)))
      (DieudonneTorsionSanity.zmodTensorHypotheses p n).isZModLinear).hom.app C).hom
        (gen p n (M := ModuleCat.of (ZMod (p ^ n)) (ZMod (p ^ n))) r c) = r • c := by
  obtain ⟨k, rfl⟩ := ZMod.intCast_surjective r
  let T := DieudonneTorsionSanity.moduleTensoring (ZMod (p ^ n))
  let π := T.tensor.map (Unitalization.zmodπ p n)
  let x : ((T.tensor.obj (ModuleCat.of ℤ ℤ)).obj C) :=
    ((1 : ZMod (p ^ n)) ⊗ₜ[ℤ, Int.castRingHom (ZMod (p ^ n))] (k : ℤ) :
      (ModuleCat.extendScalars (Int.castRingHom (ZMod (p ^ n)))).obj (ModuleCat.of ℤ ℤ)) ⊗ₜ c
  have hx : gen p n (M := ModuleCat.of (ZMod (p ^ n)) (ZMod (p ^ n))) (k : ZMod (p ^ n)) c =
      ((π.app C)).hom x := rfl
  have key : π.app C ≫ (Unitalization.zmodUnitIso p n T
      (DieudonneTorsionSanity.zmodTensorHypotheses p n).isZModLinear).hom.app C =
      T.unitIso.hom.app C := by
    have : ∀ C, IsIso (π.app C) := fun C => DieudonneTorsionSanity.isIso_tensor_map_zmodπ p n T
      (DieudonneTorsionSanity.zmodTensorHypotheses p n).isZModLinear C
    have : IsIso π := NatIso.isIso_of_isIso_app _
    change (asIso π).hom.app C ≫ ((asIso π).inv.app C ≫ T.unitIso.hom.app C) = _
    rw [Iso.hom_inv_id_app_assoc]
  rw [hx]
  refine (congrArg (fun φ => ModuleCat.Hom.hom φ x) key : _).trans ?_
  change ((((Functor.Monoidal.εIso (ModuleCat.extendScalars (Int.castRingHom (ZMod (p ^ n))))).inv
    ▷ C) ≫ (λ_ C).hom).hom x) = _
  have hε : ((Functor.Monoidal.εIso (ModuleCat.extendScalars
      (Int.castRingHom (ZMod (p ^ n))))).inv).hom
      ((1 : ZMod (p ^ n)) ⊗ₜ[ℤ, Int.castRingHom (ZMod (p ^ n))] (k : ℤ)) = (k : ZMod (p ^ n)) := by
    change (k : ZMod (p ^ n)) * 1 = _
    exact mul_one _
  rw [ModuleCat.hom_comp, LinearMap.comp_apply]
  change (λ_ C).hom.hom (_ ⊗ₜ c) = _
  rw [hε, lu_tmul]

theorem gen_ext₂ {M M' C N : ModuleCat.{0} (ZMod (p ^ n))}
    {f g : ((zT p n).obj (M ⊗ M')).obj C ⟶ N}
    (h : ∀ m m' c, f.hom (gen p n (m ⊗ₜ m') c) = g.hom (gen p n (m ⊗ₜ m') c)) : f = g :=
  zT_ext p n fun c => ModuleCat.MonoidalCategory.tensor_ext fun m m' => by
    have := h m m' c
    rw [← zmodTensorIso_inv_tmul] at this
    exact this

theorem gen_ext₃ {M M' M'' C N : ModuleCat.{0} (ZMod (p ^ n))}
    {f g : ((zT p n).obj ((M ⊗ M') ⊗ M'')).obj C ⟶ N}
    (h : ∀ m m' m'' c, f.hom (gen p n ((m ⊗ₜ m') ⊗ₜ m'') c) =
      g.hom (gen p n ((m ⊗ₜ m') ⊗ₜ m'') c)) : f = g :=
  zT_ext p n fun c => ModuleCat.MonoidalCategory.tensor_ext₃' fun m m' m'' => by
    have := h m m' m'' c
    rw [← zmodTensorIso_inv_tmul] at this
    exact this

theorem gen_tensor_ext₂ {M M' C C' N : ModuleCat.{0} (ZMod (p ^ n))}
    {f g : ((zT p n).obj (M ⊗ M')).obj C ⊗ C' ⟶ N}
    (h : ∀ m m' c c', f.hom (gen p n (m ⊗ₜ m') c ⊗ₜ c') = g.hom (gen p n (m ⊗ₜ m') c ⊗ₜ c')) :
    f = g :=
  tensor_ext_left p n fun c' => gen_ext₂ p n fun m m' c => h m m' c c'

theorem gen_tensor_ext₃ {M C C' C'' N : ModuleCat.{0} (ZMod (p ^ n))}
    {f g : (((zT p n).obj M).obj C ⊗ C') ⊗ C'' ⟶ N}
    (h : ∀ m c c' c'', f.hom ((gen p n m c ⊗ₜ c') ⊗ₜ c'') = g.hom ((gen p n m c ⊗ₜ c') ⊗ₜ c'')) :
    f = g :=
  tensor_ext_left p n fun c'' => tensor_ext_left p n fun c' => gen_ext p n fun m c =>
    h m c c' c''

theorem gen_gen_ext {M C M' C' N : ModuleCat.{0} (ZMod (p ^ n))}
    {f g : ((zT p n).obj M).obj C ⊗ ((zT p n).obj M').obj C' ⟶ N}
    (h : ∀ m c m' c', f.hom (gen p n m c ⊗ₜ gen p n m' c') =
      g.hom (gen p n m c ⊗ₜ gen p n m' c')) : f = g :=
  tensor_ext_left p n fun y => gen_ext p n fun m c => by
    have := gen_ext p n (f := MonoidalClosed.curry ((β_ _ _).hom ≫ f) |>.hom (gen p n m c))
      (g := MonoidalClosed.curry ((β_ _ _).hom ≫ g) |>.hom (gen p n m c))
      (fun m' c' => h m c m' c')
    exact congrArg (fun φ => φ.hom y) this

/-- `Mod_{ℤ/pⁿ}` with `⊗_{ℤ/pⁿ}` satisfies the monoidal hypotheses of Construction 1.4.2. -/
def zmodMonoidalHypotheses :
    Unitalization.MonoidalHypotheses p n (DieudonneTorsionSanity.moduleTensoring (ZMod (p ^ n)))
      (DieudonneTorsionSanity.zmodTensorHypotheses p n) where
  toNonunitalSymmetricMonoidal :=
    (DieudonneTorsionSanity.unitalSymmetricMonoidalOfSymmetric _).toNonunitalSymmetricMonoidal
  actionAssoc := actionAssoc p n
  actionCompat := actionCompat p n
  actionPentagon M M' M'' C := gen_ext₃ p n fun m m' m'' c =>
    ((congrArg (((zT p n).obj M).map ((((actionAssoc p n).hom.app M').app M'').app C)).hom
        (actionAssoc_hom_gen p n (M' := M' ⊗ M'') m (m' ⊗ₜ m'') c)).trans
      (congrArg (gen p n m) (actionAssoc_hom_gen p n m' m'' c))).trans
    ((congrArg ((((actionAssoc p n).hom.app M).app M').app (((zT p n).obj M'').obj C)).hom
        (actionAssoc_hom_gen p n (M := M ⊗ M') (m ⊗ₜ m') m'' c)).trans
      (actionAssoc_hom_gen p n m m' (gen p n m'' c))).symm
  actionUnit_left M C := gen_ext₂ p n fun r m c =>
    ((congrArg ((Unitalization.zmodUnitIso p n _
        (DieudonneTorsionSanity.zmodTensorHypotheses p n).isZModLinear).hom.app
          (((zT p n).obj M).obj C)).hom
        (actionAssoc_hom_gen p n (M := ModuleCat.of (ZMod (p ^ n)) (ZMod (p ^ n))) r m c)).trans
      (zmodUnitIso_gen p n r (gen p n m c))).trans
    ((congrArg (fun x => gen p n x c) (lu_tmul p n r m)).trans (gen_smul_left p n r m c)).symm
  actionUnit_right M C := gen_ext₂ p n fun m r c =>
    ((congrArg (((zT p n).obj M).map ((Unitalization.zmodUnitIso p n _
        (DieudonneTorsionSanity.zmodTensorHypotheses p n).isZModLinear).hom.app C)).hom
        (actionAssoc_hom_gen p n (M' := ModuleCat.of (ZMod (p ^ n)) (ZMod (p ^ n))) m r c)).trans
      ((congrArg (gen p n m) (zmodUnitIso_gen p n r c)).trans (gen_smul_right p n r m c))).trans
    ((congrArg (fun x => gen p n x c) (ru_tmul p n r m)).trans (gen_smul_left p n r m c)).symm
  compat_actionAssoc M M' C C' := gen_tensor_ext₂ p n fun m m' c c' =>
    ((congrArg (fun y => (((zT p n).obj M).map ((((actionCompat p n).hom.app M').app C).app C')).hom
        ((((actionCompat p n).hom.app M).app (((zT p n).obj M').obj C)).app C' |>.hom
          (y ⊗ₜ c'))) (actionAssoc_hom_gen p n m m' c)).trans
      ((congrArg (((zT p n).obj M).map ((((actionCompat p n).hom.app M').app C).app C')).hom
        (actionCompat_hom_gen p n m (gen p n m' c) c')).trans
        (congrArg (gen p n m) (actionCompat_hom_gen p n m' c c')))).trans
    ((congrArg ((((actionAssoc p n).hom.app M).app M').app (C ⊗ C')).hom
        (actionCompat_hom_gen p n (M := M ⊗ M') (m ⊗ₜ m') c c')).trans
      (actionAssoc_hom_gen p n (C := C ⊗ C') m m' (c ⊗ₜ c'))).symm
  compat_associator M C C' C'' := gen_tensor_ext₃ p n fun m c c' c'' =>
    ((congrArg (fun y => (((zT p n).obj M).map (α_ C C' C'').hom).hom
        ((((actionCompat p n).hom.app M).app (C ⊗ C')).app C'' |>.hom (y ⊗ₜ c'')))
        (actionCompat_hom_gen p n m c c')).trans
      (congrArg (((zT p n).obj M).map (α_ C C' C'').hom).hom
        (actionCompat_hom_gen p n (C := C ⊗ C') m (c ⊗ₜ c') c''))).trans
    (actionCompat_hom_gen p n (C' := C' ⊗ C'') m c (c' ⊗ₜ c'')).symm
  compat_braiding M M' C C' := gen_gen_ext p n fun m c m' c' =>
    ((congrArg (((zT p n).obj M).map ((β_ C (((zT p n).obj M').obj C')).hom ≫
          (((actionCompat p n).hom.app M').app C').app C ≫
          ((zT p n).obj M').map (β_ C' C).hom)).hom
        (actionCompat_hom_gen p n (C' := ((zT p n).obj M').obj C') m c (gen p n m' c'))).trans
      (congrArg (fun y => gen p n m (((zT p n).obj M').map (β_ C' C).hom |>.hom y))
        (actionCompat_hom_gen p n m' c' c))).trans
    ((congrArg (fun y => ((((actionAssoc p n).hom.app M).app M').app (C ⊗ C')).hom
        (((((zT p n).map (β_ M' M).hom).app (C ⊗ C'))).hom
          ((((actionAssoc p n).inv.app M').app M).app (C ⊗ C') |>.hom
            ((((zT p n).obj M').map ((β_ C' (((zT p n).obj M).obj C)).hom ≫
              (((actionCompat p n).hom.app M).app C).app C')).hom y))))
        (actionCompat_hom_gen p n (C' := ((zT p n).obj M).obj C) m' c' (gen p n m c))).trans
    ((congrArg (fun y => ((((actionAssoc p n).hom.app M).app M').app (C ⊗ C')).hom
        (((((zT p n).map (β_ M' M).hom).app (C ⊗ C'))).hom
          ((((actionAssoc p n).inv.app M').app M).app (C ⊗ C') |>.hom
            (gen p n m' y))))
        ((congrArg ((((actionCompat p n).hom.app M).app C).app C').hom
          (rfl : (β_ C' (((zT p n).obj M).obj C)).hom.hom (c' ⊗ₜ gen p n m c) = _)).trans
          (actionCompat_hom_gen p n m c c'))).trans
      ((congrArg (fun y => ((((actionAssoc p n).hom.app M).app M').app (C ⊗ C')).hom
          ((((zT p n).map (β_ M' M).hom).app (C ⊗ C')).hom y))
        (actionAssoc_inv_gen p n (C := C ⊗ C') m' m (c ⊗ₜ c'))).trans
        (actionAssoc_hom_gen p n (C := C ⊗ C') m m' (c ⊗ₜ c'))))).symm

end Hypotheses

end ZModHyp

section Twisted

open MonoidalCategory ZeroObject

variable (p n : ℕ)

/-- The induced tensoring of `Mod_{ℤ/pⁿ}` over itself. -/
local notation "ZT" => AbTensoring.zmodTensor (moduleTensoring _) p n

/-- `⊗⁺` on `Mod_{ℤ/pⁿ}⁺`. -/
local notation "TZ" =>
  Unitalization.tensor p n (moduleTensoring _) _ (zmodTensorHypotheses p n)

/-- `(1, -1) : X ≅ X` in `Mod_{ℤ/pⁿ}⁺`: the identity on `M` and `-1` on `C`. -/
def negSndIso (X : Unitalization (ModuleCat.{0} (ZMod (p ^ n))) p n) : X ≅ X where
  hom := (𝟙 X.1, -𝟙 X.2)
  inv := (𝟙 X.1, -𝟙 X.2)
  hom_inv_id := Prod.ext (Category.id_comp (𝟙 X.1))
    (show (-𝟙 X.2) ≫ (-𝟙 X.2) = 𝟙 X.2 by
      simp only [Preadditive.comp_neg, Category.comp_id, neg_neg])
  inv_hom_id := Prod.ext (Category.id_comp (𝟙 X.1))
    (show (-𝟙 X.2) ≫ (-𝟙 X.2) = 𝟙 X.2 by
      simp only [Preadditive.comp_neg, Category.comp_id, neg_neg])

/-- `(1, -1)` commutes with every morphism of `Mod_{ℤ/pⁿ}⁺`. -/
theorem negSndIso_comm {X X' : Unitalization (ModuleCat.{0} (ZMod (p ^ n))) p n} (f : X ⟶ X') :
    f ≫ (negSndIso p n X').hom = (negSndIso p n X).hom ≫ f :=
  Prod.ext (show f.1 ≫ 𝟙 _ = 𝟙 _ ≫ f.1 by simp only [Category.comp_id, Category.id_comp])
    (show f.2 ≫ (-𝟙 _) = (-𝟙 _) ≫ f.2 by
      simp only [Preadditive.comp_neg, Category.comp_id, Preadditive.neg_comp, Category.id_comp])

/-- The twisted distributivity map `E((1, -1) ⊗⁺ Y) ≫ augTensorHom`, natural in `Y`. -/
theorem twistAugTensorHom_natural_right (X : Unitalization (ModuleCat.{0} (ZMod (p ^ n))) p n)
    {Y Y' : Unitalization (ModuleCat.{0} (ZMod (p ^ n))) p n} (g : Y ⟶ Y') :
    (augmentation p n).map (((TZ).obj X).map g) ≫
        (augmentation p n).map (((TZ).map (negSndIso p n X).hom).app Y') ≫ augTensorHom p n X Y' =
      ((augmentation p n).map (((TZ).map (negSndIso p n X).hom).app Y) ≫ augTensorHom p n X Y) ≫
        ((augmentation p n).obj X ◁ (augmentation p n).map g) := by
  rw [← Functor.map_comp_assoc, NatTrans.naturality, Functor.map_comp_assoc,
    augTensorHom_natural_right, Category.assoc]

/-- The twisted distributivity map, natural in `X`. -/
theorem twistAugTensorHom_natural_left {X X' : Unitalization (ModuleCat.{0} (ZMod (p ^ n))) p n}
    (f : X ⟶ X') (Y : Unitalization (ModuleCat.{0} (ZMod (p ^ n))) p n) :
    (augmentation p n).map (((TZ).map f).app Y) ≫
        (augmentation p n).map (((TZ).map (negSndIso p n X').hom).app Y) ≫ augTensorHom p n X' Y =
      ((augmentation p n).map (((TZ).map (negSndIso p n X).hom).app Y) ≫ augTensorHom p n X Y) ≫
        ((augmentation p n).map f ▷ (augmentation p n).obj Y) := by
  rw [← Functor.map_comp_assoc, ← NatTrans.comp_app, ← Functor.map_comp, negSndIso_comm,
    Functor.map_comp, NatTrans.comp_app, Functor.map_comp_assoc, augTensorHom_natural_left,
    Category.assoc]

/-- The augmentation with the distributivity isomorphism precomposed with `(1, -1) ⊗⁺ Y`
(`-1` on the summands `M' ⊗ C` and `S(C, C')` of `(M, C) ⊗⁺ (M', C')`), a `TensorExtension`. -/
def twistedAugmentationTensorExtension :
    Unitalization.TensorExtension p n (moduleTensoring _)
      (curriedTensor (ModuleCat.{0} (ZMod (p ^ n))))
      (zmodTensorHypotheses p n) (curriedTensor (ModuleCat.{0} (ZMod (p ^ n)))) (𝟭 _) where
  functor := augmentation p n
  extendIso := (augmentationTensorExtension p n).extendIso
  tensorIso := NatIso.ofComponents (fun X => NatIso.ofComponents
      (fun Y => (augmentation p n).mapIso (((TZ).mapIso (negSndIso p n X)).app Y) ≪≫
        asIso (augTensorHom p n X Y))
      (fun g => twistAugTensorHom_natural_right p n X g))
    (fun f => NatTrans.ext (funext fun Y => twistAugTensorHom_natural_left p n f Y))
  preservesColimits := (augmentationTensorExtension p n).preservesColimits

/-- The summand `M ⊗ C'` of `Y ⊗⁺ X`, `Y = (M, C)`, `X = (M', C')`. -/
def ι₁ (X Y : Unitalization (ModuleCat.{0} (ZMod (p ^ n))) p n) :
    ((ZT).obj Y.1).obj X.2 ⟶ (Y.1 ⊗ X.1) ⨿ ((((ZT).obj Y.1).obj X.2 ⨿ ((ZT).obj X.1).obj Y.2) ⨿
      (Y.2 ⊗ X.2)) :=
  coprod.inl ≫ coprod.inl ≫ coprod.inr

/-- The summand `M' ⊗ C` of `X ⊗⁺ Y`, `X = (M, C)`, `Y = (M', C')`. -/
def ι₂ (X Y : Unitalization (ModuleCat.{0} (ZMod (p ^ n))) p n) :
    ((ZT).obj Y.1).obj X.2 ⟶ (X.1 ⊗ Y.1) ⨿ ((((ZT).obj X.1).obj Y.2 ⨿ ((ZT).obj Y.1).obj X.2) ⨿
      (X.2 ⊗ Y.2)) :=
  coprod.inr ≫ coprod.inl ≫ coprod.inr

/-- The braiding of `⊗⁺` moves the summand `M' ⊗ C` of `X ⊗⁺ Y` to the summand `M' ⊗ C` of
`Y ⊗⁺ X`. -/
theorem ι₂_braidingIso
    (hM : Unitalization.MonoidalHypotheses p n (moduleTensoring _) (zmodTensorHypotheses p n))
    (X Y : Unitalization (ModuleCat.{0} (ZMod (p ^ n))) p n) :
    ι₂ p n X Y ≫ (augmentation p n).map (Unitalization.braidingIso p n hM X Y).hom =
      ι₁ p n X Y := by
  change (coprod.inr ≫ coprod.inl ≫ coprod.inr) ≫ coprod.map (β_ X.1 Y.1).hom
    (coprod.map (coprod.braiding _ _).hom ((hM.braiding.hom.app X.2).app Y.2)) =
    coprod.inl ≫ coprod.inl ≫ coprod.inr
  simp only [coprod.braiding]
  erw [Category.assoc, Category.assoc, coprod.inr_map, coprod.inl_map_assoc,
    coprod.inr_desc_assoc]

/-- `(1, -1) ⊗⁺ X` is the identity on the summand `M ⊗ C'` of `Y ⊗⁺ X`, `Y = (M, C)`. -/
theorem ι₁_negSnd (X Y : Unitalization (ModuleCat.{0} (ZMod (p ^ n))) p n) :
    ι₁ p n X Y ≫ (augmentation p n).map (((TZ).map (negSndIso p n Y).hom).app X) = ι₁ p n X Y := by
  dsimp [ι₁, negSndIso, augmentation, Unitalization.tensor, Functor.curryObj, Functor.uncurry,
    coprod.functor]
  simp only [tensorHom_id, id_whiskerRight, CategoryTheory.Functor.map_id, NatTrans.id_app,
    Category.comp_id, coprod.map_id_id, Category.id_comp, whiskerLeft_id, coprod.map_map,
    Category.assoc, coprod.inr_map, coprod.inl_map_assoc]

/-- `(1, -1) ⊗⁺ Y` is `-1` on the summand `M' ⊗ C` of `X ⊗⁺ Y`, `X = (M, C)`. -/
theorem ι₂_negSnd (X Y : Unitalization (ModuleCat.{0} (ZMod (p ^ n))) p n) :
    ι₂ p n X Y ≫ (augmentation p n).map (((TZ).map (negSndIso p n X).hom).app Y) =
      -ι₂ p n X Y := by
  have hneg : ∀ (E C : ModuleCat.{0} (ZMod (p ^ n))), E ◁ (-𝟙 C) = -𝟙 (E ⊗ C) := fun E C => by
    simpa only [curriedTensor_obj_obj, curriedTensor_obj_map, whiskerLeft_id] using
      (tensorLeft E).map_neg (f := 𝟙 C)
  have hneg' : ∀ M C : ModuleCat.{0} (ZMod (p ^ n)),
      ((ZT).obj M).map (-𝟙 C) = -𝟙 _ := fun M C => hneg _ C
  dsimp [ι₂, negSndIso, augmentation, Unitalization.tensor, Functor.curryObj, Functor.uncurry,
    coprod.functor]
  simp only [tensorHom_id, id_whiskerRight, CategoryTheory.Functor.map_id,
    NatTrans.id_app, Category.comp_id, coprod.map_id_id, hneg', Preadditive.comp_neg,
    Category.id_comp, whiskerLeft_id, coprod.map_map, Category.assoc, coprod.inr_map,
    coprod.inl_map_assoc, coprod.inr_map_assoc, Preadditive.neg_comp]

/-- `augTensorHom` on the summand `M ⊗ C'` of `Y ⊗⁺ X`, `Y = (M, C)`. -/
theorem ι₁_augTensorHom (X Y : Unitalization (ModuleCat.{0} (ZMod (p ^ n))) p n) :
    ι₁ p n X Y ≫ augTensorHom p n Y X =
      (zmodCounitIso p n Y.1).hom ▷ X.2 ≫ (coprod.inl ⊗ₘ coprod.inr) := by
  dsimp only [ι₁, augTensorHom]
  erw [Category.assoc, Category.assoc, coprod.inr_desc, coprod.inl_desc, coprod.inl_desc]
  rfl

/-- `augTensorHom` on the summand `M' ⊗ C` of `X ⊗⁺ Y`, `X = (M, C)`. -/
theorem ι₂_augTensorHom (X Y : Unitalization (ModuleCat.{0} (ZMod (p ^ n))) p n) :
    ι₂ p n X Y ≫ augTensorHom p n X Y =
      (zmodCounitIso p n Y.1).hom ▷ X.2 ≫ (β_ Y.1 X.2).hom ≫ (coprod.inr ⊗ₘ coprod.inl) := by
  dsimp only [ι₂, augTensorHom]
  erw [Category.assoc, Category.assoc, coprod.inr_desc, coprod.inl_desc, coprod.inr_desc]
  rfl

/-- If the twisted augmentation were symmetric monoidal, the braid square at `X`, `Y` on the
summand `M' ⊗ C` would force `1 = -1` on `M' ⊗ C` (`Y = (M', C')`, `X = (M, C)`). -/
theorem twisted_braid_neg
    (hM : Unitalization.MonoidalHypotheses p n (moduleTensoring _) (zmodTensorHypotheses p n))
    (h : Unitalization.TensorExtension.IsSymmetricMonoidal p n hM
      (unitalSymmetricMonoidalOfSymmetric _) (twistedAugmentationTensorExtension p n))
    (X Y : Unitalization (ModuleCat.{0} (ZMod (p ^ n))) p n) :
    𝟙 (Y.1 ⊗ X.2) = -𝟙 (Y.1 ⊗ X.2) := by
  have eL : ι₂ p n X Y ≫ (augmentation p n).map (Unitalization.braidingIso p n hM X Y).hom ≫
      (augmentation p n).map (((TZ).map (negSndIso p n Y).hom).app X) ≫
        augTensorHom p n Y X =
      (zmodCounitIso p n Y.1).hom ▷ X.2 ≫ (coprod.inl ⊗ₘ coprod.inr) :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (ι₂_braidingIso p n hM X Y)).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ augTensorHom p n Y X)
        (ι₁_negSnd p n X Y)).trans (ι₁_augTensorHom p n X Y))))
  have key : ((zmodCounitIso p n Y.1).hom ▷ X.2 ≫ (β_ Y.1 X.2).hom ≫
      (coprod.inr ⊗ₘ coprod.inl)) ≫ (β_ (X.1 ⨿ X.2) (Y.1 ⨿ Y.2)).hom =
      (zmodCounitIso p n Y.1).hom ▷ X.2 ≫ (coprod.inl ⊗ₘ coprod.inr) := by
    rw [Category.assoc, Category.assoc, BraidedCategory.braiding_naturality,
      SymmetricCategory.symmetry_assoc]
  have eR : ι₂ p n X Y ≫ (augmentation p n).map (((TZ).map (negSndIso p n X).hom).app Y) ≫
      augTensorHom p n X Y ≫ (β_ ((augmentation p n).obj X) ((augmentation p n).obj Y)).hom =
      -((zmodCounitIso p n Y.1).hom ▷ X.2 ≫ (coprod.inl ⊗ₘ coprod.inr)) :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ augTensorHom p n X Y ≫ (β_ _ _).hom)
      (ι₂_negSnd p n X Y)).trans ((Preadditive.neg_comp _ _).trans (congrArg Neg.neg
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (β_ _ _).hom)
          (ι₂_augTensorHom p n X Y)).trans key)))))
  have hb : (zmodCounitIso p n Y.1).hom ▷ X.2 ≫ (coprod.inl ⊗ₘ coprod.inr) =
      -((zmodCounitIso p n Y.1).hom ▷ X.2 ≫ (coprod.inl ⊗ₘ coprod.inr)) :=
    eL.symm.trans ((congrArg (ι₂ p n X Y ≫ ·) (h.braid X Y)).trans
      ((congrArg (ι₂ p n X Y ≫ ·) (Category.assoc _ _ _)).trans eR))
  have h1 := congrArg (· ≫ (coprod.desc (𝟙 Y.1) 0 ⊗ₘ coprod.desc 0 (𝟙 X.2))) hb
  rw [Preadditive.neg_comp] at h1
  simp only [Category.assoc] at h1
  erw [tensorHom_comp_tensorHom, coprod.inl_desc, coprod.inr_desc, id_tensorHom_id,
    Category.comp_id] at h1
  have h2 := congrArg ((zmodCounitIso p n Y.1).inv ▷ X.2 ≫ ·) h1
  simpa only [Preadditive.comp_neg, MonoidalCategory.inv_hom_whiskerRight] using h2

/-- NON-INSTANCE of `TensorExtension.IsSymmetricMonoidal`: the twisted augmentation at `p = 3`,
`n = 1` (with the `Mod_{ℤ/3}` monoidal hypotheses and Mathlib's symmetric monoidal structure of
`Mod_{ℤ/3}`) is not symmetric monoidal. At `X = (0, ℤ/3)`, `Y = (ℤ/3, 0)` the braid square on the
summand `ℤ/3 ⊗ ℤ/3` of `X ⊗⁺ Y` forces `1 = -1` in `ℤ/3 ⊗ ℤ/3 ≅ ℤ/3`.
Catalogue: ht-con-unitalization-of-a-nonunital-symmetric-monoidal-z-p-nz-linea. -/
theorem twistedAugmentation_not_isSymmetricMonoidal :
    ¬ Unitalization.TensorExtension.IsSymmetricMonoidal 3 1 (ZModHyp.zmodMonoidalHypotheses 3 1)
      (unitalSymmetricMonoidalOfSymmetric _) (twistedAugmentationTensorExtension 3 1) := by
  intro h
  have h2 := twisted_braid_neg 3 1 _ h ((0 : ModuleCat.{0} (ZMod (3 ^ 1))),
    ModuleCat.of (ZMod (3 ^ 1)) (ZMod (3 ^ 1))) (ModuleCat.of (ZMod (3 ^ 1)) (ZMod (3 ^ 1)), 0)
  have h3 := congrArg (fun φ => (λ_ (ModuleCat.of (ZMod (3 ^ 1)) (ZMod (3 ^ 1)))).hom.hom
    (φ.hom ((1 : ZMod (3 ^ 1)) ⊗ₜ[ZMod (3 ^ 1)] (1 : ZMod (3 ^ 1))))) h2
  simp only [ModuleCat.hom_id, ModuleCat.hom_neg, LinearMap.id_apply, LinearMap.neg_apply,
    map_neg, ModuleCat.MonoidalCategory.leftUnitor_hom_apply, smul_eq_mul, mul_one] at h3
  exact absurd h3 (by decide)

end Twisted

section GroupAlgebra

variable (κ : Type u) [Field κ] (G : Type v) [CommGroup G]

/-- The convolution unit `η ∘ ε` of `κ[G]` sends `g` to `1`.
Catalogue: ht-def-p-n-torsion-hopf-algebra. -/
theorem convOne_single (g : G) :
    (1 : WithConv (MonoidAlgebra κ G →ₐ[κ] MonoidAlgebra κ G)) (MonoidAlgebra.single g 1) =
      MonoidAlgebra.single 1 1 := by
  change algebraMap κ (MonoidAlgebra κ G) (Coalgebra.counit (MonoidAlgebra.single g (1 : κ))) = _
  rw [(MonoidAlgebra.isGroupLikeElem_single_one (R := κ) (A := κ) g).counit_eq_one, map_one,
    MonoidAlgebra.one_def]

/-- `[N] = id^{*N}` on `κ[G]` sends `g` to `g^N`.
Catalogue: ht-def-p-n-torsion-hopf-algebra. -/
theorem convPow_id_single (N : ℕ) (g : G) :
    (toConv (AlgHom.id κ (MonoidAlgebra κ G)) ^ N) (MonoidAlgebra.single g 1) =
      MonoidAlgebra.single (g ^ N) 1 := by
  induction N with
  | zero => rw [pow_zero, pow_zero]; exact convOne_single κ G g
  | succ N ih =>
    rw [pow_succ, MonoidAlgebra.convMul_algHom_single_one, ih]
    change MonoidAlgebra.single (g ^ N) 1 * MonoidAlgebra.single g (1 : κ) = _
    rw [MonoidAlgebra.single_mul_single, mul_one, pow_succ]

/-- `κ[G]` is `N`-torsion iff every `g ∈ G` has `g^N = 1`.
Catalogue: ht-def-p-n-torsion-hopf-algebra. -/
theorem isTorsionBy_monoidAlgebra_iff (N : ℕ) :
    Bialgebra.IsTorsionBy κ (MonoidAlgebra κ G) N ↔ ∀ g : G, g ^ N = 1 := by
  constructor
  · intro h g
    have h1 := congrArg
      (fun f : WithConv (MonoidAlgebra κ G →ₐ[κ] MonoidAlgebra κ G) =>
        f (MonoidAlgebra.single g 1)) h
    simp only [convPow_id_single, convOne_single] at h1
    exact MonoidAlgebra.single_left_injective one_ne_zero h1
  · intro h
    apply WithConv.ofConv_injective
    apply MonoidAlgebra.algHom_ext
    · intro g
      change (toConv (AlgHom.id κ (MonoidAlgebra κ G)) ^ N) (MonoidAlgebra.single g 1) =
        (1 : WithConv (MonoidAlgebra κ G →ₐ[κ] MonoidAlgebra κ G)) (MonoidAlgebra.single g 1)
      rw [convPow_id_single, convOne_single, h]
    · exact Subsingleton.elim _ _

/-- `κ[ℤ/pⁿℤ]` (the unit of `Hopf_{κ,n}`) is `pⁿ`-torsion.
Catalogue: ht-def-p-n-torsion-hopf-algebra. -/
theorem isTorsionBy_zmod (p n : ℕ) :
    Bialgebra.IsTorsionBy κ (MonoidAlgebra κ (Multiplicative (ZMod (p ^ n)))) (p ^ n) :=
  (isTorsionBy_monoidAlgebra_iff κ _ _).2 fun g => by
    rw [← toAdd_eq_zero, toAdd_pow, nsmul_eq_mul, ZMod.natCast_self, zero_mul]

/-- `κ[ℤ]` is not `N`-torsion for `N ≠ 0`.
Catalogue: ht-def-p-n-torsion-hopf-algebra. -/
theorem not_isTorsionBy_int (N : ℕ) (hN : N ≠ 0) :
    ¬ Bialgebra.IsTorsionBy κ (MonoidAlgebra κ (Multiplicative ℤ)) N := fun h => by
  have h1 := (isTorsionBy_monoidAlgebra_iff κ _ N).1 h (Multiplicative.ofAdd 1)
  rw [← toAdd_eq_zero, toAdd_pow, toAdd_ofAdd, nsmul_eq_mul, mul_one] at h1
  exact hN (by exact_mod_cast h1)

/-- In convolution form: if `H` is `N`-torsion, every bialgebra map `f : C → H` has
`f^{*N} = 1`, i.e. `Hom(C, H)` is annihilated by `N`.
Catalogue: ht-def-p-n-torsion-hopf-algebra. -/
theorem convPow_bialgHom_eq_one {H C : Type v} [CommRing H] [Bialgebra κ H] [CommRing C]
    [Bialgebra κ C] {N : ℕ} (h : Bialgebra.IsTorsionBy κ H N) (f : C →ₐc[κ] H) :
    toConv (f : C →ₐ[κ] H) ^ N = 1 := by
  have key : ∀ k : ℕ, toConv (f : C →ₐ[κ] H) ^ k =
      toConv ((toConv (AlgHom.id κ H) ^ k).ofConv.comp (f : C →ₐ[κ] H)) := by
    intro k
    induction k with
    | zero =>
      apply WithConv.ofConv_injective
      refine AlgHom.ext fun x => ?_
      change algebraMap κ H (Coalgebra.counit x) = algebraMap κ H (Coalgebra.counit (f x))
      rw [CoalgHomClass.counit_comp_apply]
    | succ k ih =>
      change toConv (f : C →ₐ[κ] H) ^ k * toConv (f : C →ₐ[κ] H) =
        toConv ((toConv (AlgHom.id κ H) ^ k * toConv (AlgHom.id κ H)).ofConv.comp
          (f : C →ₐ[κ] H))
      rw [ih, AlgHom.convMul_comp_bialgHom_distrib, WithConv.toConv_ofConv,
        WithConv.ofConv_toConv, AlgHom.id_comp]
  rw [key, h]
  apply WithConv.ofConv_injective
  refine AlgHom.ext fun x => ?_
  change algebraMap κ H (Coalgebra.counit (f x)) = algebraMap κ H (Coalgebra.counit x)
  rw [CoalgHomClass.counit_comp_apply]

/-- `ℤ/pⁿℤ`-linearity: `Hopf_{κ,n}` is `ℤ/pⁿℤ`-linear for any preadditive structure
whose addition is convolution (`Hom` groups into a `pⁿ`-torsion Hopf algebra are killed by `pⁿ`).
Catalogue: ht-def-z-p-nz-linear-abelian-category. -/
theorem test_hopfTorsion_isZModLinear (p n : ℕ) [Preadditive (HopfTorsionCat κ p n)]
    (hadd : ∀ {X Y : HopfTorsionCat κ p n} (f g : X ⟶ Y),
      toConv ((f + g).hom.hom.hom.hom : X.obj.obj.obj →ₐ[κ] Y.obj.obj.obj) =
        toConv (f.hom.hom.hom.hom : X.obj.obj.obj →ₐ[κ] Y.obj.obj.obj) *
          toConv (g.hom.hom.hom.hom : X.obj.obj.obj →ₐ[κ] Y.obj.obj.obj)) :
    IsZModLinear (HopfTorsionCat κ p n) p n := by
  intro X Y f
  have key : ∀ k : ℕ, toConv ((k • f).hom.hom.hom.hom : X.obj.obj.obj →ₐ[κ] Y.obj.obj.obj) =
      toConv ((0 : X ⟶ Y).hom.hom.hom.hom : X.obj.obj.obj →ₐ[κ] Y.obj.obj.obj) *
        toConv (f.hom.hom.hom.hom : X.obj.obj.obj →ₐ[κ] Y.obj.obj.obj) ^ k := by
    intro k
    induction k with
    | zero => rw [zero_nsmul, pow_zero, mul_one]
    | succ k ih => rw [succ_nsmul, hadd, ih, pow_succ, mul_assoc]
  have h1 := key (p ^ n)
  rw [convPow_bialgHom_eq_one κ Y.property f.hom.hom.hom.hom, mul_one] at h1
  have h2 := congrArg WithConv.ofConv h1
  simp only at h2
  exact ObjectProperty.hom_ext _ (ObjectProperty.hom_ext _ (ObjectProperty.hom_ext _
    (CommBialgCat.hom_ext (BialgHom.ext fun x => AlgHom.congr_fun h2 x))))

/-- `g ∈ κ[G][N]` iff `g^N = 1`.
Catalogue: ht-def-p-nilpotent-hopf-algebra. -/
theorem single_one_mem_torsionKernel_iff (N : ℕ) (g : G) :
    MonoidAlgebra.single g (1 : κ) ∈ Bialgebra.torsionKernel κ (MonoidAlgebra κ G) N ↔
      g ^ N = 1 := by
  rw [Bialgebra.torsionKernel, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.comp_apply,
    (MonoidAlgebra.isGroupLikeElem_single_one (R := κ) (A := κ) g).comul_eq_tmul_self,
    TensorProduct.map_tmul, sub_eq_zero]
  change MonoidAlgebra.single g 1 ⊗ₜ[κ] (toConv (AlgHom.id κ (MonoidAlgebra κ G)) ^ N)
    (MonoidAlgebra.single g 1) = MonoidAlgebra.single g 1 ⊗ₜ[κ] (1 : MonoidAlgebra κ G) ↔ _
  rw [convPow_id_single, MonoidAlgebra.one_def]
  constructor
  · intro h
    have h' := congrArg ((TensorProduct.lid κ (MonoidAlgebra κ G)).toLinearMap ∘ₗ
      TensorProduct.map Coalgebra.counit LinearMap.id) h
    simp only [LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.id_apply,
      LinearEquiv.coe_coe, TensorProduct.lid_tmul,
      (MonoidAlgebra.isGroupLikeElem_single_one (R := κ) (A := κ) g).counit_eq_one,
      one_smul] at h'
    exact MonoidAlgebra.single_left_injective one_ne_zero h'
  · intro h
    rw [h]

/-- `κ[G]` is `p`-nilpotent when every `g` has `p`-power order, even with unbounded orders.
Catalogue: ht-def-p-nilpotent-hopf-algebra. -/
theorem isPNilpotent_monoidAlgebra (p : ℕ) (hG : ∀ g : G, ∃ n : ℕ, g ^ (p ^ n) = 1) :
    Bialgebra.IsPNilpotent κ (MonoidAlgebra κ G) p := by
  suffices H : ∀ x : MonoidAlgebra κ G, ∃ n, ∀ m ≥ n,
      x ∈ Bialgebra.torsionKernel κ (MonoidAlgebra κ G) (p ^ m) from
    fun x => (H x).imp fun n h => h n le_rfl
  intro x
  induction x using MonoidAlgebra.induction_linear with
  | zero => exact ⟨0, fun _ _ => Submodule.zero_mem _⟩
  | add x y hx hy =>
    obtain ⟨a, ha⟩ := hx
    obtain ⟨b, hb⟩ := hy
    exact ⟨max a b, fun m hm =>
      Submodule.add_mem _ (ha m (le_of_max_le_left hm)) (hb m (le_of_max_le_right hm))⟩
  | single g c =>
    obtain ⟨n, hn⟩ := hG g
    refine ⟨n, fun m hm => ?_⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
    have hs : MonoidAlgebra.single g c = c • MonoidAlgebra.single g (1 : κ) := by
      rw [MonoidAlgebra.smul_single', mul_one]
    rw [hs]
    refine Submodule.smul_mem _ c ((single_one_mem_torsionKernel_iff κ G _ g).2 ?_)
    rw [pow_add, pow_mul, hn, one_pow]

/-- `κ[ℤ]` is not `p`-nilpotent.
Catalogue: ht-def-p-nilpotent-hopf-algebra. -/
theorem not_isPNilpotent_int (p : ℕ) [Fact p.Prime] :
    ¬ Bialgebra.IsPNilpotent κ (MonoidAlgebra κ (Multiplicative ℤ)) p := fun h => by
  obtain ⟨n, hn⟩ := h (MonoidAlgebra.single (Multiplicative.ofAdd 1) 1)
  rw [single_one_mem_torsionKernel_iff, ← toAdd_eq_zero, toAdd_pow, toAdd_ofAdd, nsmul_eq_mul,
    mul_one] at hn
  have hp : (p : ℤ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  exact pow_ne_zero n hp (by exact_mod_cast hn)

end GroupAlgebra

/-- A `pⁿ`-torsion Hopf algebra is `p`-nilpotent (`Hopf_{κ,n} ⊆ Hopf_κ^{p-nil}`).
Catalogue: ht-def-p-nilpotent-hopf-algebra. -/
theorem isPNilpotent_of_isTorsionBy (κ : Type u) [Field κ] {H : Type v} [CommRing H]
    [Bialgebra κ H] {p n : ℕ} (h : Bialgebra.IsTorsionBy κ H (p ^ n)) :
    Bialgebra.IsPNilpotent κ H p := by
  intro x
  refine ⟨n, ?_⟩
  rw [Bialgebra.torsionKernel, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.comp_apply, h,
    sub_eq_zero]
  have e : TensorProduct.map LinearMap.id (1 : WithConv (H →ₐ[κ] H)).ofConv.toLinearMap =
      (Algebra.linearMap κ H).lTensor H ∘ₗ (Coalgebra.counit (R := κ) (A := H)).lTensor H :=
    TensorProduct.ext' fun a b => rfl
  rw [e, LinearMap.comp_apply, Coalgebra.lTensor_counit_comul, LinearMap.lTensor_tmul,
    Algebra.linearMap_apply, map_one]
  rfl

section Theta

variable (κ : Type u) [Field κ] (p n : ℕ) [Preadditive (ConnectedHopfTorsionCat κ p n)]
  [HasBinaryCoproducts (ConnectedHopfTorsionCat κ p n)]
  [HasZeroObject (ConnectedHopfTorsionCat κ p n)]
  {T : AbTensoring (ConnectedHopfTorsionCat κ p n)}
  {S : ConnectedHopfTorsionCat κ p n ⥤ ConnectedHopfTorsionCat κ p n ⥤
    ConnectedHopfTorsionCat κ p n} {hS : Unitalization.TensorHypotheses p n S}
  {hM : Unitalization.MonoidalHypotheses p n T hS}

open ZeroObject

/-- `θ` on connected objects carries `⊗⁺` to `⊠`: maps `θ((0, H) ⊗⁺ (0, H')) → K` in
`Hopf_{κ,n}` are the bilinear maps `H ⊗ H' → K`.
Catalogue: ht-con-monoidal-extension-of-the-inclusion-of-connected-torsion-hop. -/
theorem theta_tensor_homEquiv
    {box : HopfTorsionCat κ p n ⥤ HopfTorsionCat κ p n ⥤ HopfTorsionCat κ p n}
    {boxM : UnitalSymmetricMonoidal box} (θ : TorsionInclusionExtension κ p n T S hS hM box boxM)
    (H H' : ConnectedHopfTorsionCat κ p n)
    (K : HopfTorsionCat κ p n) :
    Nonempty ((θ.functor.obj (((Unitalization.tensor p n T S hS).obj
        ((0 : ModuleCat.{0} (ZMod (p ^ n))), H)).obj ((0 : ModuleCat.{0} (ZMod (p ^ n))), H')) ⟶
        K) ≃ Bialgebra.BilinearHom κ H.obj.obj.obj.obj H'.obj.obj.obj.obj K.obj.obj.obj) :=
  ⟨((((θ.tensorIso.app (0, H)).app (0, H')) ≪≫ (box.mapIso (θ.extendIso.app H)).app _ ≪≫
    (box.obj _).mapIso (θ.extendIso.app H')).homCongr (Iso.refl K)).trans
      (θ.boxHomEquiv _ _ K)⟩

/-- `θ` restricted to `Hopf^c_{κ,n}` is the inclusion, and the tensor `S` it extends is `⊠`: maps
`S(H, H') → K` are the bilinear maps `H ⊗ H' → K`.
Catalogue: ht-con-monoidal-extension-of-the-inclusion-of-connected-torsion-hop. -/
theorem theta_s_homEquiv
    {box : HopfTorsionCat κ p n ⥤ HopfTorsionCat κ p n ⥤ HopfTorsionCat κ p n}
    {boxM : UnitalSymmetricMonoidal box} (θ : TorsionInclusionExtension κ p n T S hS hM box boxM)
    (H H' K : ConnectedHopfTorsionCat κ p n) :
    Nonempty (θ.functor.obj ((0 : ModuleCat.{0} (ZMod (p ^ n))), H) ≅
      (torsionInclusion κ p n).obj H) ∧
    Nonempty (((S.obj H).obj H' ⟶ K) ≃
      Bialgebra.BilinearHom κ H.obj.obj.obj.obj H'.obj.obj.obj.obj K.obj.obj.obj.obj) :=
  ⟨⟨θ.extendIso.app H⟩, ⟨θ.sHomEquiv H H' K⟩⟩

/-- Given `θ`, `Hopf_{κ,n}` has an object whose bialgebra is `κ[ℤ/pⁿℤ]` (namely `θ(ℤ/pⁿ, 0)`).
Catalogue: ht-con-monoidal-extension-of-the-inclusion-of-connected-torsion-hop. -/
theorem theta_unit_realized
    {box : HopfTorsionCat κ p n ⥤ HopfTorsionCat κ p n ⥤ HopfTorsionCat κ p n}
    {boxM : UnitalSymmetricMonoidal box} (θ : TorsionInclusionExtension κ p n T S hS hM box boxM) :
    ∃ X : HopfTorsionCat κ p n,
      Nonempty (X.obj.obj.obj ≃ₐc[κ] MonoidAlgebra κ (Multiplicative (ZMod (p ^ n)))) :=
  ⟨_, ⟨θ.unitEquiv⟩⟩

/-- The braiding of `S` is an involution on `x ⊗ y` (it is the braiding of `⊠`).
Catalogue: ht-con-monoidal-extension-of-the-inclusion-of-connected-torsion-hop. -/
theorem theta_sBraiding_twice
    {box : HopfTorsionCat κ p n ⥤ HopfTorsionCat κ p n ⥤ HopfTorsionCat κ p n}
    {boxM : UnitalSymmetricMonoidal box} (θ : TorsionInclusionExtension κ p n T S hS hM box boxM)
    (H H' : ConnectedHopfTorsionCat κ p n) (x : H.obj.obj.obj.obj) (y : H'.obj.obj.obj.obj) :
    ((hM.braiding.hom.app H').app H).hom.hom.hom.hom.hom
      (((hM.braiding.hom.app H).app H').hom.hom.hom.hom.hom
        ((θ.sHomEquiv H H' _ (𝟙 _)).toCoalgHom (x ⊗ₜ[κ] y))) =
      (θ.sHomEquiv H H' _ (𝟙 _)).toCoalgHom (x ⊗ₜ[κ] y) := by
  rw [θ.sBraiding, θ.sBraiding]

/-- The unit of `⊠` acts through the augmentation: the left unitor of `boxM` sends `[0] ⊗ x` to
`ε(x) · 1` (`[0] = 1` in `κ[ℤ/pⁿ]`, and the unitor is bilinear, through `boxHomEquiv_comp`).
Catalogue: ht-con-monoidal-extension-of-the-inclusion-of-connected-torsion-hop. -/
theorem theta_boxLeftUnitor_zero
    {box : HopfTorsionCat κ p n ⥤ HopfTorsionCat κ p n ⥤ HopfTorsionCat κ p n}
    {boxM : UnitalSymmetricMonoidal box} (θ : TorsionInclusionExtension κ p n T S hS hM box boxM)
    (H : HopfTorsionCat κ p n) (x : H.obj.obj.obj) :
    (boxM.leftUnitor.hom.app H).hom.hom.hom.hom ((θ.boxHomEquiv boxM.unit H _ (𝟙 _)).toCoalgHom
      (θ.boxUnitEquiv.symm (MonoidAlgebra.single (Multiplicative.ofAdd 0) 1) ⊗ₜ[κ] x)) =
      algebraMap κ H.obj.obj.obj (Coalgebra.counit (R := κ) x) := by
  have h1 : MonoidAlgebra.single (Multiplicative.ofAdd (0 : ZMod (p ^ n))) (1 : κ) = 1 := by
    rw [ofAdd_zero]
    rfl
  have h2 := θ.boxHomEquiv_comp (𝟙 ((box.obj boxM.unit).obj H)) (boxM.leftUnitor.hom.app H)
  rw [Category.id_comp] at h2
  rw [h1, map_one]
  exact (congrArg (fun μ => μ.toCoalgHom ((1 : boxM.unit.obj.obj.obj) ⊗ₜ[κ] x)) h2).symm.trans
    ((θ.boxHomEquiv boxM.unit H H (boxM.leftUnitor.hom.app H)).map_one_tmul x)

end Theta

section UnitModP

variable (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p] [PerfectRing κ p] (n : ℕ)

/-- The unit `θ'(ℤ/pⁿ, 0) ≅ W(κ)/pⁿ` is not zero for `n ≥ 1`: were `W(κ)/pⁿ` zero, the unitor of
`LMod_{D_κ/pⁿ}` would make `κ_F ≅ W(κ)/pⁿ ⊗~ κ_F` zero.
Catalogue: ht-con-monoidal-extension-of-the-dieudonn-module-functor-on-torsion. -/
theorem unitModP_nontrivial (hn : 1 ≤ n) : Nontrivial (DieudonneRing.unitModP p κ n).obj := by
  by_contra h
  rw [not_nontrivial_iff_subsingleton] at h
  have h' : Subsingleton (DieudonneRing.UnitModuleModP p κ n) := h
  have hKF : ∀ x : DieudonneRing.KF p κ, (p : DieudonneRing p κ) ^ n • x = 0 := fun x => by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [pow_succ, mul_smul, ← DieudonneRing.F_mul_V, mul_smul, DieudonneRing.KF.V_smul, smul_zero,
      smul_zero]
  have hT : (LinearMap.id : DieudonneRing.Tensor p κ (DieudonneRing.UnitModuleModP p κ n)
      (DieudonneRing.KF p κ) →ₗ[DieudonneRing p κ] _) = 0 :=
    DieudonneRing.Tensor.ext fun c y => by
      rw [LinearMap.id_apply, LinearMap.zero_apply, Subsingleton.elim c 0, map_zero,
        AddMonoidHom.zero_apply]
  have h1 := (DieudonneRing.Tensor.lidModP p κ hKF).apply_symm_apply (DieudonneRing.kfOne p κ)
  rw [show (DieudonneRing.Tensor.lidModP p κ hKF).symm (DieudonneRing.kfOne p κ) = 0 from
    LinearMap.congr_fun hT _, map_zero] at h1
  exact one_ne_zero (α := κ) h1.symm

/-- `F` acts on the unit `W(κ)/pⁿ` of `LMod_{D_κ/pⁿ}` as on `W(κ)`, by `pφ`: `F [w] = [p φ(w)]`
(so at `n = 1`, on `W(κ)/p = κ`, `F` is zero).
Catalogue: ht-con-monoidal-extension-of-the-dieudonn-module-functor-on-torsion. -/
theorem unitModP_F_smul (w : DieudonneRing.UnitModule p κ) :
    DieudonneRing.F p κ • (Submodule.Quotient.mk w : DieudonneRing.UnitModuleModP p κ n) =
      Submodule.Quotient.mk (show DieudonneRing.UnitModule p κ from
        (p : WittVector p κ) * WittVector.frobenius (show WittVector p κ from w)) := by
  rw [← Submodule.Quotient.mk_smul]
  exact congrArg Submodule.Quotient.mk (DieudonneRing.unitAction_F p κ w)

end UnitModP

section ThetaPrime

variable (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p] [PerfectRing κ p] (n : ℕ)
  [Preadditive (ConnectedHopfTorsionCat κ p n)]
  [HasBinaryCoproducts (ConnectedHopfTorsionCat κ p n)]
  [HasZeroObject (ConnectedHopfTorsionCat κ p n)]
  {T : AbTensoring (ConnectedHopfTorsionCat κ p n)}
  {S : ConnectedHopfTorsionCat κ p n ⥤ ConnectedHopfTorsionCat κ p n ⥤
    ConnectedHopfTorsionCat κ p n} {hS : Unitalization.TensorHypotheses p n S}
  {hM : Unitalization.MonoidalHypotheses p n T hS}

open ZeroObject

/-- `θ'` carries `⊗⁺` of connected objects to `⊗~`: `θ'((0, H) ⊗⁺ (0, H')) ≅ DM(H) ⊗~ DM(H')`,
where `S(H, H')` is `⊠` (maps `S(H, H') → K` are bilinear maps `H ⊗ H' → K`).
Catalogue: ht-con-monoidal-extension-of-the-dieudonn-module-functor-on-torsion. -/
theorem thetaPrime_tensor_zero
    {tensorM : UnitalSymmetricMonoidal (DieudonneRing.tensorFunctorModP p κ n)}
    (θ : DieudonneRing.DieudonneTorsionExtension p κ n T S hS hM tensorM)
    (H H' K : ConnectedHopfTorsionCat κ p n) :
    Nonempty (θ.ext.functor.obj (((Unitalization.tensor p n T S hS).obj
        ((0 : ModuleCat.{0} (ZMod (p ^ n))), H)).obj ((0 : ModuleCat.{0} (ZMod (p ^ n))), H')) ≅
      ((DieudonneRing.tensorFunctorModP p κ n).obj (θ.dm.obj H)).obj (θ.dm.obj H')) ∧
    Nonempty (((S.obj H).obj H' ⟶ K) ≃
      Bialgebra.BilinearHom κ H.obj.obj.obj.obj H'.obj.obj.obj.obj K.obj.obj.obj.obj) :=
  ⟨⟨(θ.ext.tensorIso.app (0, H)).app (0, H') ≪≫
    ((DieudonneRing.tensorFunctorModP p κ n).mapIso (θ.ext.extendIso.app H)).app _ ≪≫
    ((DieudonneRing.tensorFunctorModP p κ n).obj _).mapIso (θ.ext.extendIso.app H')⟩,
    ⟨θ.sHomEquiv H H' K⟩⟩

/-- `Vᵏ` on `DM` of a torsion connected Hopf algebra is the `k`-th iterate of Verschiebung on
`DM(H)` (so `V`-nilpotence is that of `DM(H)`).
Catalogue: ht-con-monoidal-extension-of-the-dieudonn-module-functor-on-torsion. -/
theorem thetaPrime_dm_V_pow
    {tensorM : UnitalSymmetricMonoidal (DieudonneRing.tensorFunctorModP p κ n)}
    (θ : DieudonneRing.DieudonneTorsionExtension p κ n T S hS hM tensorM)
    (H : ConnectedHopfTorsionCat κ p n) (x : (θ.dm.obj H).obj) (k : ℕ) :
    θ.dmEquiv H (DieudonneRing.V p κ ^ k • x) =
      (HopfAlgebra.DieudonneModule.verschiebung p κ H.obj.obj.obj.obj)^[k] (θ.dmEquiv H x) := by
  induction k generalizing x with
  | zero => rw [pow_zero, one_smul, Function.iterate_zero, id]
  | succ k ih =>
    rw [pow_succ, mul_smul, ih (DieudonneRing.V p κ • x), θ.dmEquiv_V H x]
    exact (Function.iterate_succ_apply _ k _).symm

end ThetaPrime

section Galois

variable (κ L : Type u) [Field κ] [Field L] [Algebra κ L]

/-- The natural action of `Gal(L/κ)` on an algebraic extension `L` is continuous.
Catalogue: ht-con-galois-descent-for-dieudonn-modules-and-hopf-algebras-homoto. -/
theorem isContinuousGaloisAction_self [Algebra.IsAlgebraic κ L] :
    DieudonneRing.IsContinuousGaloisAction κ L fun σ (x : L) => σ x := fun x =>
  ⟨IntermediateField.adjoin κ {x},
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral x),
    fun σ hσ => (IntermediateField.mem_fixingSubgroup_iff _ σ).1 hσ x
      (IntermediateField.mem_adjoin_simple_self κ x)⟩

/-- For the trivial extension `κ/κ` every Galois module is continuous.
Catalogue: ht-con-galois-descent-for-dieudonn-modules-and-hopf-algebras-homoto. -/
theorem galoisModule_self_isContinuous (p : ℕ) [Fact p.Prime] [CharP κ p] (n : ℕ)
    (N : DieudonneRing.GaloisModule p κ κ n) :
    DieudonneRing.IsContinuousGaloisAction κ κ fun σ => N.act σ := fun x =>
  ⟨⊥, inferInstance, fun σ _ => by rw [Subsingleton.elim σ 1]; exact N.act_one x⟩

/-- Each `σ` of a Galois module is `W(κ)`-linear: `σ` fixes `κ`, so `W(σ)` fixes `W(κ) ⊆ W(L)`.
Catalogue: ht-con-galois-descent-for-dieudonn-modules-and-hopf-algebras-homoto. -/
theorem galoisModule_act_wittLinear (p : ℕ) [Fact p.Prime] [CharP L p] (n : ℕ)
    (N : DieudonneRing.GaloisModule p κ L n) (σ : L ≃ₐ[κ] L) (c : WittVector p κ)
    (x : N.obj.obj) :
    N.act σ (DieudonneRing.ι (WittVector.map (algebraMap κ L) c) • x) =
      DieudonneRing.ι (WittVector.map (algebraMap κ L) c) • N.act σ x := by
  rw [N.act_ι]
  congr 2
  ext k
  simp only [WittVector.map_coeff, RingHom.coe_coe, AlgEquiv.commutes]

/-- On the base change `D_L ⊗_{D_κ} M`, `Gal(L/κ)` fixes every `1 ⊗ x` (it acts on `D_L` only).
Catalogue: ht-con-galois-descent-for-dieudonn-modules-and-hopf-algebras-homoto. -/
theorem baseChange_act_one_tmul (p : ℕ) [Fact p.Prime] [CharP L p] [CharP κ p] (n : ℕ)
    (N : DieudonneRing.LModModP p κ n) (σ : L ≃ₐ[κ] L) (x : N.obj) :
    ((DieudonneRing.baseChange p κ L n).obj N).act σ
      (Submodule.Quotient.mk (Finsupp.single x 1)) =
      Submodule.Quotient.mk (Finsupp.single x 1) := by
  have h : Finsupp.mapRange.addMonoidHom (DieudonneRing.galoisRingHom p κ L σ).toAddMonoidHom
      (Finsupp.single x (1 : DieudonneRing p L)) = Finsupp.single x 1 := by
    simp only [RingHom.toAddMonoidHom_eq_coe, Finsupp.mapRange.addMonoidHom_apply,
      AddMonoidHom.coe_coe, Finsupp.mapRange_single, map_one]
  exact congrArg Submodule.Quotient.mk h

/-- Degenerate case `L = κ`: `Gal(κ/κ)` is trivial, so every action on an object of
`Hopf^{Gal}_{κ,n}` is the identity.
Catalogue: ht-con-galois-descent-for-dieudonn-modules-and-hopf-algebras-homoto. -/
theorem galoisHopf_self_act (p n : ℕ) (X : DieudonneRing.GaloisHopf p κ κ n) (σ : κ ≃ₐ[κ] κ)
    (x : X.obj.obj.obj.obj) : X.act σ x = x := by
  rw [Subsingleton.elim σ 1]
  exact X.act_one x

/-- A nontrivial `σ ∈ Gal(L/κ)` never acts trivially on an object of `Hopf^{Gal}_{L,n}`: `σ` is
`σ`-semilinear, so `σ = id` on `H` would give `l · 1 = σ(l) · 1` in `H ≠ 0` for every `l ∈ L`.
Catalogue: ht-con-galois-descent-for-dieudonn-modules-and-hopf-algebras-homoto. -/
theorem galoisHopf_act_ne_id (p n : ℕ) (X : DieudonneRing.GaloisHopf p κ L n) (σ : L ≃ₐ[κ] L)
    (hσ : σ ≠ 1) : X.act σ ≠ RingHom.id _ := by
  intro h
  have : Nontrivial X.obj.obj.obj.obj := ⟨⟨0, 1, fun h0 => by
    have h1 := congrArg (Coalgebra.counit (R := L)) h0
    rw [map_zero, Bialgebra.counit_one] at h1
    exact zero_ne_one h1⟩⟩
  refine hσ (AlgEquiv.ext fun l => (algebraMap L X.obj.obj.obj.obj).injective ?_)
  have hl := X.act_smul σ l 1
  rw [h, RingHom.id_apply, RingHom.id_apply] at hl
  rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, ← hl]
  rfl

/-- `σ` acts on the base change `L ⊗[κ] H` by `σ ⊗ id`.
Catalogue: ht-con-galois-descent-for-dieudonn-modules-and-hopf-algebras-homoto. -/
theorem baseChangeHopf_act_tmul (p n : ℕ) (H : HopfTorsionCat κ p n) (σ : L ≃ₐ[κ] L) (l : L)
    (h : H.obj.obj.obj) :
    ((DieudonneRing.baseChangeHopf p κ L n).obj H).act σ (l ⊗ₜ[κ] h) = σ l ⊗ₜ[κ] h :=
  rfl

end Galois

section Degenerate

/-- Every hom-set of `B` is a singleton: every object is a zero object. -/
def AllZero (B : Type*) [Category B] : Prop :=
  ∀ X Y : B, Nonempty (X ⟶ Y) ∧ Subsingleton (X ⟶ Y)

namespace AllZero

variable {B : Type*} [Category B] (h : AllZero B)
include h

/-- The unique morphism. -/
def hom (X Y : B) : X ⟶ Y := Classical.choice (h X Y).1

/-- Any two morphisms of a category of zero objects are equal. -/
theorem hom_ext {X Y : B} (f g : X ⟶ Y) : f = g := @Subsingleton.elim _ (h X Y).2 f g

/-- The unique isomorphism. -/
def iso (X Y : B) : X ≅ Y := ⟨h.hom X Y, h.hom Y X, h.hom_ext _ _, h.hom_ext _ _⟩

/-- A functor category into a category of zero objects is one. -/
theorem functor (C : Type*) [Category C] : AllZero (C ⥤ B) := fun _ _ =>
  ⟨⟨{ app := fun _ => h.hom _ _, naturality := fun _ _ _ => h.hom_ext _ _ }⟩,
    ⟨fun _ _ => NatTrans.ext (funext fun _ => h.hom_ext _ _)⟩⟩

/-- Every cocone in `B` is a colimit. -/
def isColimit {J : Type*} [Category J] {K : J ⥤ B} (c : Cocone K) : IsColimit c where
  desc _ := h.hom _ _
  fac _ _ := h.hom_ext _ _
  uniq _ _ _ := h.hom_ext _ _

/-- Every functor into a category of zero objects preserves colimits. -/
theorem preservesColimits {C : Type*} [Category C] (F : C ⥤ B) :
    PreservesColimitsOfSize.{0, 0} F :=
  ⟨fun {_} _ => ⟨fun {_} => ⟨fun _ => ⟨h.isColimit _⟩⟩⟩⟩

/-- A nonempty category of zero objects has a zero object. -/
theorem hasZeroObject [Nonempty B] : HasZeroObject B :=
  ⟨⟨Classical.arbitrary B, ⟨fun _ => ⟨⟨⟨h.hom _ _⟩, fun _ => h.hom_ext _ _⟩⟩,
    fun _ => ⟨⟨⟨h.hom _ _⟩, fun _ => h.hom_ext _ _⟩⟩⟩⟩⟩

/-- A category of zero objects has binary coproducts (any object is one). -/
theorem hasBinaryCoproducts : HasBinaryCoproducts B :=
  ⟨fun K => HasColimit.mk ⟨⟨K.obj ⟨.left⟩,
    { app := fun _ => h.hom _ _, naturality := fun _ _ _ => h.hom_ext _ _ }⟩, h.isColimit _⟩⟩

/-- The constant tensoring `M ⊗ C = C` of a category of zero objects. -/
def abTensoring : AbTensoring B where
  tensor := (Functor.const _).obj (𝟭 B)
  unitIso := Iso.refl _
  preservesColimits_left _ := h.preservesColimits _
  preservesColimits_right _ := h.preservesColimits _

end AllZero

variable (κ : Type u) [Field κ]

/-- In a `1`-torsion bialgebra (`id = ηε`) every `x` is `η(ε x)`. -/
theorem eq_algebraMap_counit {H : Type v} [CommRing H] [Bialgebra κ H] {p : ℕ}
    (h : Bialgebra.IsTorsionBy κ H (p ^ 0)) (x : H) :
    x = algebraMap κ H (Coalgebra.counit x) := by
  rw [pow_zero] at h
  unfold Bialgebra.IsTorsionBy at h
  rw [pow_one] at h
  exact congrArg (fun f : WithConv (H →ₐ[κ] H) => f.ofConv x) h

/-- Bialgebra maps into a `1`-torsion bialgebra are unique. -/
theorem bialgHom_ext_of_torsion {A H : Type v} [CommRing A] [Bialgebra κ A] [CommRing H]
    [Bialgebra κ H] {p : ℕ} (h : Bialgebra.IsTorsionBy κ H (p ^ 0)) (f g : A →ₐc[κ] H) :
    f = g :=
  BialgHom.ext fun x => (eq_algebraMap_counit κ h (f x)).trans <| by
    rw [CoalgHomClass.counit_comp_apply, ← CoalgHomClass.counit_comp_apply g]
    exact (eq_algebraMap_counit κ h (g x)).symm

/-- The trivial bialgebra `κ` in `BiAlg_κ`. -/
def trivBialg : CommCocommBialgCat.{u, u} κ :=
  ⟨CommBialgCat.of κ κ, inferInstanceAs (Coalgebra.IsCocomm κ κ)⟩

/-- The trivial bialgebra `κ` is Hopf (every map into it has a convolution inverse). -/
theorem trivBialg_isHopf : CommCocommBialgCat.IsHopf (trivBialg κ) := fun C f => by
  refine ⟨f, ?_⟩
  have h1 : toConv (f : C.obj →ₗ[κ] (trivBialg κ).obj) = 1 := by
    rw [LinearMap.convOne_def]
    congr 1
    exact LinearMap.ext fun x => CoalgHomClass.counit_comp_apply f x
  rw [h1, one_mul]

open TensorProduct in
/-- The trivial bialgebra `κ` is connected. -/
theorem trivBialg_isConnected : Bialgebra.IsConnected κ κ := fun x hx => by
  have key : ∀ y : AlgebraicClosure κ ⊗[κ] κ,
      algebraMap (AlgebraicClosure κ) _ (Coalgebra.counit (R := AlgebraicClosure κ) y) = y := by
    intro y
    induction y using TensorProduct.induction_on with
    | zero => rw [map_zero, map_zero]
    | tmul a b =>
      rw [TensorProduct.counit_tmul, Algebra.TensorProduct.algebraMap_apply]
      change (b • a) ⊗ₜ[κ] (1 : κ) = a ⊗ₜ[κ] b
      rw [TensorProduct.smul_tmul, smul_eq_mul, mul_one]
    | add a b ha hb => rw [map_add, map_add, ha, hb]
  rw [← key x, hx.counit_eq_one, map_one]

/-- The trivial bialgebra `κ` is `p⁰ = 1`-torsion. -/
theorem trivBialg_isTorsionBy (p : ℕ) : Bialgebra.IsTorsionBy κ κ (p ^ 0) := by
  rw [Bialgebra.IsTorsionBy, pow_zero, pow_one]
  exact WithConv.ofConv_injective (Subsingleton.elim _ _)

/-- `κ` as an object of `Hopf^c_{κ,0}`. -/
def trivConnected (p : ℕ) : ConnectedHopfTorsionCat κ p 0 :=
  ⟨⟨⟨trivBialg κ, trivBialg_isHopf κ⟩, trivBialg_isConnected κ⟩, trivBialg_isTorsionBy κ p⟩

/-- `Hopf_{κ,0}` is a category of zero objects. -/
theorem allZero_hopfTorsion (p : ℕ) : AllZero (HopfTorsionCat κ p 0) := fun _ Y =>
  ⟨⟨ObjectProperty.homMk (ObjectProperty.homMk (ObjectProperty.homMk
      (CommBialgCat.ofHom ((Bialgebra.unitBialgHom κ _).comp (Bialgebra.counitBialgHom κ _)))))⟩,
    ⟨fun _ _ => ObjectProperty.hom_ext _ (ObjectProperty.hom_ext _ (ObjectProperty.hom_ext _
      (CommBialgCat.hom_ext (bialgHom_ext_of_torsion κ Y.property _ _))))⟩⟩

/-- `Hopf^c_{κ,0}` is a category of zero objects. -/
theorem allZero_connectedHopfTorsion (p : ℕ) : AllZero (ConnectedHopfTorsionCat κ p 0) :=
  fun _ Y =>
  ⟨⟨ObjectProperty.homMk (ObjectProperty.homMk (ObjectProperty.homMk (ObjectProperty.homMk
      (CommBialgCat.ofHom ((Bialgebra.unitBialgHom κ _).comp (Bialgebra.counitBialgHom κ _))))))⟩,
    ⟨fun _ _ => ObjectProperty.hom_ext _ (ObjectProperty.hom_ext _ (ObjectProperty.hom_ext _
      (ObjectProperty.hom_ext _
        (CommBialgCat.hom_ext (bialgHom_ext_of_torsion κ Y.property _ _)))))⟩⟩

/-- `Hopf^c_{κ,0}` has binary coproducts (it is a category of zero objects). -/
instance (p : ℕ) : HasBinaryCoproducts (ConnectedHopfTorsionCat κ p 0) :=
  (allZero_connectedHopfTorsion κ p).hasBinaryCoproducts

/-- `Hopf^c_{κ,0}` has a zero object, `κ`. -/
instance (p : ℕ) : HasZeroObject (ConnectedHopfTorsionCat κ p 0) :=
  have : Nonempty (ConnectedHopfTorsionCat κ p 0) := ⟨trivConnected κ p⟩
  (allZero_connectedHopfTorsion κ p).hasZeroObject

/-- `κ ≃ κ[ℤ/p⁰]` as bialgebras. -/
def trivBialgEquiv (p : ℕ) : κ ≃ₐc[κ] MonoidAlgebra κ (Multiplicative (ZMod (p ^ 0))) :=
  have : Subsingleton (ZMod (p ^ 0)) := ZMod.subsingleton_iff.2 (pow_zero p)
  BialgEquiv.ofBialgHom (Bialgebra.unitBialgHom κ _) (Bialgebra.counitBialgHom κ _)
    (bialgHom_ext_of_torsion κ (p := p)
      ((isTorsionBy_monoidAlgebra_iff κ _ _).2 fun g => by
        exact Subsingleton.elim _ _) _ _)
    (bialgHom_ext_of_torsion κ (trivBialg_isTorsionBy κ p) _ _)

section DieudonneDegenerate

variable (p : ℕ) [Fact p.Prime] [CharP κ p] [PerfectRing κ p]

omit [PerfectRing κ p] in
/-- `LMod_{D_κ/p⁰}` is a category of zero objects. -/
theorem allZero_lModModP_zero : AllZero (DieudonneRing.LModModP p κ 0) := fun _ Y =>
  have hY : ∀ y : Y.obj, y = 0 := fun y => by
    simpa only [pow_zero, one_smul] using Y.property y
  ⟨⟨ObjectProperty.homMk 0⟩, ⟨fun _ _ => ObjectProperty.hom_ext _ (ModuleCat.hom_ext
    (LinearMap.ext fun _ => (hY _).trans (hY _).symm))⟩⟩

/-- The zero `D_κ`-module, an object of `LMod_{D_κ/p⁰}`. -/
def zeroModP : DieudonneRing.LModModP p κ 0 :=
  ⟨ModuleCat.of (DieudonneRing p κ) PUnit.{u + 1}, fun _ => rfl⟩

omit [CharP κ p] [PerfectRing κ p] in
/-- The Dieudonné module of a `1`-torsion Hopf algebra is zero. -/
theorem dieudonneModule_subsingleton {H : Type u} [CommRing H] [Bialgebra κ H]
    (h : Bialgebra.IsTorsionBy κ H (p ^ 0)) : Subsingleton (HopfAlgebra.DieudonneModule p κ H) := by
  have hl : ∀ n (x : HopfAlgebra.DieudonneLevel p κ H n), x = 0 := fun _ _ =>
    Additive.toMul.injective (WithConv.ofConv_injective (bialgHom_ext_of_torsion κ h _ _))
  have h0 : ∀ z : HopfAlgebra.DieudonneModule p κ H, z = 0 := fun z =>
    AddCommGroup.DirectLimit.induction_on z fun i x => by rw [hl i x, map_zero]
  exact ⟨fun a b => (h0 a).trans (h0 b).symm⟩

end DieudonneDegenerate

/-- `PUnit ≃+ M` for a subsingleton group `M`. -/
def punitAddEquiv {M : Type*} [AddCommGroup M] (hM : Subsingleton M) : PUnit.{u + 1} ≃+ M where
  toFun _ := 0
  invFun _ := PUnit.unit
  left_inv _ := rfl
  right_inv _ := Subsingleton.elim _ _
  map_add' _ _ := (add_zero 0).symm

end Degenerate

section DegenerateExtensions

namespace AllZero

variable {B : Type*} [Category B] (h : AllZero B)
include h

/-- The preadditive structure of a category of zero objects (every hom-group is trivial). -/
def preadditive : Preadditive B where
  homGroup X Y :=
    letI : Unique (X ⟶ Y) := ⟨⟨h.hom X Y⟩, fun _ => h.hom_ext _ _⟩
    (Equiv.ofUnique (X ⟶ Y) PUnit.{1}).addCommGroup
  add_comp _ _ _ _ _ _ := h.hom_ext _ _
  comp_add _ _ _ _ _ _ := h.hom_ext _ _

end AllZero

variable (κ : Type u) [Field κ] (p : ℕ)

/-- In a `1`-torsion bialgebra two elements with the same counit are equal. -/
theorem eq_of_counit_eq {H : Type v} [CommRing H] [Bialgebra κ H]
    (h : Bialgebra.IsTorsionBy κ H (p ^ 0)) {x y : H}
    (hxy : Coalgebra.counit (R := κ) x = Coalgebra.counit (R := κ) y) : x = y := by
  rw [eq_algebraMap_counit κ h x, eq_algebraMap_counit κ h y, hxy]

/-- There is at most one bilinear map of Hopf algebras into a `1`-torsion bialgebra. -/
theorem bilinearHom_eq {H H' K : Type u} [CommRing H] [Bialgebra κ H] [CommRing H']
    [Bialgebra κ H'] [CommRing K] [Bialgebra κ K] (h : Bialgebra.IsTorsionBy κ K (p ^ 0))
    (μ ν : Bialgebra.BilinearHom κ H H' K) : μ = ν := by
  obtain ⟨f, _, _, _, _⟩ := μ
  obtain ⟨g, _, _, _, _⟩ := ν
  obtain rfl : f = g := CoalgHom.ext fun z => eq_of_counit_eq κ p h (by
    rw [CoalgHomClass.counit_comp_apply, CoalgHomClass.counit_comp_apply])
  rfl

/-- Bilinear maps of Hopf algebras into a `1`-torsion bialgebra: there is exactly one,
`x ⊗ y ↦ ε(x) ε(y)`. -/
def bilinearHomUnique {H H' K : Type u} [CommRing H] [Bialgebra κ H] [CommRing H']
    [Bialgebra κ H'] [CommRing K] [Bialgebra κ K] (h : Bialgebra.IsTorsionBy κ K (p ^ 0)) :
    Unique (Bialgebra.BilinearHom κ H H' K) where
  default := ((DieudonneConnectedSanity.unitBilinearHom κ).precomp
    (Bialgebra.counitBialgHom κ H) (Bialgebra.counitBialgHom κ H')).postcomp
      (Bialgebra.unitBialgHom κ K)
  uniq _ := bilinearHom_eq κ p h _ _

/-- `κ` as an object of `Hopf_{κ,0}`. -/
def trivHopfTorsion : HopfTorsionCat κ p 0 :=
  ⟨⟨trivBialg κ, trivBialg_isHopf κ⟩, trivBialg_isTorsionBy κ p⟩

/-- `Hopf^c_{κ,0}` is preadditive (it is a category of zero objects). -/
instance : Preadditive (ConnectedHopfTorsionCat κ p 0) :=
  (allZero_connectedHopfTorsion κ p).preadditive

/-- The constant tensor `S(H, H') = κ` on `Hopf^c_{κ,0}`. -/
def sZero : ConnectedHopfTorsionCat κ p 0 ⥤ ConnectedHopfTorsionCat κ p 0 ⥤
    ConnectedHopfTorsionCat κ p 0 :=
  (Functor.const _).obj ((Functor.const _).obj (trivConnected κ p))

/-- The hypotheses of Construction 1.4.2 hold for `S` at `n = 0`. -/
theorem sZero_hypotheses : Unitalization.TensorHypotheses p 0 (sZero κ p) where
  isZModLinear _ _ _ := (allZero_connectedHopfTorsion κ p).hom_ext _ _
  preservesColimits_left _ := (allZero_connectedHopfTorsion κ p).preservesColimits _
  preservesColimits_right _ := (allZero_connectedHopfTorsion κ p).preservesColimits _

/-- The monoidal hypotheses of Construction 1.4.2 for `S` at `n = 0` (all isomorphisms unique). -/
def sZeroMonoidal : Unitalization.MonoidalHypotheses p 0
    (allZero_connectedHopfTorsion κ p).abTensoring (sZero_hypotheses κ p) where
  associator := ((((allZero_connectedHopfTorsion κ p).functor _).functor _).functor _).iso _ _
  braiding := (((allZero_connectedHopfTorsion κ p).functor _).functor _).iso _ _
  pentagon _ _ _ _ := (allZero_connectedHopfTorsion κ p).hom_ext _ _
  hexagon _ _ _ := (allZero_connectedHopfTorsion κ p).hom_ext _ _
  symmetry _ _ := (allZero_connectedHopfTorsion κ p).hom_ext _ _
  actionAssoc := ((((allZero_connectedHopfTorsion κ p).functor _).functor _).functor _).iso _ _
  actionCompat := ((((allZero_connectedHopfTorsion κ p).functor _).functor _).functor _).iso _ _
  actionPentagon _ _ _ _ := (allZero_connectedHopfTorsion κ p).hom_ext _ _
  actionUnit_left _ _ := (allZero_connectedHopfTorsion κ p).hom_ext _ _
  actionUnit_right _ _ := (allZero_connectedHopfTorsion κ p).hom_ext _ _
  compat_actionAssoc _ _ _ _ := (allZero_connectedHopfTorsion κ p).hom_ext _ _
  compat_associator _ _ _ _ := (allZero_connectedHopfTorsion κ p).hom_ext _ _
  compat_braiding _ _ _ _ := (allZero_connectedHopfTorsion κ p).hom_ext _ _

/-- Maps out of `S(H, H')` at `n = 0` are the (unique) bilinear maps. -/
@[irreducible] def sZeroHomEquiv (H H' K : ConnectedHopfTorsionCat κ p 0) :
    (((sZero κ p).obj H).obj H' ⟶ K) ≃
      Bialgebra.BilinearHom κ H.obj.obj.obj.obj H'.obj.obj.obj.obj K.obj.obj.obj.obj :=
  letI : Unique (((sZero κ p).obj H).obj H' ⟶ K) :=
    ⟨⟨(allZero_connectedHopfTorsion κ p).hom _ _⟩,
      fun _ => (allZero_connectedHopfTorsion κ p).hom_ext _ _⟩
  letI := bilinearHomUnique κ p (H := H.obj.obj.obj.obj) (H' := H'.obj.obj.obj.obj) K.property
  Equiv.ofUnique _ _

/-- A bilinear map of Hopf algebras preserves the counit. -/
theorem counit_bilinearHom_apply {H H' K : Type u} [CommRing H] [Bialgebra κ H] [CommRing H']
    [Bialgebra κ H'] [CommRing K] [Bialgebra κ K] (μ : Bialgebra.BilinearHom κ H H' K)
    (z : H ⊗[κ] H') : Coalgebra.counit (R := κ) (μ.toCoalgHom z) = Coalgebra.counit (R := κ) z :=
  CoalgHomClass.counit_comp_apply _ _

/-- A morphism of `Hopf^c_{κ,n}` preserves the counit. -/
theorem counit_connectedHom_apply {n : ℕ} {X Y : ConnectedHopfTorsionCat κ p n} (f : X ⟶ Y)
    (z : X.obj.obj.obj.obj) :
    Coalgebra.counit (R := κ) (f.hom.hom.hom.hom.hom z) = Coalgebra.counit (R := κ) z :=
  CoalgHomClass.counit_comp_apply _ _

/-- At `n = 0` the braiding of `S` is the swap on universal elements. -/
theorem sZero_braiding : SBraidingIsSwap κ p 0 (sZeroMonoidal κ p) (sZeroHomEquiv κ p) :=
  fun H H' x y => eq_of_counit_eq κ p (((sZero κ p).obj H').obj H).property (by
    simp only [CoalgHomClass.counit_comp_apply, TensorProduct.counit_tmul, smul_eq_mul, mul_comm])

/-- Bilinear maps of Hopf algebras preserve the counit, so both reassociations of `x ⊗ y ⊗ z`
have counit `ε(x) ε(y) ε(z)`. -/
theorem counit_bilinearHom_assoc {H H' H'' K K' W : Type u} [CommRing H] [Bialgebra κ H]
    [CommRing H'] [Bialgebra κ H'] [CommRing H''] [Bialgebra κ H''] [CommRing K] [Bialgebra κ K]
    [CommRing K'] [Bialgebra κ K'] [CommRing W] [Bialgebra κ W]
    (μ₁ : Bialgebra.BilinearHom κ H H' K) (μ₂ : Bialgebra.BilinearHom κ K H'' W)
    (μ₃ : Bialgebra.BilinearHom κ H K' W) (μ₄ : Bialgebra.BilinearHom κ H' H'' K')
    (x : H) (y : H') (z : H'') :
    Coalgebra.counit (R := κ) (μ₂.toCoalgHom (μ₁.toCoalgHom (x ⊗ₜ[κ] y) ⊗ₜ[κ] z)) =
      Coalgebra.counit (R := κ) (μ₃.toCoalgHom (x ⊗ₜ[κ] μ₄.toCoalgHom (y ⊗ₜ[κ] z))) := by
  rw [counit_bilinearHom_apply, TensorProduct.counit_tmul, counit_bilinearHom_apply,
    TensorProduct.counit_tmul, counit_bilinearHom_apply, TensorProduct.counit_tmul,
    counit_bilinearHom_apply, TensorProduct.counit_tmul]
  simp only [smul_eq_mul, mul_assoc, mul_comm, mul_left_comm]

/-- At `n = 0` the associator of `S` is the reassociation on universal elements. -/
theorem sZero_associator : SAssociatorIsAssoc κ p 0 (sZeroMonoidal κ p) (sZeroHomEquiv κ p) :=
  fun H H' H'' x y z =>
    eq_of_counit_eq κ p (((sZero κ p).obj H).obj (((sZero κ p).obj H').obj H'')).property
      ((counit_connectedHom_apply κ p
        ((((sZeroMonoidal κ p).associator.hom.app H).app H').app H'') _).trans
      (counit_bilinearHom_assoc κ _ _ _ _ x y z))

/-- The constant tensor `box(H, H') = κ` on `Hopf_{κ,0}`. -/
abbrev boxZero : HopfTorsionCat κ p 0 ⥤ HopfTorsionCat κ p 0 ⥤ HopfTorsionCat κ p 0 :=
  (Functor.const _).obj ((Functor.const _).obj (trivHopfTorsion κ p))

/-- Symmetric monoidal data on `box` at `n = 0`, with unit `κ` (all isomorphisms unique). -/
def boxZeroMonoidal : UnitalSymmetricMonoidal (boxZero κ p) where
  associator := ((((allZero_hopfTorsion κ p).functor _).functor _).functor _).iso _ _
  braiding := (((allZero_hopfTorsion κ p).functor _).functor _).iso _ _
  pentagon _ _ _ _ := (allZero_hopfTorsion κ p).hom_ext _ _
  hexagon _ _ _ := (allZero_hopfTorsion κ p).hom_ext _ _
  symmetry _ _ := (allZero_hopfTorsion κ p).hom_ext _ _
  unit := trivHopfTorsion κ p
  leftUnitor := ((allZero_hopfTorsion κ p).functor _).iso _ _
  rightUnitor := ((allZero_hopfTorsion κ p).functor _).iso _ _
  triangle _ _ := (allZero_hopfTorsion κ p).hom_ext _ _

/-- Maps out of `box(H, H')` at `n = 0` are the (unique) bilinear maps. -/
@[irreducible] def boxZeroHomEquiv (H H' K : HopfTorsionCat κ p 0) :
    (((boxZero κ p).obj H).obj H' ⟶ K) ≃
      Bialgebra.BilinearHom κ H.obj.obj.obj H'.obj.obj.obj K.obj.obj.obj :=
  letI : Unique (((boxZero κ p).obj H).obj H' ⟶ K) :=
    ⟨⟨(allZero_hopfTorsion κ p).hom _ _⟩, fun _ => (allZero_hopfTorsion κ p).hom_ext _ _⟩
  letI := bilinearHomUnique κ p (H := H.obj.obj.obj) (H' := H'.obj.obj.obj) K.property
  Equiv.ofUnique _ _

/-- (a) degenerate instance of `TorsionInclusionExtension`: `n = 0`, where `Hopf^c_{κ,0}` and
`Hopf_{κ,0}` are categories of zero objects (every object is `κ` up to unique isomorphism), `θ`
is constant at `κ`, `S` and `box` are constant at `κ`, and the unit `κ[ℤ/p⁰] = κ`. -/
def thetaZero : TorsionInclusionExtension κ p 0 (allZero_connectedHopfTorsion κ p).abTensoring
    (sZero κ p) (sZero_hypotheses κ p) (sZeroMonoidal κ p) (boxZero κ p)
    (boxZeroMonoidal κ p) where
  functor := (Functor.const _).obj (trivHopfTorsion κ p)
  extendIso := ((allZero_hopfTorsion κ p).functor _).iso _ _
  tensorIso := (((allZero_hopfTorsion κ p).functor _).functor _).iso _ _
  preservesColimits := (allZero_hopfTorsion κ p).preservesColimits _
  sHomEquiv := sZeroHomEquiv κ p
  sHomEquiv_comp {_ _ _ K'} _ _ := bilinearHom_eq κ p K'.property _ _
  sHomEquiv_precomp {_ _ _ _ K} _ _ _ := bilinearHom_eq κ p K.property _ _
  boxHomEquiv := boxZeroHomEquiv κ p
  boxHomEquiv_comp {_ _ _ K'} _ _ := bilinearHom_eq κ p K'.property _ _
  boxHomEquiv_precomp {_ _ _ _ K} _ _ _ := bilinearHom_eq κ p K.property _ _
  sBraiding := sZero_braiding κ p
  sAssociator := sZero_associator κ p
  unitEquiv := trivBialgEquiv κ p
  boxBraiding _ _ x y := eq_of_counit_eq κ p (trivHopfTorsion κ p).property (by
    simp only [CoalgHomClass.counit_comp_apply, TensorProduct.counit_tmul, smul_eq_mul, mul_comm])
  boxAssociator _ _ _ x y z := eq_of_counit_eq κ p (trivHopfTorsion κ p).property (by
    erw [CoalgHomClass.counit_comp_apply, CoalgHomClass.counit_comp_apply]
    simp only [CoalgHomClass.counit_comp_apply, TensorProduct.counit_tmul, smul_eq_mul,
      mul_assoc, mul_comm, mul_left_comm])
  boxUnitEquiv := trivBialgEquiv κ p
  boxLeftUnitor H x := eq_of_counit_eq κ p H.property (by
    simp only [CoalgHomClass.counit_comp_apply, TensorProduct.counit_tmul, smul_eq_mul,
      MonoidAlgebra.counit_single, CommSemiring.counit_apply, mul_one, one_mul])
  boxRightUnitor _ := (allZero_hopfTorsion κ p).hom_ext _ _
  isSymmetricMonoidal :=
    ⟨fun _ _ _ => (allZero_hopfTorsion κ p).hom_ext _ _,
      fun _ _ => (allZero_hopfTorsion κ p).hom_ext _ _,
      ⟨(allZero_hopfTorsion κ p).iso _ _, fun _ => (allZero_hopfTorsion κ p).hom_ext _ _,
        fun _ => (allZero_hopfTorsion κ p).hom_ext _ _⟩⟩

/-- Catalogue: ht-con-monoidal-extension-of-the-inclusion-of-connected-torsion-hop. -/
theorem theta_zero_nonempty : Nonempty (TorsionInclusionExtension κ p 0
    (allZero_connectedHopfTorsion κ p).abTensoring (sZero κ p) (sZero_hypotheses κ p)
    (sZeroMonoidal κ p) (boxZero κ p) (boxZeroMonoidal κ p)) :=
  ⟨thetaZero κ p⟩

section DieudonneZero

variable [Fact p.Prime] [CharP κ p] [PerfectRing κ p]

/-- Symmetric monoidal data on `⊗~` at `n = 0`: braiding `braidingIsoModP`, unit `W(κ)/p⁰`. -/
def tensorModPZero : UnitalSymmetricMonoidal (DieudonneRing.tensorFunctorModP p κ 0) where
  associator := ((((allZero_lModModP_zero κ p).functor _).functor _).functor _).iso _ _
  braiding := DieudonneRing.braidingIsoModP p κ 0
  pentagon _ _ _ _ := (allZero_lModModP_zero κ p).hom_ext _ _
  hexagon _ _ _ := (allZero_lModModP_zero κ p).hom_ext _ _
  symmetry _ _ := (allZero_lModModP_zero κ p).hom_ext _ _
  unit := DieudonneRing.unitModP p κ 0
  leftUnitor := ((allZero_lModModP_zero κ p).functor _).iso _ _
  rightUnitor := ((allZero_lModModP_zero κ p).functor _).iso _ _
  triangle _ _ := (allZero_lModModP_zero κ p).hom_ext _ _

omit [PerfectRing κ p] in
/-- Every element of an object of `LMod_{D_κ/p⁰}` is zero. -/
theorem lModModP_zero_eq_zero (Y : DieudonneRing.LModModP p κ 0) (y : Y.obj) : y = 0 := by
  simpa only [pow_zero, one_smul] using Y.property y

/-- (a) degenerate instance of `DieudonneTorsionExtension`: `n = 0`, where `Hopf^c_{κ,0}` and
`LMod_{D_κ/p⁰}` are categories of zero objects, `DM` is constant at `0` (the Dieudonné module of
a `1`-torsion Hopf algebra is zero), and `tensorM` is `⊗~` with unit `W(κ)/p⁰ = 0`. -/
def thetaPrimeZero : DieudonneRing.DieudonneTorsionExtension p κ 0
    (allZero_connectedHopfTorsion κ p).abTensoring (sZero κ p) (sZero_hypotheses κ p)
    (sZeroMonoidal κ p) (tensorModPZero κ p) where
  sHomEquiv := sZeroHomEquiv κ p
  sHomEquiv_comp {_ _ _ K'} _ _ := bilinearHom_eq κ p K'.property _ _
  sHomEquiv_precomp {_ _ _ _ K} _ _ _ := bilinearHom_eq κ p K.property _ _
  sBraiding := sZero_braiding κ p
  sAssociator := sZero_associator κ p
  dm := (Functor.const _).obj (zeroModP κ p)
  dmEquiv H := punitAddEquiv (dieudonneModule_subsingleton κ p H.property)
  dmEquiv_map {_ H'} _ _ :=
    @Subsingleton.elim _ (dieudonneModule_subsingleton κ p H'.property) _ _
  dmEquiv_V H _ := @Subsingleton.elim _ (dieudonneModule_subsingleton κ p H.property) _ _
  dmEquiv_F H _ := @Subsingleton.elim _ (dieudonneModule_subsingleton κ p H.property) _ _
  dmEquiv_ι H _ _ := @Subsingleton.elim _ (dieudonneModule_subsingleton κ p H.property) _ _
  ext :=
    { functor := (Functor.const _).obj (zeroModP κ p)
      extendIso := ((allZero_lModModP_zero κ p).functor _).iso _ _
      tensorIso := (((allZero_lModModP_zero κ p).functor _).functor _).iso _ _
      preservesColimits := (allZero_lModModP_zero κ p).preservesColimits _ }
  unitIso := (allZero_lModModP_zero κ p).iso _ _
  tensorBraiding := rfl
  tensorStandard :=
    ⟨fun _ _ _ _ _ _ => (lModModP_zero_eq_zero κ p _ _).trans (lModModP_zero_eq_zero κ p _ _).symm,
      rfl, fun M _ => (lModModP_zero_eq_zero κ p M _).trans (lModModP_zero_eq_zero κ p M _).symm,
      fun _ => (allZero_lModModP_zero κ p).hom_ext _ _⟩
  isSymmetricMonoidal :=
    ⟨fun _ _ _ => (allZero_lModModP_zero κ p).hom_ext _ _,
      fun _ _ => (allZero_lModModP_zero κ p).hom_ext _ _,
      ⟨(allZero_lModModP_zero κ p).iso _ _, fun _ => (allZero_lModModP_zero κ p).hom_ext _ _,
        fun _ => (allZero_lModModP_zero κ p).hom_ext _ _⟩⟩

/-- `θ'` is inhabited at `n = 0`.
Catalogue: ht-con-monoidal-extension-of-the-dieudonn-module-functor-on-torsion. -/
theorem thetaPrime_zero_nonempty : Nonempty (DieudonneRing.DieudonneTorsionExtension p κ 0
    (allZero_connectedHopfTorsion κ p).abTensoring (sZero κ p) (sZero_hypotheses κ p)
    (sZeroMonoidal κ p) (tensorModPZero κ p)) :=
  ⟨thetaPrimeZero κ p⟩

end DieudonneZero

end DegenerateExtensions

section DegenerateConcrete

/-- (a) `thetaZero` with every parameter concrete: `κ = 𝔽₂`, `p = 2`, `n = 0`.
Catalogue: ht-con-monoidal-extension-of-the-inclusion-of-connected-torsion-hop. -/
def thetaZeroF2 : TorsionInclusionExtension (ZMod 2) 2 0
    (allZero_connectedHopfTorsion (ZMod 2) 2).abTensoring (sZero (ZMod 2) 2)
    (sZero_hypotheses (ZMod 2) 2) (sZeroMonoidal (ZMod 2) 2) (boxZero (ZMod 2) 2)
    (boxZeroMonoidal (ZMod 2) 2) :=
  thetaZero (ZMod 2) 2

/-- (a) `thetaPrimeZero` with every parameter concrete: `κ = 𝔽₂`, `p = 2`, `n = 0`.
Catalogue: ht-con-monoidal-extension-of-the-dieudonn-module-functor-on-torsion. -/
def thetaPrimeZeroF2 : DieudonneRing.DieudonneTorsionExtension 2 (ZMod 2) 0
    (allZero_connectedHopfTorsion (ZMod 2) 2).abTensoring (sZero (ZMod 2) 2)
    (sZero_hypotheses (ZMod 2) 2) (sZeroMonoidal (ZMod 2) 2) (tensorModPZero (ZMod 2) 2) :=
  thetaPrimeZero (ZMod 2) 2

end DegenerateConcrete

end DieudonneTorsionSanity
