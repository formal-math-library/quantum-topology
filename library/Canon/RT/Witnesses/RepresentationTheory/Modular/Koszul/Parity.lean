import Canon.RepresentationTheory.Modular.Koszul.Parity
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.CategoryTheory.Action.Limits
import Mathlib.CategoryTheory.Action.Monoidal
import Mathlib.CategoryTheory.Bicategory.End
import Mathlib.CategoryTheory.Bicategory.SingleObj
import Mathlib.CategoryTheory.Idempotents.Karoubi
import Mathlib.CategoryTheory.Monoidal.Preadditive
import Mathlib.CategoryTheory.Preadditive.Mat
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

universe w v u

open CategoryTheory Limits Idempotents

namespace RT.Witnesses.RepresentationTheory.Modular.Koszul.Parity

section KaroubiMonoidal

open Bicategory

variable (M : Type u) [Category.{v} M] [MonoidalCategory M]

/-- The monoidal structure on `Karoubi M`: `(X, p) ⊗ (Y, q) = (X ⊗ Y, p ⊗ q)`, the endomorphism
monoidal category of the single object of the local Karoubi envelope of `M`. -/
noncomputable instance karoubiMonoidal : MonoidalCategory (Karoubi M) :=
  inferInstanceAs (MonoidalCategory
    (EndMonoidal (show LocalIdempotentCompletion (MonoidalSingleObj M) from MonoidalSingleObj.star M)))

variable [Preadditive M] [MonoidalPreadditive M]

theorem hcomp₂_add_right {f f' g g' : MonoidalSingleObj.star M ⟶ MonoidalSingleObj.star M}
    (η : f ⟶ f') (θ θ' : g ⟶ g') : hcomp₂ η (θ + θ') = hcomp₂ η θ + hcomp₂ η θ' := by
  simp only [hcomp₂]
  rw [show f' ◁ (θ + θ') = f' ◁ θ + f' ◁ θ' from
    MonoidalPreadditive.whiskerLeft_add (X := f') θ θ', Preadditive.comp_add]

theorem hcomp₂_add_left {f f' g g' : MonoidalSingleObj.star M ⟶ MonoidalSingleObj.star M}
    (η η' : f ⟶ f') (θ : g ⟶ g') : hcomp₂ (η + η') θ = hcomp₂ η θ + hcomp₂ η' θ := by
  simp only [hcomp₂]
  rw [show (η + η') ▷ g = η ▷ g + η' ▷ g from
    MonoidalPreadditive.add_whiskerRight (X := g) η η', Preadditive.add_comp]

/-- `⊗` on `Karoubi M` is additive in each variable. -/
instance karoubiMonoidalPreadditive : MonoidalPreadditive (Karoubi M) where
  whiskerLeft_zero := by
    intros; ext; exact (hcomp₂_zero (B := MonoidalSingleObj M) _)
  zero_whiskerRight := by
    intros; ext; exact (zero_hcomp₂ (B := MonoidalSingleObj M) _)
  whiskerLeft_add _ _ := by
    ext; exact hcomp₂_add_right M _ _ _
  add_whiskerRight _ _ := by
    ext; exact hcomp₂_add_left M _ _ _

/-- `⊗` on `Mat_ C` is additive in each variable. -/
instance matMonoidalPreadditive (C : Type u) [Category.{v} C] [Preadditive C] [MonoidalCategory C]
    [MonoidalPreadditive C] : MonoidalPreadditive (Mat_ C) where
  whiskerLeft_zero := by
    intros; ext x y; exact hcomp₂_zero (B := MonoidalSingleObj C) _
  zero_whiskerRight := by
    intros; ext x y; exact zero_hcomp₂ (B := MonoidalSingleObj C) _
  whiskerLeft_add _ _ := by
    ext x y; exact hcomp₂_add_right C _ _ _
  add_whiskerRight _ _ := by
    ext x y; exact hcomp₂_add_left C _ _ _

end KaroubiMonoidal

section Unfold

open MonoidalCategory

variable {M : Type u} [Category.{v} M] [MonoidalCategory M]

theorem karoubi_tensorObj_X (P Q : Karoubi M) : (P ⊗ Q).X = P.X ⊗ Q.X := rfl

theorem karoubi_tensorObj_p (P Q : Karoubi M) : (P ⊗ Q).p = P.p ⊗ₘ Q.p :=
  (MonoidalCategory.tensorHom_def _ _).symm

theorem karoubi_tensorUnit : 𝟙_ (Karoubi M) = (toKaroubi M).obj (𝟙_ M) := rfl

theorem karoubi_whiskerRight_f {P P' : Karoubi M} (φ : P ⟶ P') (Q : Karoubi M) :
    (φ ▷ Q).f = φ.f ⊗ₘ Q.p := (MonoidalCategory.tensorHom_def _ _).symm

theorem karoubi_whiskerLeft_f (P : Karoubi M) {Q Q' : Karoubi M} (ψ : Q ⟶ Q') :
    (P ◁ ψ).f = P.p ⊗ₘ ψ.f := (MonoidalCategory.tensorHom_def _ _).symm

theorem karoubi_associator_hom_f (P Q R : Karoubi M) :
    (α_ P Q R).hom.f = ((P.p ⊗ₘ Q.p) ⊗ₘ R.p) ≫ (α_ P.X Q.X R.X).hom := by
  rw [MonoidalCategory.tensorHom_def (P.p ⊗ₘ Q.p), MonoidalCategory.tensorHom_def P.p]; rfl

theorem karoubi_leftUnitor_hom_f (P : Karoubi M) : (λ_ P).hom.f = (λ_ P.X).hom ≫ P.p := rfl

theorem karoubi_rightUnitor_hom_f (P : Karoubi M) : (ρ_ P).hom.f = (ρ_ P.X).hom ≫ P.p := rfl

end Unfold

section ToKaroubi

open MonoidalCategory

variable (M : Type u) [Category.{v} M] [MonoidalCategory M]

/-- `[X] ⊗ [Y] ≅ [X ⊗ Y]` in `Karoubi M`. -/
noncomputable def toKaroubiTensorIso (X Y : M) :
    (toKaroubi M).obj X ⊗ (toKaroubi M).obj Y ≅ (toKaroubi M).obj (X ⊗ Y) where
  hom := ⟨𝟙 (X ⊗ Y), by
    rw [karoubi_tensorObj_p]; simp
    repeat' (first
      | erw [Category.id_comp] | erw [Category.comp_id] | erw [MonoidalCategory.id_tensorHom_id])⟩
  inv := ⟨𝟙 (X ⊗ Y), by
    rw [karoubi_tensorObj_p]; simp
    repeat' (first
      | erw [Category.id_comp] | erw [Category.comp_id] | erw [MonoidalCategory.id_tensorHom_id])⟩
  hom_inv_id := by
    ext1; simp [karoubi_tensorObj_p]
    repeat' (first
      | erw [Category.id_comp] | erw [Category.comp_id] | erw [MonoidalCategory.id_tensorHom_id])
  inv_hom_id := by
    ext1; simp
    repeat' (first
      | erw [Category.id_comp] | erw [Category.comp_id] | erw [MonoidalCategory.id_tensorHom_id])

/-- `toKaroubi M : M ⥤ Karoubi M` is monoidal. -/
noncomputable def toKaroubiCoreMonoidal : (toKaroubi M).CoreMonoidal where
  εIso := Iso.refl _
  μIso := toKaroubiTensorIso M
  μIso_hom_natural_left f X' := by
    ext1
    simp [toKaroubiTensorIso, karoubi_whiskerRight_f, MonoidalCategory.tensorHom_def]
    repeat' (first
      | erw [Category.id_comp] | erw [Category.comp_id] | erw [MonoidalCategory.id_tensorHom_id])
  μIso_hom_natural_right X' f := by
    ext1
    simp [toKaroubiTensorIso, karoubi_whiskerLeft_f, MonoidalCategory.tensorHom_def]
    repeat' (first
      | erw [Category.id_comp] | erw [Category.comp_id] | erw [MonoidalCategory.id_tensorHom_id])
  associativity X Y Z := by
    ext1
    simp [toKaroubiTensorIso, karoubi_whiskerLeft_f, karoubi_whiskerRight_f,
      karoubi_associator_hom_f]
    repeat' (first
      | erw [Category.id_comp] | erw [Category.comp_id] | erw [MonoidalCategory.id_tensorHom_id])
  left_unitality X := by
    ext1
    simp [toKaroubiTensorIso, karoubi_leftUnitor_hom_f, karoubi_tensorUnit]
    repeat' (first
      | erw [Category.id_comp] | erw [Category.comp_id] | erw [MonoidalCategory.id_tensorHom_id])
  right_unitality X := by
    ext1
    simp [toKaroubiTensorIso, karoubi_rightUnitor_hom_f, karoubi_tensorUnit]
    repeat' (first
      | erw [Category.id_comp] | erw [Category.comp_id] | erw [MonoidalCategory.id_tensorHom_id])

noncomputable instance : (toKaroubi M).Monoidal := (toKaroubiCoreMonoidal M).toMonoidal

end ToKaroubi

section Inclusion

open Bicategory MonoidalCategory

variable (C : Type u) [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  [MonoidalPreadditive C]

/-- `[X] ⊗ [Y] ≅ [X ⊗ Y]` in `Mat_ C`. -/
noncomputable def embTensorIso (X Y : C) :
    (Mat_.embedding C).obj X ⊗ (Mat_.embedding C).obj Y ≅ (Mat_.embedding C).obj (X ⊗ Y) where
  hom := fun _ _ => 𝟙 (X ⊗ Y)
  inv := fun _ _ => 𝟙 (X ⊗ Y)
  hom_inv_id := by
    ext x y; erw [Mat_.comp_apply]
    obtain rfl : x = y := Subsingleton.elim (α := PUnit × PUnit) x y
    simp only [Mat_.id_apply_self]
    let : Unique (Unit × Unit) := ⟨⟨((), ())⟩, fun _ => rfl⟩
    exact (Fintype.sum_unique (ι := Unit × Unit)
      (fun _ => 𝟙 (X ⊗ Y) ≫ 𝟙 (X ⊗ Y))).trans (Category.id_comp _)
  inv_hom_id := by
    ext x y; erw [Mat_.comp_apply]
    obtain rfl : x = y := Subsingleton.elim (α := PUnit) x y
    simp only [Mat_.id_apply_self]
    exact (Fintype.sum_unique (ι := Unit)
      (fun _ => 𝟙 (X ⊗ Y) ≫ 𝟙 (X ⊗ Y))).trans (Category.id_comp _)

/-- The entries of `φ ▷ G` in `Mat_ C`. -/
theorem mat_whiskerRight_apply {F F' : Mat_ C} (φ : F ⟶ F') (G : Mat_ C) (x y) :
    (φ ▷ G : Mat_.Hom _ _) x y = φ x.1 y.1 ▷ G.X x.2 ≫ F'.X y.1 ◁ (𝟙 G : Mat_.Hom G G) x.2 y.2 :=
  rfl

/-- The entries of `F ◁ ψ` in `Mat_ C`. -/
theorem mat_whiskerLeft_apply (F : Mat_ C) {G G' : Mat_ C} (ψ : G ⟶ G') (x y) :
    (F ◁ ψ : Mat_.Hom _ _) x y = (𝟙 F : Mat_.Hom F F) x.1 y.1 ▷ G.X x.2 ≫ F.X y.1 ◁ ψ x.2 y.2 :=
  rfl

theorem mat_associator_hom_apply (F G H : Mat_ C) (x y) :
    ((α_ F G H).hom : Mat_.Hom _ _) x y =
      (((𝟙 F : Mat_.Hom F F) x.1.1 y.1 ⊗ₘ (𝟙 G : Mat_.Hom G G) x.1.2 y.2.1) ⊗ₘ
        (𝟙 H : Mat_.Hom H H) x.2 y.2.2) ≫ (α_ (F.X y.1) (G.X y.2.1) (H.X y.2.2)).hom := by
  rw [MonoidalCategory.tensorHom_def (_ ⊗ₘ _), MonoidalCategory.tensorHom_def (𝟙 F x.1.1 y.1)]
  rfl

theorem mat_leftUnitor_hom_apply (G : Mat_ C) (x y) :
    ((λ_ G).hom : Mat_.Hom _ _) x y = (λ_ (G.X x.2)).hom ≫ (𝟙 G : Mat_.Hom G G) x.2 y := rfl

theorem mat_rightUnitor_hom_apply (F : Mat_ C) (x y) :
    ((ρ_ F).hom : Mat_.Hom _ _) x y = (ρ_ (F.X x.1)).hom ≫ (𝟙 F : Mat_.Hom F F) x.1 y := rfl

omit [MonoidalCategory C] [MonoidalPreadditive C] in
theorem sum_unit {A B : C} (f : Unit → (A ⟶ B)) : ∑ j, f j = f () := Fintype.sum_unique f

omit [MonoidalCategory C] [MonoidalPreadditive C] in
theorem sum_unit2 {A B : C} (f : Unit × Unit → (A ⟶ B)) : ∑ j, f j = f ((), ()) := by
  simp [Fintype.sum_prod_type]

omit [MonoidalCategory C] [MonoidalPreadditive C] in
theorem sum_unit3l {A B : C} (f : (Unit × Unit) × Unit → (A ⟶ B)) :
    ∑ j, f j = f (((), ()), ()) := by
  simp [Fintype.sum_prod_type]

omit [MonoidalCategory C] [MonoidalPreadditive C] in
theorem sum_unit3r {A B : C} (f : Unit × (Unit × Unit) → (A ⟶ B)) :
    ∑ j, f j = f ((), ((), ())) := by
  simp [Fintype.sum_prod_type]

theorem embTensorIso_hom_apply (X Y : C) (x y) : (embTensorIso C X Y).hom x y = 𝟙 (X ⊗ Y) := rfl

omit [MonoidalCategory C] [MonoidalPreadditive C] in
theorem emb_map_apply {X Y : C} (f : X ⟶ Y) (x y) : ((Mat_.embedding C).map f) x y = f := rfl

noncomputable def embCoreMonoidal : (Mat_.embedding C).CoreMonoidal where
  εIso := Iso.refl _
  μIso := embTensorIso C
  μIso_hom_natural_left f X' := by
    ext x y
    obtain ⟨⟨⟩, ⟨⟩⟩ := x; obtain ⟨⟩ := y
    repeat' (first
      | erw [Mat_.comp_apply] | erw [sum_unit3l] | erw [sum_unit3r] | erw [sum_unit2]
      | erw [sum_unit] | erw [embTensorIso_hom_apply] | erw [emb_map_apply] | erw [Iso.refl_hom]
      | erw [mat_whiskerRight_apply] | erw [mat_whiskerLeft_apply]
      | erw [mat_associator_hom_apply]
      | erw [mat_leftUnitor_hom_apply] | erw [mat_rightUnitor_hom_apply])
    repeat' (first
      | erw [Category.id_comp] | erw [Category.comp_id] | erw [MonoidalCategory.id_tensorHom_id]
      | erw [MonoidalCategory.whiskerLeft_id] | erw [MonoidalCategory.id_whiskerRight]
      | erw [Mat_.id_apply_self])
    rfl
  μIso_hom_natural_right X' f := by
    ext x y
    obtain ⟨⟨⟩, ⟨⟩⟩ := x; obtain ⟨⟩ := y
    repeat' (first
      | erw [Mat_.comp_apply] | erw [sum_unit3l] | erw [sum_unit3r] | erw [sum_unit2]
      | erw [sum_unit] | erw [embTensorIso_hom_apply] | erw [emb_map_apply] | erw [Iso.refl_hom]
      | erw [mat_whiskerRight_apply] | erw [mat_whiskerLeft_apply]
      | erw [mat_associator_hom_apply]
      | erw [mat_leftUnitor_hom_apply] | erw [mat_rightUnitor_hom_apply])
    repeat' (first
      | erw [Category.id_comp] | erw [Category.comp_id] | erw [MonoidalCategory.id_tensorHom_id]
      | erw [MonoidalCategory.whiskerLeft_id] | erw [MonoidalCategory.id_whiskerRight]
      | erw [Mat_.id_apply_self])
    rfl
  associativity X Y Z := by
    ext x y
    obtain ⟨⟨⟨⟩, ⟨⟩⟩, ⟨⟩⟩ := x; obtain ⟨⟩ := y
    repeat' (first
      | erw [Mat_.comp_apply] | erw [sum_unit3l] | erw [sum_unit3r] | erw [sum_unit2]
      | erw [sum_unit] | erw [embTensorIso_hom_apply] | erw [emb_map_apply] | erw [Iso.refl_hom]
      | erw [mat_whiskerRight_apply] | erw [mat_whiskerLeft_apply]
      | erw [mat_associator_hom_apply]
      | erw [mat_leftUnitor_hom_apply] | erw [mat_rightUnitor_hom_apply])
    repeat' (first
      | erw [Category.id_comp] | erw [Category.comp_id] | erw [MonoidalCategory.id_tensorHom_id]
      | erw [MonoidalCategory.whiskerLeft_id] | erw [MonoidalCategory.id_whiskerRight]
      | erw [Mat_.id_apply_self])
    rfl
  left_unitality X := by
    ext x y
    obtain ⟨⟨⟩, ⟨⟩⟩ := x; obtain ⟨⟩ := y
    repeat' (first
      | erw [Mat_.comp_apply] | erw [sum_unit3l] | erw [sum_unit3r] | erw [sum_unit2]
      | erw [sum_unit] | erw [embTensorIso_hom_apply] | erw [emb_map_apply] | erw [Iso.refl_hom]
      | erw [mat_whiskerRight_apply] | erw [mat_whiskerLeft_apply]
      | erw [mat_associator_hom_apply]
      | erw [mat_leftUnitor_hom_apply] | erw [mat_rightUnitor_hom_apply])
    repeat' (first
      | erw [Category.id_comp] | erw [Category.comp_id] | erw [MonoidalCategory.id_tensorHom_id]
      | erw [MonoidalCategory.whiskerLeft_id] | erw [MonoidalCategory.id_whiskerRight]
      | erw [Mat_.id_apply_self])
    rfl
  right_unitality X := by
    ext x y
    obtain ⟨⟨⟩, ⟨⟩⟩ := x; obtain ⟨⟩ := y
    repeat' (first
      | erw [Mat_.comp_apply] | erw [sum_unit3l] | erw [sum_unit3r] | erw [sum_unit2]
      | erw [sum_unit] | erw [embTensorIso_hom_apply] | erw [emb_map_apply] | erw [Iso.refl_hom]
      | erw [mat_whiskerRight_apply] | erw [mat_whiskerLeft_apply]
      | erw [mat_associator_hom_apply]
      | erw [mat_leftUnitor_hom_apply] | erw [mat_rightUnitor_hom_apply])
    repeat' (first
      | erw [Category.id_comp] | erw [Category.comp_id] | erw [MonoidalCategory.id_tensorHom_id]
      | erw [MonoidalCategory.whiskerLeft_id] | erw [MonoidalCategory.id_whiskerRight]
      | erw [Mat_.id_apply_self])
    rfl

noncomputable instance : (Mat_.embedding C).Monoidal := (embCoreMonoidal C).toMonoidal

end Inclusion

open MonoidalCategory

/-- Weight representations of the torus `𝔾_m(ℚ) = ℚˣ` over `ℚ`. -/
abbrev TorusRep : Type 1 := Action (ModuleCat.{0} ℚ) ℚˣ

/-- The weight-`n` character `z ↦ zⁿ` of `ℚˣ`, on the line `ℚ`. -/
noncomputable def chi (n : ℤ) : TorusRep where
  V := 𝟙_ (ModuleCat.{0} ℚ)
  ρ :=
    { toFun := fun z => ((z : ℚ) ^ n) • 𝟙 _
      map_one' := by simp
      map_mul' := fun a b => by
        rw [End.mul_def, Linear.smul_comp, Linear.comp_smul, Category.id_comp, smul_smul,
          Units.val_mul, mul_zpow, mul_comm] }

theorem smul_id_tensor_smul_id (a b : ℚ) :
    (a • 𝟙 (𝟙_ (ModuleCat.{0} ℚ))) ⊗ₘ (b • 𝟙 (𝟙_ (ModuleCat.{0} ℚ))) =
      (a * b) • 𝟙 (𝟙_ (ModuleCat.{0} ℚ) ⊗ 𝟙_ (ModuleCat.{0} ℚ)) := by
  rw [MonoidalCategory.tensorHom_def, MonoidalLinear.smul_whiskerRight,
    MonoidalLinear.whiskerLeft_smul,
    Linear.smul_comp, Linear.comp_smul, smul_smul, id_whiskerRight, whiskerLeft_id,
    Category.id_comp, mul_comm]

theorem chi_ρ (n : ℤ) (z : ℚˣ) :
    (chi n).ρ z = ((z : ℚ) ^ n) • 𝟙 (𝟙_ (ModuleCat.{0} ℚ)) := rfl

theorem chi_V (n : ℤ) : (chi n).V = 𝟙_ (ModuleCat.{0} ℚ) := rfl

/-- `χ_a ⊗ χ_b ≅ χ_{a+b}`. -/
noncomputable def chiMu (a b : ℤ) : chi a ⊗ chi b ≅ chi (a + b) :=
  Action.mkIso (λ_ (𝟙_ (ModuleCat.{0} ℚ))) fun z => by
    have h : (((z : ℚ) ^ a • 𝟙 (𝟙_ (ModuleCat.{0} ℚ))) ⊗ₘ ((z : ℚ) ^ b • 𝟙 (𝟙_ _))) ≫
        (λ_ (𝟙_ (ModuleCat.{0} ℚ))).hom = (λ_ _).hom ≫ ((z : ℚ) ^ (a + b) • 𝟙 (𝟙_ _)) := by
      rw [smul_id_tensor_smul_id, Linear.smul_comp, Linear.comp_smul, Category.id_comp,
        Category.comp_id, zpow_add₀ (Units.ne_zero z)]
    exact h

/-- `𝟙 ≅ χ_0`. -/
noncomputable def chiEps : 𝟙_ TorusRep ≅ chi 0 :=
  Action.mkIso (Iso.refl _) fun z => by
    rw [Action.tensorUnit_ρ, chi_ρ, zpow_zero, one_smul]
    rfl

/-- The characters as a functor on `Discrete ℤ`. -/
@[simps]
noncomputable def chiFunctor : Discrete ℤ ⥤ TorusRep where
  obj n := chi n.as
  map {m n} f :=
    { hom := 𝟙 _
      comm := fun z => by
        rcases m with ⟨m⟩; rcases n with ⟨n⟩
        obtain rfl : m = n := Discrete.eq_of_hom f
        rfl }

section Coherence

theorem unit_natural_left :
    𝟙 (𝟙_ (ModuleCat.{0} ℚ)) ▷ (𝟙_ (ModuleCat.{0} ℚ)) ≫ (λ_ (𝟙_ (ModuleCat.{0} ℚ))).hom =
      (λ_ (𝟙_ (ModuleCat.{0} ℚ))).hom ≫ 𝟙 (𝟙_ (ModuleCat.{0} ℚ)) := by
  simp

theorem unit_natural_right :
    (𝟙_ (ModuleCat.{0} ℚ)) ◁ 𝟙 (𝟙_ (ModuleCat.{0} ℚ)) ≫ (λ_ (𝟙_ (ModuleCat.{0} ℚ))).hom =
      (λ_ (𝟙_ (ModuleCat.{0} ℚ))).hom ≫ 𝟙 (𝟙_ (ModuleCat.{0} ℚ)) := by
  simp

theorem unit_assoc :
    (λ_ (𝟙_ (ModuleCat.{0} ℚ))).hom ▷ (𝟙_ (ModuleCat.{0} ℚ)) ≫ (λ_ (𝟙_ (ModuleCat.{0} ℚ))).hom ≫
        𝟙 (𝟙_ (ModuleCat.{0} ℚ)) =
      (α_ (𝟙_ (ModuleCat.{0} ℚ)) (𝟙_ (ModuleCat.{0} ℚ)) (𝟙_ (ModuleCat.{0} ℚ))).hom ≫
        (𝟙_ (ModuleCat.{0} ℚ)) ◁ (λ_ (𝟙_ (ModuleCat.{0} ℚ))).hom ≫
          (λ_ (𝟙_ (ModuleCat.{0} ℚ))).hom := by
  monoidal_coherence

theorem unit_left :
    (λ_ (𝟙_ (ModuleCat.{0} ℚ))).hom =
      𝟙 (𝟙_ (ModuleCat.{0} ℚ)) ▷ (𝟙_ (ModuleCat.{0} ℚ)) ≫ (λ_ (𝟙_ (ModuleCat.{0} ℚ))).hom ≫
        𝟙 (𝟙_ (ModuleCat.{0} ℚ)) := by
  simp

theorem unit_right :
    (ρ_ (𝟙_ (ModuleCat.{0} ℚ))).hom =
      (𝟙_ (ModuleCat.{0} ℚ)) ◁ 𝟙 (𝟙_ (ModuleCat.{0} ℚ)) ≫ (λ_ (𝟙_ (ModuleCat.{0} ℚ))).hom ≫
        𝟙 (𝟙_ (ModuleCat.{0} ℚ)) := by
  simp [unitors_equal]

end Coherence

/-- `n ↦ χ_n` is monoidal. -/
noncomputable def chiCoreMonoidal : chiFunctor.CoreMonoidal where
  εIso := chiEps
  μIso m n := chiMu m.as n.as
  μIso_hom_natural_left _ _ := by ext1; exact unit_natural_left
  μIso_hom_natural_right _ _ := by ext1; exact unit_natural_right
  associativity _ _ _ := by
    ext1; simp only [Action.comp_hom, Action.whiskerRight_hom, Action.whiskerLeft_hom,
      Action.associator_hom_hom, Action.leftUnitor_hom_hom, Action.rightUnitor_hom_hom,
      chiFunctor_map_hom]; exact unit_assoc
  left_unitality _ := by
    ext1; simp only [Action.comp_hom, Action.whiskerRight_hom, Action.whiskerLeft_hom,
      Action.associator_hom_hom, Action.leftUnitor_hom_hom, Action.rightUnitor_hom_hom,
      chiFunctor_map_hom]; exact unit_left
  right_unitality _ := by
    ext1; simp only [Action.comp_hom, Action.whiskerRight_hom, Action.whiskerLeft_hom,
      Action.associator_hom_hom, Action.leftUnitor_hom_hom, Action.rightUnitor_hom_hom,
      chiFunctor_map_hom]; exact unit_right

noncomputable instance : chiFunctor.Monoidal := chiCoreMonoidal.toMonoidal

/-- The shift `X[n] = X ⊗ χ_n`. -/
noncomputable instance : HasShift TorusRep ℤ :=
  ⟨chiFunctor ⋙ tensoringRight TorusRep, inferInstance⟩

/-- `E_s = H^•(ℙ¹)[1] = χ_1 ⊕ χ_{-1}`. -/
noncomputable def bsE : TorusRep := chi 1 ⊞ chi (-1)

/-- The Bott–Samelson datum of a Kac–Moody group with two simple reflections (affine `SL₂`, or
`SL₃`), in its graded (hypercohomology) shadow: `D` = weight representations of `ℚˣ`,
`[n] = - ⊗ χ_n`, `E_s = H^•(ℙ¹)[1] = χ_1 ⊕ χ_{-1}`; `X[n] ⋆ Y ≅ (X ⋆ Y)[n]` by the symmetry,
`X ⋆ Y[n] ≅ (X ⋆ Y)[n]` by the associator, and `E_s ⋆ E_s ≅ E_s[1] ⊕ E_s[-1]` by distributivity.
See more: Achar–Makisumi–Riche–Williamson, *Koszul duality for Kac–Moody groups and characters of
  tilting modules*, §2.2 (the objects `E_s = k_{P_s/B}[1]`, `H^•(P_s/B) = H^•(ℙ¹)`).
Catalogue: rt-con-bott-samelson-sheaf-complex. -/
noncomputable def bsDatum : BottSamelsonDatum (Fin 2) TorusRep ℚ where
  E _ := bsE
  shiftTensorIso n X Y := α_ X (chi n) Y ≪≫ whiskerLeftIso X (β_ (chi n) Y) ≪≫ (α_ X Y (chi n)).symm
  tensorShiftIso n X Y := (α_ X Y (chi n)).symm
  selfConvolutionIso _ :=
    have := preservesBinaryBiproducts_of_preservesBiproducts (tensorLeft bsE)
    (tensorLeft bsE).mapBiprod (chi 1) (chi (-1))

/-- `ForFM_RE∨` for `bsDatum`: `ParityBS` acts on `A = D` by `F ⋆ -` (unital by `λ`, associative
by `α`), and `For` is the inclusion `ParityBS ⥤ D`, so `For(F ⋆ G) = F ⋆ For(G)`.
See more: Achar–Makisumi–Riche–Williamson, *Koszul duality for Kac–Moody groups and characters of
  tilting modules*, §5.1.
Catalogue: rt-con-flag-variety-parity-complexes-mixed-derived-category-g-forge. -/
noncomputable def bsForget : bsDatum.ForgetToMixed TorusRep where
  act := bsDatum.parityBS.ι ⋙ tensoringLeft TorusRep
  act_additive F := inferInstanceAs (tensorLeft F.obj).Additive
  actUnitIso := NatIso.ofComponents (fun X => λ_ X) (by intros; simp)
  actTensorIso F G := NatIso.ofComponents (fun X => α_ F.obj G.obj X) (by intros; simp)
  forget := bsDatum.parityBS.ι
  forgetTensorIso := NatIso.ofComponents
    (fun F => NatIso.ofComponents (fun _ => Iso.refl _) (by intros; simp)) (by intros; ext; simp)

/-- `(Parity(B\G/B,ℚ), ⋆)` for `bsDatum`: the canonical monoidal structure on
`Karoubi (Mat_ ParityBS)` (`⋆` extended to formal sums entrywise and to summands by `p ⊗ q`),
additive in each variable, with the inclusion of `ParityBS` monoidal.
See more: Achar–Makisumi–Riche–Williamson, *Koszul duality for Kac–Moody groups and characters of
  tilting modules*, §1.4.
Catalogue: rt-con-monoidal-category-b-equivariant-parity-complexes. -/
noncomputable def bsConvolution : bsDatum.ParityConvolution where
  monoidal := karoubiMonoidal _
  monoidalPreadditive := karoubiMonoidalPreadditive _
  inclusionMonoidal := inferInstance

end RT.Witnesses.RepresentationTheory.Modular.Koszul.Parity
