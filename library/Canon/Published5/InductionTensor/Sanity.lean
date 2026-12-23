/-
Tests of the canonical map from the tensor product of two induced objects.
-/
import Canon.Lemmas.Published5.InductionAdjunction
import Canon.Lemmas.Published5.InductionMonoidal
import Canon.Lemmas.TensorCat.Equivariantization
import Canon.Published5.InductionTensor
import Canon.TensorCat.GroupAction.Examples
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.Algebra.GroupWithZero.Units.Fintype

/-!
# Tests of the canonical map `Ind X ⊗ Ind Y ⟶ Ind (X ⊗ Y)`

* The map is zero on `T_g X ⊗ T_h Y` for different `g` and `h`, and on `T_g X ⊗ T_g Y` it is the
  inclusion of `T_g (X ⊗ Y)`.
* These maps make the induction functor lax monoidal, and they are the only ones that the
  projections `Ind X ⟶ X` turn into the identities of `X ⊗ Y`.
* They are not all invertible when the group is not trivial.
* For the trivial action of the group with two elements on the rational vector spaces, the map takes
  two families of vectors to the family of their tensor products.
-/

noncomputable section

namespace Published5

open CategoryTheory MonoidalCategory Limits TensorCat
open Functor.LaxMonoidal Functor.Monoidal

universe w v u

section General

variable {G : Type w} [Group G] [Finite G] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [Preadditive C] [HasFiniteBiproducts C] {T : GroupAction G C} [∀ g, (T.F g).Additive]

/-- On `T_g X ⊗ T_g Y` the canonical map is the isomorphism with the summand `T_g (X ⊗ Y)`. -/
theorem ι_inductionTensor_self [MonoidalPreadditive C] (X Y : C) (g : G) :
    (biproduct.ι (fun g => (T.F g).obj X) g ⊗ₘ biproduct.ι (fun g => (T.F g).obj Y) g) ≫
        (inductionTensor T X Y).1 =
      μ (T.F g) X Y ≫ biproduct.ι (fun g => (T.F g).obj (X ⊗ Y)) g :=
  biproduct.hom_ext _ _ fun a => by
    rw [Category.assoc, inductionTensor_π, tensorHom_comp_tensorHom_assoc, Category.assoc]
    obtain rfl | ha := eq_or_ne g a
    · simp
    · simp [biproduct.ι_π_ne _ ha]

/-- The canonical map is zero on `T_g X ⊗ T_h Y` for different `g` and `h`. -/
theorem ι_inductionTensor_of_ne [MonoidalPreadditive C] (X Y : C) {g h : G} (hg : g ≠ h) :
    (biproduct.ι (fun g => (T.F g).obj X) g ⊗ₘ biproduct.ι (fun g => (T.F g).obj Y) h) ≫
      (inductionTensor T X Y).1 = 0 :=
  biproduct.hom_ext _ _ fun a => by
    rw [Category.assoc, inductionTensor_π, tensorHom_comp_tensorHom_assoc]
    obtain rfl | ha := eq_or_ne g a
    · simp [biproduct.ι_π_ne _ hg.symm]
    · simp [biproduct.ι_π_ne _ ha]

/-- The canonical maps make the induction functor lax monoidal. -/
theorem exists_laxMonoidal_induction :
    ∃ s : (induction T).LaxMonoidal, ∀ X Y, s.μ X Y = inductionTensor T X Y :=
  ⟨laxMonoidalInduction T, fun _ _ => rfl⟩

/-- The canonical map is the only one that is compatible with the projections from the induced
objects to `X`, `Y` and `X ⊗ Y`, which are the counit of an adjunction. -/
theorem exists_adjunction_eq_inductionTensor_iff :
    ∃ a : Equivariant.forget T ⊣ induction T,
      ∀ (X Y : C) (f : (induction T).obj X ⊗ (induction T).obj Y ⟶ (induction T).obj (X ⊗ Y)),
        f = inductionTensor T X Y ↔
          (Equivariant.forget T).map f ≫ a.counit.app (X ⊗ Y) =
            (a.counit.app X ⊗ₘ a.counit.app Y) := by
  refine ⟨forgetAdjInduction, fun X Y f => ?_⟩
  have h1 : (Equivariant.forget T).map (inductionTensor T X Y) ≫
      (forgetAdjInduction (T := T)).counit.app (X ⊗ Y) =
        ((forgetAdjInduction (T := T)).counit.app X ⊗ₘ forgetAdjInduction.counit.app Y) := by
    have h2 := NatTrans.IsMonoidal.tensor (τ := T.unitIso.hom) X Y
    change (inductionTensor T X Y).1 ≫ 𝟙 _ ≫ inductionCounit (X ⊗ Y) =
      ((𝟙 _ ≫ inductionCounit X) ⊗ₘ (𝟙 _ ≫ inductionCounit Y))
    rw [Category.id_comp, Category.id_comp, Category.id_comp, inductionCounit,
      inductionTensor_π_assoc, h2, tensorHom_comp_tensorHom_assoc]
    exact Category.comp_id _
  rw [← h1]
  exact ⟨fun hf => hf ▸ rfl, fun hf => (forgetAdjInduction.homEquiv _ _).symm.injective
    ((forgetAdjInduction.homEquiv_counit _ _ _).trans
      (hf.trans (forgetAdjInduction.homEquiv_counit _ _ _).symm))⟩

/-- When the group has more than one element and the unit object is not zero, the map
`Ind 𝟙 ⊗ Ind 𝟙 ⟶ Ind (𝟙 ⊗ 𝟙)` is not an isomorphism. -/
theorem not_isIso_inductionTensor [MonoidalPreadditive C] [Nontrivial G] (hC : ¬ IsZero (𝟙_ C)) :
    ¬ IsIso (inductionTensor T (𝟙_ C) (𝟙_ C)) := fun h => by
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  have h1 := ι_inductionTensor_of_ne (T := T) (𝟙_ C) (𝟙_ C) hg
  have h2 : IsIso (inductionTensor T (𝟙_ C) (𝟙_ C)).1 := inferInstanceAs
    (IsIso ((Equivariant.forget T).map (inductionTensor T (𝟙_ C) (𝟙_ C))))
  rw [← zero_comp, cancel_mono] at h1
  refine hC (IsZero.of_iso ((IsZero.iff_id_eq_zero _).2 ?_)
    ((λ_ (𝟙_ C)).symm ≪≫ (εIso (T.F g) ⊗ᵢ εIso (T.F 1))))
  have h4 : (biproduct.ι (fun g => (T.F g).obj (𝟙_ C)) g ⊗ₘ
      biproduct.ι (fun g => (T.F g).obj (𝟙_ C)) 1) ≫
        (biproduct.π (fun g => (T.F g).obj (𝟙_ C)) g ⊗ₘ
          biproduct.π (fun g => (T.F g).obj (𝟙_ C)) 1) = 𝟙 _ := by
    simp
  rw [← h4, h1, zero_comp]

end General

section Example

open scoped TensorProduct in
/-- For the trivial action of the group with two elements on the rational vector spaces, the map
takes two families of vectors to the family of their tensor products. -/
theorem inductionTensor_trivial (V W : ModuleCat.{0} ℚ) (g : ℤˣ)
    (x : ((induction (GroupAction.trivial ℤˣ (ModuleCat.{0} ℚ))).obj V).obj)
    (y : ((induction (GroupAction.trivial ℤˣ (ModuleCat.{0} ℚ))).obj W).obj) :
    biproduct.π (fun _ : ℤˣ => V ⊗ W) g
        ((inductionTensor (GroupAction.trivial ℤˣ (ModuleCat.{0} ℚ)) V W).1 (x ⊗ₜ[ℚ] y)) =
      biproduct.π (fun _ : ℤˣ => V) g x ⊗ₜ[ℚ] biproduct.π (fun _ : ℤˣ => W) g y := by
  have h := inductionTensor_π (GroupAction.trivial ℤˣ (ModuleCat.{0} ℚ)) V W g
  exact congrArg (fun f => f.hom (x ⊗ₜ[ℚ] y)) h

end Example

end Published5

end
