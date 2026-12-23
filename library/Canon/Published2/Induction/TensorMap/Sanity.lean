/-
Tests for the product of induced objects.
-/
import Canon.Lemmas.Links2.Induction.Tensor
import Canon.Published2.Induction.TensorMap
import Canon.TensorCat.GroupAction.Examples
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.CategoryTheory.Monoidal.Preadditive

/-!
# Tests for `Published2.Induction.TensorMap`

* `ι_tensor_ι_tensorMap_self`, `ι_tensor_ι_tensorMap_ne`: the product of two summands of the same
  group element is the summand of the tensor product, and the product of summands of different group
  elements is zero.
* `map_tensorMap_eq`, `toEquivariant_μ`: the product is equivariant for the action of the group that
  permutes the summands. It is the structure map of a lax monoidal functor to the equivariantization.
* `forall_isIso_tensorMap_iff`: the product is an isomorphism for all objects only if the group is
  trivial. So induction is no monoidal functor for other groups.
* `tensorMap_apply`: for modules the product is the pointwise product of functions on the group.
-/

namespace Published2.InductionTensorMapSanity

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat Induction
open Functor.LaxMonoidal (μ)
open Functor.OplaxMonoidal (δ)
open scoped TensorProduct

universe w v u

section Action

variable {G : Type w} [Group G] [Finite G] {C : Type u} [Category.{v} C] [Preadditive C]
  [MonoidalCategory C] [HasFiniteBiproducts C] (T : GroupAction G C) (X Y : C)

/-- The components of the product. -/
theorem ι_tensor_ι_tensorMap (g h k : G) :
    (biproduct.ι (fun g => (T.F g).obj X) g ⊗ₘ biproduct.ι (fun g => (T.F g).obj Y) h) ≫
        tensorMap T X Y ≫ biproduct.π (fun g => (T.F g).obj (X ⊗ Y)) k =
      (biproduct.ι (fun g => (T.F g).obj X) g ≫ biproduct.π _ k ⊗ₘ
        biproduct.ι (fun g => (T.F g).obj Y) h ≫ biproduct.π _ k) ≫ μ (T.F k) X Y := by
  rw [tensorMap, biproduct.lift_π, tensorHom_comp_tensorHom_assoc]

/-- The product commutes with the isomorphisms `T_h (Ind X) ≅ Ind X` that permute the summands. -/
theorem map_tensorMap_eq (h : G) :
    (T.F h).map (tensorMap T X Y) ≫ (permuteIso T (X ⊗ Y) h).hom =
      δ (T.F h) _ _ ≫ ((permuteIso T X h).hom ⊗ₘ (permuteIso T Y h).hom) ≫ tensorMap T X Y :=
  (map_tensorMap T X Y h).trans (Category.assoc _ _ _)

/-- The product is the structure map of the induction functor to the equivariantization, which is
lax monoidal. -/
theorem toEquivariant_μ : (μ (toEquivariant T) X Y).1 = tensorMap T X Y := rfl

variable [MonoidalPreadditive C]

/-- The product of the summands of a group element. -/
theorem ι_tensor_ι_tensorMap_self (g : G) :
    (biproduct.ι (fun g => (T.F g).obj X) g ⊗ₘ biproduct.ι (fun g => (T.F g).obj Y) g) ≫
      tensorMap T X Y = μ (T.F g) X Y ≫ biproduct.ι (fun g => (T.F g).obj (X ⊗ Y)) g := by
  refine biproduct.hom_ext _ _ fun k => ?_
  rw [Category.assoc, ι_tensor_ι_tensorMap, Category.assoc]
  by_cases h : g = k
  · subst h
    simp
  · simp [biproduct.ι_π_ne _ h]

/-- The product of the summands of different group elements. -/
theorem ι_tensor_ι_tensorMap_ne {g h : G} (hgh : g ≠ h) :
    (biproduct.ι (fun g => (T.F g).obj X) g ⊗ₘ biproduct.ι (fun g => (T.F g).obj Y) h) ≫
      tensorMap T X Y = 0 := by
  refine biproduct.hom_ext _ _ fun k => ?_
  rw [Category.assoc, ι_tensor_ι_tensorMap, zero_comp]
  by_cases hk : h = k
  · rw [biproduct.ι_π_ne _ fun e => hgh (e.trans hk.symm)]
    simp
  · rw [biproduct.ι_π_ne _ hk]
    simp

/-- The product is an isomorphism for all objects exactly when the group is trivial. -/
theorem forall_isIso_tensorMap_iff (hC : ¬ IsZero (𝟙_ C)) :
    (∀ X Y, IsIso (tensorMap T X Y)) ↔ Subsingleton G := by
  constructor
  · refine fun H => ⟨fun g h => by_contra fun hgh => hC ?_⟩
    have H := H (𝟙_ C) (𝟙_ C)
    have h0 := ι_tensor_ι_tensorMap_ne T (𝟙_ C) (𝟙_ C) hgh
    have h1 : (biproduct.ι (fun g => (T.F g).obj (𝟙_ C)) g ⊗ₘ
        biproduct.ι (fun g => (T.F g).obj (𝟙_ C)) h) = 0 := by
      rwa [← cancel_mono (tensorMap T (𝟙_ C) (𝟙_ C)), zero_comp]
    have h2 : 𝟙 ((T.F g).obj (𝟙_ C) ⊗ (T.F h).obj (𝟙_ C)) = 0 := by
      have := congrArg (· ≫ (biproduct.π (fun g => (T.F g).obj (𝟙_ C)) g ⊗ₘ
        biproduct.π (fun g => (T.F g).obj (𝟙_ C)) h)) h1
      simpa using this
    exact ((IsZero.iff_id_eq_zero _).2 h2).of_iso
      ((λ_ _).symm ≪≫ (Functor.Monoidal.εIso (T.F g) ⊗ᵢ Functor.Monoidal.εIso (T.F h)))
  · intro hG X Y
    have hπ (F : G → C) : IsIso (biproduct.π F 1) := ⟨biproduct.ι F 1, by
      refine biproduct.hom_ext _ _ fun g => ?_
      obtain rfl := Subsingleton.elim 1 g
      simp, by simp⟩
    have h : tensorMap T X Y ≫ biproduct.π (fun g => (T.F g).obj (X ⊗ Y)) 1 = _ :=
      biproduct.lift_π _ _
    have := hπ fun g => (T.F g).obj (X ⊗ Y)
    have := hπ fun g => (T.F g).obj X
    have := hπ fun g => (T.F g).obj Y
    have : IsIso (tensorMap T X Y ≫ biproduct.π (fun g => (T.F g).obj (X ⊗ Y)) 1) := by
      rw [h]
      infer_instance
    exact IsIso.of_isIso_comp_right _ (biproduct.π (fun g => (T.F g).obj (X ⊗ Y)) 1)

end Action

/-- For modules over a commutative ring the elements of the induced object of `M` are the functions
`a` on the group with `a g` in `T_g M`. The product takes `a` and `b` to the function whose value at
`g` is the image of `a g ⊗ b g` in `T_g (M ⊗ N)`. -/
theorem tensorMap_apply {R : Type u} [CommRing R] {G : Type} [Group G] [Finite G]
    (T : GroupAction G (ModuleCat.{u} R)) (M N : ModuleCat.{u} R) (a : ∀ g, (T.F g).obj M)
    (b : ∀ g, (T.F g).obj N) :
    (ModuleCat.biproductIsoPi _).hom (tensorMap T M N
        ((ModuleCat.biproductIsoPi _).inv a ⊗ₜ (ModuleCat.biproductIsoPi _).inv b)) =
      fun g => μ (T.F g) M N (a g ⊗ₜ[R] b g) := by
  have h {K : G → ModuleCat.{u} R} (x : ↑(⨁ K)) (g : G) :
      (ModuleCat.biproductIsoPi K).hom x g = biproduct.π K g x := by
    obtain ⟨y, rfl⟩ : ∃ y, (ModuleCat.biproductIsoPi K).inv y = x :=
      ⟨(ModuleCat.biproductIsoPi K).hom x, by simp⟩
    rw [ModuleCat.biproductIsoPi_inv_comp_π_apply]
    simp
  funext g
  rw [h, ← ConcreteCategory.comp_apply, tensorMap, biproduct.lift_π, ConcreteCategory.comp_apply]
  refine congrArg _ ((ModuleCat.MonoidalCategory.tensorHom_tmul _ _ _ _).trans ?_)
  rw [ModuleCat.biproductIsoPi_inv_comp_π_apply, ModuleCat.biproductIsoPi_inv_comp_π_apply]

end Published2.InductionTensorMapSanity
