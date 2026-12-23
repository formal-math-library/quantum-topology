/-
Tests for the algebra of functions in an equivariantization.
-/
import Canon.Published2.Induction.LaxMonoidal
import Canon.RepresentationTheory.RegularAlgebra
import Canon.TensorCat.GroupAction.Examples
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic

/-!
# Tests for `Published2.Induction.LaxMonoidal`

* `exists_equiv_functions`: the morphisms from the unit object of `C` to the algebra are the
  functions on `G` with values in the endomorphisms of the unit object, with the pointwise product.
  The action of `h` moves the value at `g` to the value at `h * g`.
* `exists_linearEquiv_regularAlgebra`: for the trivial action on the modules over a ring `k` it is
  the regular algebra `Rep.regularAlgebra k G` of the functions on `G` with values in `k`.
-/

namespace Published2.FunctionAlgebraSanity

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat Induction
open Functor.LaxMonoidal (ε μ)
open Functor.OplaxMonoidal (η)
open scoped TensorProduct

universe w v u

section Action

variable {G : Type w} [Group G] [Finite G] {C : Type u} [Category.{v} C] [Preadditive C]
  [MonoidalCategory C] [HasFiniteBiproducts C] (T : GroupAction G C)

/-- The value at `g` of a morphism from the unit object to the algebra of functions. -/
noncomputable def value (f : 𝟙_ C ⟶ ⨁ fun g => (T.F g).obj (𝟙_ C)) (g : G) : 𝟙_ C ⟶ 𝟙_ C :=
  f ≫ biproduct.π (fun g => (T.F g).obj (𝟙_ C)) g ≫ η (T.F g)

variable (f f' : 𝟙_ C ⟶ ⨁ fun g => (T.F g).obj (𝟙_ C)) (h g : G)

theorem comp_π_eq (hf : value T f g = value T f' g) :
    f ≫ biproduct.π _ g = f' ≫ biproduct.π _ g := by
  rwa [value, value, ← Category.assoc, ← Category.assoc, cancel_mono] at hf

theorem value_lift (φ : G → (𝟙_ C ⟶ 𝟙_ C)) :
    value T (biproduct.lift fun g => φ g ≫ ε (T.F g)) g = φ g := by
  rw [value, biproduct.lift_π_assoc, Category.assoc, Functor.Monoidal.ε_η, Category.comp_id]

theorem value_unitMap : value T (unitMap T ≫ biproduct.map fun g => (T.F g).map (𝟙 _)) g = 𝟙 _ := by
  rw [value, Category.assoc, biproduct.map_π_assoc, ← Category.assoc, unitMap_π]
  simp

theorem value_tensorMap :
    value T ((λ_ (𝟙_ C)).inv ≫ (f ⊗ₘ f') ≫ tensorMap T (𝟙_ C) (𝟙_ C) ≫
      biproduct.map fun g => (T.F g).map (λ_ (𝟙_ C)).hom) g = value T f g ≫ value T f' g := by
  have h1 : f ≫ biproduct.π _ g = value T f g ≫ ε (T.F g) := by simp [value]
  have h2 : value T f g ▷ 𝟙_ C ≫ (λ_ (𝟙_ C)).hom = (λ_ (𝟙_ C)).hom ≫ value T f g := by
    rw [unitors_equal, rightUnitor_naturality]
  simp only [value.eq_1 T (_ ≫ _), Category.assoc, biproduct.map_π_assoc, tensorMap_π_assoc]
  rw [tensorHom_comp_tensorHom_assoc, h1, tensorHom_def'_assoc, comp_whiskerRight_assoc,
    ← Functor.LaxMonoidal.left_unitality_assoc, whisker_exchange_assoc,
    leftUnitor_naturality_assoc, reassoc_of% h2, Iso.inv_hom_id_assoc, Category.assoc,
    value.eq_1 T f']

theorem value_permuteIso :
    value T (ε (T.F h) ≫ (T.F h).map f ≫ (permuteIso T (𝟙_ C) h).hom) (h * g) =
      ε (T.F h) ≫ (T.F h).map (value T f g) ≫ η (T.F h) := by
  simp only [value, Category.assoc, reassoc_of% permuteIso_comp_π, Functor.map_comp, T.γ_app_unit]

/-- The morphisms from the unit object to the algebra are the functions on `G` with values in the
endomorphisms of the unit object, on which `G` acts by left translations. -/
theorem exists_equiv_functions :
    ∃ e : (𝟙_ C ⟶ (functionAlgebra T).X.obj) ≃ (G → (𝟙_ C ⟶ 𝟙_ C)),
      (∀ g, e (MonObj.one (X := (functionAlgebra T).X)).1 g = 𝟙 _) ∧
      (∀ f f' g, e ((λ_ (𝟙_ C)).inv ≫ (f ⊗ₘ f') ≫ (MonObj.mul (X := (functionAlgebra T).X)).1) g =
        e f g ≫ e f' g) ∧
      ∀ h f g, e (ε (T.F h) ≫ (T.F h).map f ≫ ((functionAlgebra T).X.u h).hom) (h * g) =
        ε (T.F h) ≫ (T.F h).map (e f g) ≫ η (T.F h) :=
  ⟨.ofBijective (value T)
    ⟨fun f f' h => biproduct.hom_ext f f' fun g => comp_π_eq T f f' g (congrFun h g),
      fun φ => ⟨_, funext fun g => value_lift T g φ⟩⟩,
    value_unitMap T, value_tensorMap T, fun h f => value_permuteIso T f h⟩

/-- The projection of the product to the summand of `g`. -/
theorem mul_comp_π : (MonObj.mul (X := (functionAlgebra T).X)).1 ≫
    biproduct.π (fun g => (T.F g).obj (𝟙_ C)) g =
      (biproduct.π (fun g => (T.F g).obj (𝟙_ C)) g ⊗ₘ
        biproduct.π (fun g => (T.F g).obj (𝟙_ C)) g) ≫
          μ (T.F g) _ _ ≫ (T.F g).map (λ_ (𝟙_ C)).hom := by
  change (tensorMap T (𝟙_ C) (𝟙_ C) ≫ biproduct.map fun g => (T.F g).map (λ_ (𝟙_ C)).hom) ≫ _ = _
  rw [Category.assoc, biproduct.map_π, tensorMap_π_assoc]

/-- The projection of the unit to the summand of `g`. -/
theorem one_comp_π : (MonObj.one (X := (functionAlgebra T).X)).1 ≫
    biproduct.π (fun g => (T.F g).obj (𝟙_ C)) g = ε (T.F g) := by
  change (unitMap T ≫ biproduct.map fun g => (T.F g).map (𝟙 (𝟙_ C))) ≫ _ = _
  rw [Category.assoc, biproduct.map_π, ← Category.assoc, unitMap_π]
  simp

end Action

section Modules

attribute [local instance] Rep.regularAlgebraMonObj

variable (k : Type u) [CommRing k] (G : Type u) [Group G] [Finite G]

/-- The algebra of functions for the trivial action of `G` on the modules over `k`. -/
noncomputable abbrev moduleAlgebra : Mon (Equivariant (GroupAction.trivial G (ModuleCat.{u} k))) :=
  functionAlgebra _

/-- The functions on `G` with values in `k` that are the elements of this algebra. -/
noncomputable def moduleValue : (moduleAlgebra k G).X.obj →ₗ[k] (Rep.regularAlgebra k G).X :=
  LinearMap.pi fun g => (biproduct.π (fun _ : G => 𝟙_ (ModuleCat.{u} k)) g).hom

theorem moduleValue_bijective : Function.Bijective (moduleValue k G) := by
  constructor
  · intro x y h
    have h1 : ModuleCat.ofHom (LinearMap.toSpanSingleton k (moduleAlgebra k G).X.obj x) =
        ModuleCat.ofHom (LinearMap.toSpanSingleton k (moduleAlgebra k G).X.obj y) :=
      biproduct.hom_ext (f := fun _ : G => 𝟙_ (ModuleCat.{u} k)) _ _ fun g =>
        ModuleCat.hom_ext <| LinearMap.ext_ring <|
          (congrArg (biproduct.π (fun _ : G => 𝟙_ (ModuleCat.{u} k)) g).hom (one_smul k x)).trans <|
            (congrFun h g).trans <|
              congrArg (biproduct.π (fun _ : G => 𝟙_ (ModuleCat.{u} k)) g).hom (one_smul k y).symm
    simpa using LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h1) (1 : k)
  · intro f
    let a (g : G) : 𝟙_ (ModuleCat.{u} k) ⟶ 𝟙_ (ModuleCat.{u} k) :=
      ModuleCat.ofHom (LinearMap.toSpanSingleton k k (f g))
    exact ⟨(biproduct.lift a).hom (1 : k), funext fun g => (LinearMap.congr_fun
      (congrArg ModuleCat.Hom.hom (biproduct.lift_π a g)) (1 : k)).trans (one_smul k (f g))⟩

/-- Example. For the trivial action on the modules over `k` the algebra is the regular algebra of
`G`: the functions on `G` with values in `k`, with the pointwise product and left translations. -/
theorem exists_linearEquiv_regularAlgebra :
    ∃ e : (moduleAlgebra k G).X.obj ≃ₗ[k] (Rep.regularAlgebra k G).X,
      e ((MonObj.one (X := (moduleAlgebra k G).X)).1 (1 : k)) =
        (MonObj.one (X := (Rep.regularAlgebra k G).X)).hom (1 : k) ∧
      (∀ x y, e ((MonObj.mul (X := (moduleAlgebra k G).X)).1 (x ⊗ₜ[k] y)) =
        (MonObj.mul (X := (Rep.regularAlgebra k G).X)).hom (e x ⊗ₜ[k] e y)) ∧
      ∀ h x, e (((moduleAlgebra k G).X.u h).hom x) = (Rep.regularAlgebra k G).X.ρ h (e x) := by
  refine ⟨.ofBijective (moduleValue k G) (moduleValue_bijective k G), funext fun g => ?_,
    fun x y => funext fun g => ?_, fun h x => funext fun g => ?_⟩
  · exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
      (one_comp_π (GroupAction.trivial G (ModuleCat.{u} k)) g)) (1 : k)
  · exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
      (mul_comp_π (GroupAction.trivial G (ModuleCat.{u} k)) g)) (x ⊗ₜ[k] y)
  · obtain ⟨g, rfl⟩ : ∃ g', h * g' = g := ⟨h⁻¹ * g, mul_inv_cancel_left h g⟩
    refine (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
      (permuteIso_comp_π (GroupAction.trivial G (ModuleCat.{u} k)) (𝟙_ _) h g)) x).trans ?_
    exact congrArg (moduleValue k G x) (inv_mul_cancel_left h g).symm

end Modules

end Published2.FunctionAlgebraSanity
