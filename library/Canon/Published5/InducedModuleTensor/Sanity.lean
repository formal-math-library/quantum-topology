/-
Tests of the tensor functor of induced modules.
-/
import Canon.Lemmas.TensorCat.EquivariantFusion.Split
import Canon.Published5.InducedModule.Sanity
import Canon.Published5.InducedModuleTensor

/-!
# Tests of the tensor functor of induced modules

* On the components the isomorphism `Ind X ⊗_A Ind Y ≅ Ind (X ⊗ Y)` is the tensor product of the
  projections to `T_g X` and `T_g Y`, and the isomorphism `A ≅ Ind 𝟙` is the canonical one.
* The tensor structure is the only one that turns the projection from `Ind X ⊗ Ind Y` into the
  canonical map.
* For the trivial action of the group with two elements on the rational vector spaces, the dimension
  of the tensor product over the functions is half of the dimension of the tensor product, and two
  families of vectors go to the family of their tensor products.
-/

noncomputable section

namespace Published5

open CategoryTheory MonoidalCategory Limits TensorCat
open Functor.LaxMonoidal

universe w v u

attribute [local instance] CentralFunctor.tensorCategory CentralFunctor.tensorProjection

section General

variable {k : Type w} [Field k] {G : Type w} [Group G] {C : Type u} [Category.{v} C]
  [MonoidalCategory C] [Preadditive C] [Linear k C] {T : GroupAction G C} [Finite G]
  {Φ : CentralFunctor (Rep.FinDim k G) (Equivariant T)}
  {e : ∀ V : Rep.FinDim k G, V.obj.V →ₗ[k]
    (𝟙_ C ⟶ ((Φ.toFunctor ⋙ Center.forget (Equivariant T)).obj V).obj)}
  (h : IsRepCentralFunctor Φ e) [HasFiniteBiproducts C] [∀ g, (T.F g).Additive]
  [MonoidalPreadditive C] [IsIdempotentComplete (Equivariant T)]

/-- The functor sends an object to the module that it induces. -/
theorem toFunctor_inducedTensorFunctor : h.inducedTensorFunctor.toFunctor = h.inducedModule :=
  rfl

/-- The projection from `Ind X ⊗ Ind Y` to the tensor product over the functions, followed by the
structure isomorphism, has as its component at `g` the projections to `T_g X` and `T_g Y`. -/
theorem μ_inducedTensorFunctor_π (X Y : C) (g : G) :
    (μ (Mod.forget Φ.regularAlgebra.X) (h.inducedModule.obj X) (h.inducedModule.obj Y) ≫
      (μ h.inducedTensorFunctor.toFunctor X Y).hom).1 ≫
        biproduct.π (fun g => (T.F g).obj (X ⊗ Y)) g =
      (biproduct.π (fun g => (T.F g).obj X) g ⊗ₘ biproduct.π (fun g => (T.F g).obj Y) g) ≫
        μ (T.F g) X Y :=
  (congrArg (fun f => f.1 ≫ biproduct.π (fun g => (T.F g).obj (X ⊗ Y)) g)
    (h.existsUnique_inducedMonoidal.choose_spec.1 X Y)).trans (inductionTensor_π T X Y g)

/-- The unit of the functions, followed by the unit isomorphism, has as its component at `g` the
unit isomorphism of the action of `g`. -/
theorem ε_inducedTensorFunctor_π (g : G) :
    (ε (Mod.forget Φ.regularAlgebra.X) ≫ (ε h.inducedTensorFunctor.toFunctor).hom).1 ≫
      biproduct.π (fun g => (T.F g).obj (𝟙_ C)) g = ε (T.F g) :=
  (congrArg (fun f => f.1 ≫ biproduct.π (fun g => (T.F g).obj (𝟙_ C)) g)
    h.ε_inducedMonoidal).trans (inductionUnit_π T g)

/-- A tensor structure of the functor of induced modules is this one if and only if the projection
becomes the canonical map of the induction functor. -/
theorem eq_monoidal_inducedTensorFunctor_iff (s : h.inducedModule.Monoidal) :
    s = h.inducedTensorFunctor.monoidal ↔ ∀ X Y,
      μ (Mod.forget Φ.regularAlgebra.X) (h.inducedModule.obj X) (h.inducedModule.obj Y) ≫
        (s.μ X Y).hom = inductionTensor T X Y :=
  ⟨fun hs => hs ▸ h.existsUnique_inducedMonoidal.choose_spec.1,
    h.existsUnique_inducedMonoidal.choose_spec.2 s⟩

end General

section Example

/-- For the trivial action of the group with two elements on the rational vector spaces, the
dimension of the tensor product over the functions of two induced modules is twice the product of
the dimensions, and not four times. -/
theorem finrank_tensor_inducedModule :
    haveI := Equivariant.isIdempotentComplete (T := GroupAction.trivial ℤˣ (ModuleCat.{0} ℚ))
    ∃ (Φ : CentralFunctor (Rep.FinDim ℚ ℤˣ)
        (Equivariant (GroupAction.trivial ℤˣ (ModuleCat.{0} ℚ))))
      (e : ∀ V : Rep.FinDim ℚ ℤˣ, V.obj.V →ₗ[ℚ] (𝟙_ (ModuleCat.{0} ℚ) ⟶
        ((Φ.toFunctor ⋙ Center.forget (Equivariant (GroupAction.trivial ℤˣ _))).obj V).obj))
      (h : IsRepCentralFunctor Φ e),
        ∀ (V W : ModuleCat.{0} ℚ) [Module.Finite ℚ V] [Module.Finite ℚ W], Module.finrank ℚ
          (h.inducedTensorFunctor.obj V ⊗ h.inducedTensorFunctor.obj W).X.obj =
            2 * (Module.finrank ℚ V * Module.finrank ℚ W) := by
  have := Equivariant.isIdempotentComplete (T := GroupAction.trivial ℤˣ (ModuleCat.{0} ℚ))
  obtain ⟨Φ, e, h⟩ :=
    exists_isRepCentralFunctor (k := ℚ) (GroupAction.trivial ℤˣ (ModuleCat.{0} ℚ))
  refine ⟨Φ, e, h, fun V W _ _ => ?_⟩
  have : Module.Finite ℚ (V ⊗ W : ModuleCat.{0} ℚ) :=
    inferInstanceAs (Module.Finite ℚ (TensorProduct ℚ V W))
  let i := (Mod.forget _ ⋙ Equivariant.forget _).mapIso
    (Functor.Monoidal.μIso h.inducedTensorFunctor.toFunctor V W)
  refine i.toLinearEquiv.finrank_eq.trans ((finrank_induction_trivial (V ⊗ W)).trans ?_)
  exact congrArg _ Module.finrank_tensorProduct

/-- For the same action, two families of vectors go to the family of their tensor products. -/
theorem μ_inducedTensorFunctor_trivial :
    haveI := Equivariant.isIdempotentComplete (T := GroupAction.trivial ℤˣ (ModuleCat.{0} ℚ))
    ∃ (Φ : CentralFunctor (Rep.FinDim ℚ ℤˣ)
        (Equivariant (GroupAction.trivial ℤˣ (ModuleCat.{0} ℚ))))
      (e : ∀ V : Rep.FinDim ℚ ℤˣ, V.obj.V →ₗ[ℚ] (𝟙_ (ModuleCat.{0} ℚ) ⟶
        ((Φ.toFunctor ⋙ Center.forget (Equivariant (GroupAction.trivial ℤˣ _))).obj V).obj))
      (h : IsRepCentralFunctor Φ e), ∀ (V W : ModuleCat.{0} ℚ) (g : ℤˣ),
        (μ (Mod.forget Φ.regularAlgebra.X) (h.inducedTensorFunctor.obj V)
          (h.inducedTensorFunctor.obj W) ≫ (μ h.inducedTensorFunctor.toFunctor V W).hom).1 ≫
            biproduct.π (fun _ : ℤˣ => V ⊗ W) g =
              biproduct.π (fun _ : ℤˣ => V) g ⊗ₘ biproduct.π (fun _ : ℤˣ => W) g := by
  have := Equivariant.isIdempotentComplete (T := GroupAction.trivial ℤˣ (ModuleCat.{0} ℚ))
  obtain ⟨Φ, e, h⟩ :=
    exists_isRepCentralFunctor (k := ℚ) (GroupAction.trivial ℤˣ (ModuleCat.{0} ℚ))
  exact ⟨Φ, e, h, fun V W g => (μ_inducedTensorFunctor_π h V W g).trans (Category.comp_id _)⟩

end Example

end Published5

end
