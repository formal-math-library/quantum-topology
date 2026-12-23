/-
Tests of the isomorphism of the regular module with an induced module.
-/
import Canon.CategoryTheory.Monoidal.Fusion.DeEquivariantizationFiber.Sanity
import Canon.Lemmas.Published5.InducedModuleMonoidal
import Canon.Published5.RegularModule
import Canon.Published5.RepCentralFunctor.Sanity

/-!
# Tests of the isomorphism of the regular module with the module induced from the unit object

* The isomorphism takes a function `f` to the family of its values.
* It is the only one that takes the unit of the algebra to the unit of the induction functor.
* It turns the actions on the induced modules into the canonical maps `Ind 𝟙 ⊗ Ind X ⟶ Ind X`.
-/

noncomputable section

namespace Published5

open CategoryTheory MonoidalCategory Limits TensorCat
open Functor.LaxMonoidal

universe w v u

section General

variable {k : Type w} [Field k] {G : Type w} [Group G] {C : Type u} [Category.{v} C]
  [MonoidalCategory C] [Preadditive C] [Linear k C] {T : GroupAction G C} [Finite G]
  {Φ : CentralFunctor (Rep.FinDim k G) (Equivariant T)}
  {e : ∀ V : Rep.FinDim k G, V.obj.V →ₗ[k]
    (𝟙_ C ⟶ ((Φ.toFunctor ⋙ Center.forget (Equivariant T)).obj V).obj)}
  (h : IsRepCentralFunctor Φ e) [HasFiniteBiproducts C] [∀ g, (T.F g).Additive]

/-- The isomorphism from the regular module takes a function `f` to the family of its values. -/
theorem point_regularModuleIso (f : G → k) (g : G) :
    IsRepCentralFunctor.point e f ≫ h.regularModuleIso.hom.hom.1 ≫
      biproduct.π (fun g => (T.F g).obj (𝟙_ C)) g = f g • ε (T.F g) := by
  have h1 : h.regularIso.hom ≫ biproduct.π (fun g => (T.F g).obj (𝟙_ C)) g =
      h.eval g ≫ ε (T.F g) := biproduct.lift_π _ _
  refine (congrArg (IsRepCentralFunctor.point e f ≫ ·) h1).trans ?_
  rw [h.point_eval_assoc, Linear.smul_comp, Category.id_comp]

/-- The isomorphism from the regular module is the only one that takes the unit of the algebra to
the unit of the induction functor. -/
theorem eq_regularModuleIso_iff
    (i : Mod.regular Φ.regularAlgebra.X ≅ h.inducedModule.obj (𝟙_ C)) :
    i = h.regularModuleIso ↔
      MonObj.one (X := Φ.regularAlgebra.X) ≫ i.hom.hom = ε (induction T) :=
  ⟨fun hi => hi ▸ h.one_regularModuleIso, fun hi =>
    Iso.ext (CentralFunctor.regular_hom_ext _ _ (hi.trans h.one_regularModuleIso.symm))⟩

/-- The isomorphism from the regular module turns the actions on the induced modules into the
canonical maps `Ind 𝟙 ⊗ Ind X ⟶ Ind X`. -/
theorem smul_inducedModule_eq (X : C) :
    ModObj.smul (M := Φ.regularAlgebra.X) (X := (h.inducedModule.obj X).X) =
      h.regularModuleIso.hom.hom ▷ (induction T).obj X ≫ μ (induction T) (𝟙_ C) X ≫
        (induction T).map (λ_ X).hom :=
  Equivariant.hom_ext (biproduct.hom_ext _ _ fun g => by
    change h.smul X ≫ _ = (h.regularIso.hom ▷ (⨁ fun g => (T.F g).obj X) ≫
      (inductionTensor T (𝟙_ C) X).1 ≫ biproduct.map fun g => (T.F g).map (λ_ X).hom) ≫ _
    rw [IsRepCentralFunctor.smul_π, Category.assoc, Category.assoc, biproduct.map_π,
      inductionTensor_π_assoc, whiskerRight_comp_tensorHom_assoc, IsRepCentralFunctor.regularIso,
      biproduct.lift_π, ← tensorHom_comp_whiskerRight_assoc, ← Functor.LaxMonoidal.left_unitality])

end General

/-- For the trivial action of the group with two elements on the rational vector spaces, the
isomorphism from the regular module exists and takes a function `f` to the family of the numbers
`f g`. -/
theorem point_regularModuleIso_trivial :
    ∃ (Φ : CentralFunctor (Rep.FinDim ℚ ℤˣ)
        (Equivariant (GroupAction.trivial ℤˣ (ModuleCat.{0} ℚ))))
      (e : ∀ V : Rep.FinDim ℚ ℤˣ, V.obj.V →ₗ[ℚ] (𝟙_ (ModuleCat.{0} ℚ) ⟶
        ((Φ.toFunctor ⋙ Center.forget (Equivariant (GroupAction.trivial ℤˣ _))).obj V).obj))
      (h : IsRepCentralFunctor Φ e), ∀ (f : ℤˣ → ℚ) (g : ℤˣ),
        IsRepCentralFunctor.point e f ≫ h.regularModuleIso.hom.hom.1 ≫
          biproduct.π (fun _ : ℤˣ => 𝟙_ (ModuleCat.{0} ℚ)) g = f g • 𝟙 _ :=
  have ⟨Φ, e, h⟩ := exists_isRepCentralFunctor (GroupAction.trivial ℤˣ (ModuleCat.{0} ℚ))
  ⟨Φ, e, h, point_regularModuleIso h⟩

end Published5

end
