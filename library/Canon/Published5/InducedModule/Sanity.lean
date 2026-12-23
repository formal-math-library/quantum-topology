/-
Tests of the modules induced from a category with an action of a group.
-/
import Canon.Lemmas.Published5.InducedModuleTranslate
import Canon.Published5.InducedModule
import Canon.Published5.Induction.Sanity
import Canon.Published5.RepCentralFunctor.Sanity

/-!
# Tests of the induced modules

* The functor of induced modules lies over the induction functor, and a function `f` acts on the
  summand `T_g X` as multiplication by `f g`.
* Over an idempotent complete category it is an equivalence.
* It commutes with the actions of the group.
* For the trivial action of the group with two elements on the rational vector spaces, the dimension
  of the induced module is twice the dimension.
-/

noncomputable section

namespace Published5

open CategoryTheory MonoidalCategory Limits TensorCat

universe w v u

section Induced

variable {k : Type w} [Field k] {G : Type w} [Group G] {C : Type u} [Category.{v} C]
  [MonoidalCategory C] [Preadditive C] [Linear k C] {T : GroupAction G C} [Finite G]
  {Φ : CentralFunctor (Rep.FinDim k G) (Equivariant T)}
  {e : ∀ V : Rep.FinDim k G, V.obj.V →ₗ[k]
    (𝟙_ C ⟶ ((Φ.toFunctor ⋙ Center.forget (Equivariant T)).obj V).obj)}
  (h : IsRepCentralFunctor Φ e) [HasFiniteBiproducts C] [∀ g, (T.F g).Additive]

/-- Without the action of the functions, the induced module is the induced object. -/
theorem inducedModule_comp_forget :
    h.inducedModule ⋙ Mod.forget Φ.regularAlgebra.X = induction T :=
  rfl

/-- A function `f` acts on the summand `T_g X` of the induced module as multiplication by `f g`. -/
theorem point_smul_inducedModule [MonoidalPreadditive C] [MonoidalLinear k C] (X : C) (f : G → k)
    (g : G) : (λ_ _).inv ≫ IsRepCentralFunctor.point e f ▷ (T.F g).obj X ≫
      _ ◁ biproduct.ι (fun g => (T.F g).obj X) g ≫
        (ModObj.smul (M := Φ.regularAlgebra.X) (X := (h.inducedModule.obj X).X)).1 =
      f g • biproduct.ι (fun g => (T.F g).obj X) g := by
  have h1 {A Y Z W : C} (p : 𝟙_ C ⟶ A) (i : Y ⟶ Z) (s : A ⊗ Z ⟶ W) :
      (λ_ Y).inv ≫ p ▷ Y ≫ A ◁ i ≫ s = i ≫ (λ_ Z).inv ≫ p ▷ Z ≫ s := by
    rw [← whisker_exchange_assoc, leftUnitor_inv_naturality_assoc]
  exact (h1 _ _ _).trans (h.ι_act_inducedModule X f g)

/-- Over an idempotent complete category the functor of induced modules is an equivalence. -/
theorem IsRepCentralFunctor.isEquivalence_inducedModule [MonoidalPreadditive C]
    [MonoidalLinear k C] [IsIdempotentComplete C] [∀ g, Functor.Linear k (T.F g)] :
    h.inducedModule.IsEquivalence where
  faithful := h.faithful_inducedModule
  full := h.full_inducedModule
  essSurj := h.essSurj_inducedModule

/-- The functor of induced modules commutes with the actions of the group, on `C` and on the
modules. -/
theorem IsRepCentralFunctor.nonempty_translation_iso [MonoidalPreadditive C]
    [MonoidalLinear k C] (g : G) :
    Nonempty (T.F g ⋙ h.inducedModule ≅ h.inducedModule ⋙ Φ.translationFunctor g) :=
  ⟨h.inducedTranslateIso g⟩

end Induced

/-- For the trivial action of the group with two elements on the rational vector spaces there is a
functor of induced modules, and the dimension of the module induced by `V` is twice the dimension of
`V`. -/
theorem finrank_inducedModule_trivial :
    ∃ (Φ : CentralFunctor (Rep.FinDim ℚ ℤˣ)
        (Equivariant (GroupAction.trivial ℤˣ (ModuleCat.{0} ℚ))))
      (e : ∀ V : Rep.FinDim ℚ ℤˣ, V.obj.V →ₗ[ℚ] (𝟙_ (ModuleCat.{0} ℚ) ⟶
        ((Φ.toFunctor ⋙ Center.forget (Equivariant (GroupAction.trivial ℤˣ _))).obj V).obj))
      (h : IsRepCentralFunctor Φ e), ∀ (V : ModuleCat.{0} ℚ) [Module.Finite ℚ V],
        Module.finrank ℚ (h.inducedModule.obj V).X.obj = 2 * Module.finrank ℚ V :=
  have ⟨Φ, e, h⟩ := exists_isRepCentralFunctor (GroupAction.trivial ℤˣ (ModuleCat.{0} ℚ))
  ⟨Φ, e, h, fun V _ => finrank_induction_trivial V⟩

end Published5

end
