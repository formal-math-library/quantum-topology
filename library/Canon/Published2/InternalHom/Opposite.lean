/-
The internal Hom of a module category in the opposite category.
-/
import Canon.CategoryTheory.Monoidal.Fusion.ModuleCategory.InternalHom
import Canon.Lemmas.TensorCat.ActionAdjunction
import Canon.Published2.ModuleCategory.DualBimodule

/-!
# The internal Hom in the opposite module category

Let a monoidal category `C` with left duals act on the left on a category `M` with internal Homs.
The opposite category of `M` is a right module category with the action
`op m ⊙ᵣ c = op (ᘁc ⊙ₗ m)`.

## Main definition

* `Published2.InternalHom.oppositeAdjunction`: the functor `c ↦ op n ⊙ᵣ c` is left adjoint to
  `op m ↦ Hom(m, n)`.
-/

namespace Published2.InternalHom

open CategoryTheory MonoidalCategory MonoidalCategory.MonoidalLeftAction Opposite

universe v₁ u₁ v₂ u₂

private theorem homEquiv_conjugate {A : Type u₁} [Category.{v₁} A] {B : Type u₂} [Category.{v₂} B]
    {L L' : A ⥤ B} {R R' : B ⥤ A} (adj : L ⊣ R) (adj' : L' ⊣ R') (τ : L' ⟶ L) {a : A} {b : B}
    (t : L.obj a ⟶ b) :
    adj'.homEquiv a b (τ.app a ≫ t) = adj.homEquiv a b t ≫ (conjugateEquiv adj adj' τ).app b := by
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit, Functor.map_comp, Category.assoc,
    NatTrans.naturality, reassoc_of% unit_conjugateEquiv adj adj' τ a]

variable (C : Type u₁) [Category.{v₁} C] [MonoidalCategory C] [LeftRigidCategory C]
  {M : Type u₂} [Category.{v₂} M] [MonoidalLeftAction C M]

variable {C} in
private theorem homEquiv_mate {c c' : C} (f : c ⟶ c') {m n : M} (h : c' ⊙ₗ m ⟶ n) :
    (TensorCat.actionLeftAdjunction M (ᘁc : C) c).homEquiv m n (f ⊵ₗ m ≫ h) =
      (TensorCat.actionLeftAdjunction M (ᘁc' : C) c').homEquiv m n h ≫ (ᘁf) ⊵ₗ n := by
  have e := congrArg (fun t => t ⊵ₗ m ≫ (αₗ (ᘁc : C) c' m).hom ≫ (ᘁc : C) ⊴ₗ h)
    (coevaluation_comp_leftAdjointMate f)
  simp only [comp_actionHomLeft, Category.assoc, whiskerRight_actionHomLeft,
    whiskerLeft_actionHomLeft, Iso.inv_hom_id_assoc, ← action_exchange] at e
  change ((λₗ m).inv ≫ η_ (ᘁc : C) c ⊵ₗ m ≫ (αₗ (ᘁc : C) c m).hom) ≫ (ᘁc : C) ⊴ₗ (f ⊵ₗ m ≫ h) =
    (((λₗ m).inv ≫ η_ (ᘁc' : C) c' ⊵ₗ m ≫ (αₗ (ᘁc' : C) c' m).hom) ≫ (ᘁc' : C) ⊴ₗ h) ≫ (ᘁf) ⊵ₗ n
  rw [actionHomRight_comp, Category.assoc, Category.assoc, Category.assoc, Category.assoc,
    Category.assoc, e]

attribute [local instance] DualBimodule.rightAction in
/-- The internal Hom of `M` in the opposite category, which has the right action
`op m ⊙ᵣ c = op (ᘁc ⊙ₗ m)` of `C`: for an object `n` of `M` the functor `c ↦ op n ⊙ᵣ c` from `C` to
the opposite category is left adjoint to the functor `op m ↦ Hom(m, n)`, by the bijections
`Hom_M(m, ᘁc ⊙ₗ n) ≃ Hom_M(c ⊙ₗ m, n) ≃ Hom_C(c, Hom(m, n))`. So `Hom(m, n)` is also the internal
Hom from `op n` to `op m`.

See more: standard notion (the adjunction of internal Homs, Etingof, Gelaki, Nikshych and Ostrik, Tensor Categories, (7.21), and the adjunction between the actions of an object and of its dual)
Convention: the left dual `ᘁc` of `c` has the evaluation `c ⊗ ᘁc ⟶ 𝟙_ C`. -/
noncomputable def oppositeAdjunction [HasInternalHom C M] (n : M) :
    MonoidalRightAction.actionLeft C (op n) ⊣ (internalHomBifunctor C M).flip.obj n :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun c m => (opEquiv _ m).trans
        (((TensorCat.actionLeftAdjunction M (ᘁc : C) c).homEquiv m.unop n).symm.trans
          ((internalHomAdjunction C m.unop).homEquiv c n))
      homEquiv_naturality_left_symm := fun {c _ m} f g => Quiver.Hom.unop_inj
        ((congrArg ((TensorCat.actionLeftAdjunction M (ᘁc : C) c).homEquiv m.unop n)
          ((internalHomAdjunction C m.unop).homEquiv_naturality_left_symm f g)).trans
            (homEquiv_mate f _))
      homEquiv_naturality_right := fun {c _ m} f g =>
        (congrArg ((internalHomAdjunction C m.unop).homEquiv c n)
          ((TensorCat.actionLeftAdjunction M (ᘁc : C) c).homEquiv_naturality_left_symm g.unop
            f.unop)).trans (homEquiv_conjugate _ _ ((curriedAction C M).flip.map g.unop) _) }

end Published2.InternalHom
