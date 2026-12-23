import Canon.Published2.TambaraStructure
import Canon.TensorCat.GappedBoundary.Excitation
import Mathlib.CategoryTheory.Monoidal.Discrete
import Mathlib.CategoryTheory.Yoneda

/-!
# Tests for Tambara modules

* Examples: the morphisms of a module category, and the boundary excitations of a Levin–Wen model.
* Over a point the Tambara modules of a monoid are the sets on which it acts.
* A set over `0` alone is no Tambara module for the addition of natural numbers.
* The unit of `C` acts in only one way, and `x ⊗ y` acts as `y` and then `x` do: two Tambara module
  structures that agree at `x` and `y` agree at `x ⊗ y`. On the morphisms of a module category, a
  structure is determined by the images of the identities.
-/

namespace Published2.TambaraStructure.Test

open CategoryTheory MonoidalCategory MonoidalLeftAction Opposite TensorCat

universe v₁ u₁ v₂ u₂ v₃ u₃ w

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] {M : Type u₂} [Category.{v₂} M]
  [MonoidalLeftAction C M] {N : Type u₃} [Category.{v₃} N] [MonoidalLeftAction C N]

/-- Example: the morphisms of a module category are a Tambara module, on which `x` acts by
`f ↦ x ⊙ f`. -/
def hom : TambaraStructure C (coyoneda : Mᵒᵖ ⥤ M ⥤ Type v₂) where
  act x _ _ f := x ⊴ₗ f
  act_map_left x _ _ f _ e := actionHomRight_comp x f e
  act_map_right x _ _ _ g e := actionHomRight_comp x e g
  act_slide h a b e := action_exchange h e
  act_tensor x y a b e := by
    change (x ⊗ y) ⊴ₗ e ≫ (αₗ x y b).hom = (αₗ x y a).hom ≫ x ⊴ₗ y ⊴ₗ e
    simp
  act_unit {a b} e := by
    change 𝟙_ C ⊴ₗ e ≫ (λₗ b).hom = (λₗ a).hom ≫ e
    simp

/-- On the morphisms of a module category, every structure is determined by the images of the
identities. -/
theorem act_hom_eq (T : TambaraStructure C (coyoneda : Mᵒᵖ ⥤ M ⥤ Type v₂)) (x : C) {a b : M}
    (f : a ⟶ b) : T.act x (a := a) (b := b) f = x ⊴ₗ f ≫ T.act x (𝟙 b) :=
  (congrArg (T.act x) (Category.comp_id f)).symm.trans (T.act_map_left x f (𝟙 b))

/-- The trivial action of a monoid on a point. -/
@[instance_reducible]
def pointAction (G : Type w) [Monoid G] : MonoidalLeftAction (Discrete G) (Discrete PUnit.{1}) where
  actionObj _ b := b
  actionHomLeft _ b := 𝟙 b
  actionHomRight _ _ _ f := f
  actionAssocIso _ _ b := Iso.refl b
  actionUnitIso b := Iso.refl b

attribute [local instance] pointAction in
/-- Over a point, on which a monoid `G` acts trivially, the Tambara modules are the sets with an
action of `G`. -/
def pointEquiv (G : Type w) [Monoid G] (S : Type w) :
    TambaraStructure (Discrete G) ((Functor.const (Discrete PUnit.{1})ᵒᵖ).obj
      ((Functor.const (Discrete PUnit.{1})).obj S)) ≃ MulAction G S where
  toFun T :=
    { smul g s := T.act ⟨g⟩ (a := ⟨⟨⟩⟩) (b := ⟨⟨⟩⟩) s
      one_smul s := T.act_unit (a := ⟨⟨⟩⟩) (b := ⟨⟨⟩⟩) s
      mul_smul g h s := T.act_tensor ⟨g⟩ ⟨h⟩ (a := ⟨⟨⟩⟩) (b := ⟨⟨⟩⟩) s }
  invFun h :=
    { act x _ _ s := h.toSMul.smul x.as s
      act_map_left _ _ _ _ _ _ := rfl
      act_map_right _ _ _ _ _ _ := rfl
      act_slide {x y} f _ _ s := by
        obtain rfl : x = y := Discrete.ext (Discrete.eq_of_hom f)
        rfl
      act_tensor x y _ _ s := h.mul_smul x.as y.as s
      act_unit s := h.one_smul s }

/-- Non-example: for the addition of natural numbers, a profunctor with an element over `0` and none
over `1` is no Tambara module. -/
theorem isEmpty_overZero :
    IsEmpty (TambaraStructure (Discrete (Multiplicative ℕ))
      ((Functor.const (Discrete (Multiplicative ℕ))ᵒᵖ).obj
        (Discrete.functor fun n : Multiplicative ℕ => PLift (n = 1)))) :=
  ⟨fun T => absurd (T.act ⟨.ofAdd 1⟩ (a := ⟨1⟩) (b := ⟨1⟩) ⟨rfl⟩).down (by decide)⟩

/-- The unit of `C` acts in only one way on a profunctor. -/
theorem act_unit_unique {P : Mᵒᵖ ⥤ N ⥤ Type w} (T T' : TambaraStructure C P) {a : M} {b : N}
    (e : (P.obj (op a)).obj b) : T.act (𝟙_ C) e = T'.act (𝟙_ C) e :=
  ((P.obj (op (𝟙_ C ⊙ₗ a))).mapIso (λₗ b)).toEquiv.injective
    ((T.act_unit e).trans (T'.act_unit e).symm)

/-- The action of `x ⊗ y` is determined by the actions of `x` and of `y`. -/
theorem act_tensor_unique {P : Mᵒᵖ ⥤ N ⥤ Type w} (T T' : TambaraStructure C P) {x y : C}
    (hx : ∀ {a : M} {b : N} (e : (P.obj (op a)).obj b), T.act x e = T'.act x e)
    (hy : ∀ {a : M} {b : N} (e : (P.obj (op a)).obj b), T.act y e = T'.act y e) {a : M} {b : N}
    (e : (P.obj (op a)).obj b) : T.act (x ⊗ y) e = T'.act (x ⊗ y) e :=
  ((P.obj (op ((x ⊗ y) ⊙ₗ a))).mapIso (αₗ x y b)).toEquiv.injective <| by
    refine (T.act_tensor x y e).trans (Eq.trans ?_ (T'.act_tensor x y e).symm)
    rw [hy, hx]

/-- The profunctor of a boundary excitation. -/
def excitationProfunctor {k : Type*} [Field k] [Preadditive M] [Linear k M]
    (E : BoundaryExcitation k C M) : Mᵒᵖ ⥤ M ⥤ Type v₂ where
  obj a :=
    { obj b := E.obj a.unop b
      map g := ↾(E.mapRight a.unop g)
      map_id b := by ext e; exact E.mapRight_id _ b e
      map_comp g h := by ext e; exact E.mapRight_comp _ g h e }
  map f :=
    { app b := ↾(E.mapLeft b f.unop)
      naturality b b' g := by ext e; exact (E.mapRight_mapLeft f.unop g e).symm }
  map_id a := by ext b e; exact E.mapLeft_id _ b e
  map_comp f g := by ext b e; exact E.mapLeft_comp b g.unop f.unop e

/-- A boundary excitation is a Tambara module: the bulk strings act by the strips. -/
def ofExcitation {k : Type*} [Field k] [Preadditive M] [Linear k M]
    (E : BoundaryExcitation k C M) : TambaraStructure C (excitationProfunctor E) where
  act x a b e := E.strip x a b e
  act_map_left x _ _ f b e := E.strip_mapLeft x b f e
  act_map_right x a _ _ g e := E.strip_mapRight x a g e
  act_slide h a b e := E.strip_slide h a b e
  act_tensor x y a b e := by
    have h (e : E.obj a b) : E.mapRight _ (αₗ x y b).hom (E.strip (x ⊗ y) a b e) =
        E.mapLeft _ (αₗ x y a).hom (E.strip x _ _ (E.strip y a b e)) := by
      rw [E.strip_tensor, E.mapRight_mapLeft, ← E.mapRight_comp, Iso.inv_hom_id, E.mapRight_id]
    exact h e
  act_unit {a b} e := by
    have h (e : E.obj a b) :
        E.mapRight _ (λₗ b).hom (E.strip (𝟙_ C) a b e) = E.mapLeft _ (λₗ a).hom e := by
      rw [E.strip_unit, E.mapRight_mapLeft, ← E.mapRight_comp, Iso.inv_hom_id, E.mapRight_id]
    exact h e

end Published2.TambaraStructure.Test
