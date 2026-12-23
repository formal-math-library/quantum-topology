/-
The categories of 1-morphisms out of an object as a pseudofunctor.
-/
import Canon.Lemmas.TensorCat.Suspension.RegularHom
import Canon.Published2.HomModule.Action

/-!
# The pseudofunctor `Hom(a, -)`

For an object `a` of a linear 2-category the categories `Hom(a, b)` are module categories over
`Hom(a, a)`. Composition with a 1-morphism from `b` to `c` is a module functor from `Hom(a, b)` to
`Hom(a, c)`.

* `Published2.HomModule.homPseudofunctor k a`: the pseudofunctor `Hom(a, -)`.
-/

namespace Published2.HomModule

open CategoryTheory MonoidalOpposite Bicategory

universe w w' v u

variable (k : Type w) [Field k] {B : Type u} [Bicategory.{w', v} B] [∀ a b : B, Preadditive (a ⟶ b)]
  [∀ a b : B, Linear k (a ⟶ b)] [LocallyLinear k B] (a : B)
  [∀ b : B, TensorCat.IsFiniteAbelian k (a ⟶ b)] [∀ b : B, TensorCat.IsSemisimple (a ⟶ b)]

/-- The module functor `f ∘ -` from `Hom(a, b)` to `Hom(a, c)`. -/
private def postcompHom {b c : B} (f : b ⟶ c) : homModule k a b ⟶ homModule k a c :=
  SemisimpleModuleCat.homMk (M := homModule k a b) (N := homModule k a c) (postcomp a f)
    (fun m x => α_ (unmop x) m f)
    (fun m _ _ η => Bicategory.associator_naturality_left (Quiver.Hom.unmop η) m f)
    (fun θ x => Bicategory.associator_naturality_middle (unmop x) θ f)
    (fun m x y => (Bicategory.pentagon (unmop y) (unmop x) m f).symm)
    (fun m => (Bicategory.leftUnitor_whiskerRight m f).symm)
    (fun η θ r => (LocallyLinear.add_whiskerRight k η (r • θ) f).trans
      (congrArg _ (LocallyLinear.smul_whiskerRight r θ f)))

/-- The pseudofunctor `Hom(a, -)` from a linear 2-category to the finite semisimple module
categories of `Hom(a, a)`: an object `b` goes to `Hom(a, b)` and a 1-morphism `f` to the module
functor `f ∘ -`.

See more: douglas-reutter-fusion-2-categories-4-manifolds p.29
Convention: only the categories `Hom(a, b)` are assumed to be finite semisimple, not the whole 2-category. -/
def homPseudofunctor : B ⥤ᵖ SemisimpleModuleCat.{w', v} k (endCat k a) where
  obj b := homModule k a b
  map f := postcompHom k a f
  map₂ {_ _ f g} η := SemisimpleModuleCat.hom₂Mk (F := postcompHom k a f) (G := postcompHom k a g)
    ((postcomposing a _ _).map η)
    fun m x => Bicategory.associator_naturality_right (unmop x) m η
  mapId b := TensorCat.Suspension.homIsoMk (F := postcompHom k a (𝟙 b)) (G := 𝟙 (homModule k a b))
    (rightUnitorNatIso a b) fun m x =>
      (Category.comp_id _).trans (Bicategory.rightUnitor_comp (unmop x) m)
  mapComp f g := TensorCat.Suspension.homIsoMk (F := postcompHom k a (f ≫ g))
    (G := postcompHom k a f ≫ postcompHom k a g) (associatorNatIsoLeft _ f g).symm fun m x =>
      Bicategory.pentagon_inv_hom_hom_hom_inv (unmop x) m f g
  map₂_whisker_left f g h η := Subtype.ext (NatTrans.ext (funext fun (m : a ⟶ _) =>
    show m ◁ f ◁ η = (α_ m f g).inv ≫ (m ≫ f) ◁ η ≫ (α_ m f h).hom by simp))
  map₂_whisker_right {_ _ _ f g} η h := Subtype.ext (NatTrans.ext (funext fun (m : a ⟶ _) =>
    show m ◁ η ▷ h = (α_ m f h).inv ≫ (m ◁ η) ▷ h ≫ (α_ m g h).hom by simp))
  map₂_associator f g h := Subtype.ext (NatTrans.ext (funext fun (m : a ⟶ _) =>
    show m ◁ (α_ f g h).hom = (α_ m (f ≫ g) h).inv ≫ (α_ m f g).inv ▷ h ≫ 𝟙 _ ≫
      (α_ (m ≫ f) g h).hom ≫ (α_ m f (g ≫ h)).hom by simp))
  map₂_left_unitor f := Subtype.ext (NatTrans.ext (funext fun (m : a ⟶ _) =>
    show m ◁ (λ_ f).hom = (α_ m (𝟙 _) f).inv ≫ (ρ_ m).hom ▷ f ≫ 𝟙 _ by simp))
  map₂_right_unitor f := Subtype.ext (NatTrans.ext (funext fun (m : a ⟶ _) =>
    show m ◁ (ρ_ f).hom = (α_ m f (𝟙 _)).inv ≫ (ρ_ (m ≫ f)).hom ≫ 𝟙 _ by simp))

end Published2.HomModule
