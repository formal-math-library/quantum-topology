import Canon.TensorCat.GappedBoundary.Excitation
import Mathlib.CategoryTheory.Monoidal.Action.LinearFunctor

/-!
# The boundary excitation of a module functor

Let a monoidal category `C` act on a linear category `M`, and let `F : M ⥤ M` be a module functor.
The morphisms from `a` to `F b` are the states of an excitation on the boundary `M` of the
Levin–Wen model of `C`, with the label `a` before it and `b` after it. In string diagrams `F` is a
line that ends at the excitation, and a string `x` of the bulk passes it by the module structure
of `F`.

## Main definitions

* `Published2.BoundaryExcitation.ofModuleFunctor k C F`: this excitation.
-/

namespace Published2.BoundaryExcitation

open CategoryTheory MonoidalCategory MonoidalLeftAction TensorCat Functor.LaxLeftLinear

universe w v u v₂ u₂

variable (k : Type w) [Field k] (C : Type u) [Category.{v} C] [MonoidalCategory C]
  {M : Type u₂} [Category.{v₂} M] [Preadditive M] [Linear k M] [MonoidalLeftAction C M]
  [h : Fact (∀ (x : C) (a b : M), IsLinearMap k fun e : a ⟶ b => x ⊴ₗ e)] [IsLocallyFinite k M]

/-- The **boundary excitation of a module functor** `F`: its states with the label `a` before and
`b` after it are the morphisms `a ⟶ F b`. The string `x` sends such a morphism `e` to the composite
`x ⊙ a ⟶ x ⊙ F b ⟶ F (x ⊙ b)` of `x ⊙ e` and the structure morphism of `F`.

See more: kitaev-kong-models-gapped-boundaries p.14
Convention: the spaces are those of all objects `a` and `b`, not only the chosen simple ones; the source's functors are unitary, here no inner product is part of `F`. -/
def ofModuleFunctor (F : M ⥤ M) [F.Additive] [F.Linear k] [F.LeftLinear C] :
    TensorCat.BoundaryExcitation k C M where
  obj a b := ModuleCat.of k (a ⟶ F.obj b)
  finite a b := IsLocallyFinite.finite_hom a (F.obj b)
  mapLeft {a a'} b := LinearMap.mk₂ k (fun (f : a' ⟶ a) (e : a ⟶ F.obj b) => f ≫ e) (by simp)
    (by simp) (by simp) (by simp)
  mapRight a {b b'} := LinearMap.mk₂ k (fun (f : b ⟶ b') (e : a ⟶ F.obj b) => e ≫ F.map f)
    (by simp) (by simp) (by simp) (by simp)
  strip x a b := Linear.rightComp k (x ⊙ₗ a) (μₗ F x b) ∘ₗ (h.out x a (F.obj b)).mk' _
  mapLeft_id _ _ e := Category.id_comp e
  mapLeft_comp _ f g e := Category.assoc f g e
  mapRight_id a b e := by
    change e ≫ F.map (𝟙 b) = e
    simp
  mapRight_comp a {b b' b''} f g e := by
    change e ≫ F.map (f ≫ g) = (e ≫ F.map f) ≫ F.map g
    simp
  mapRight_mapLeft f g e := Category.assoc f e (F.map g)
  strip_mapLeft x {a a'} b f e := by
    change x ⊴ₗ (f ≫ e) ≫ μₗ F x b = x ⊴ₗ f ≫ x ⊴ₗ e ≫ μₗ F x b
    simp
  strip_mapRight x a {b b'} f e := by
    change x ⊴ₗ (e ≫ F.map f) ≫ μₗ F x b' = (x ⊴ₗ e ≫ μₗ F x b) ≫ F.map (x ⊴ₗ f)
    simp
  strip_slide {x y} g a b e := by
    change (x ⊴ₗ e ≫ μₗ F x b) ≫ F.map (g ⊵ₗ b) = g ⊵ₗ a ≫ y ⊴ₗ e ≫ μₗ F y b
    rw [Category.assoc, ← μₗ_naturality_left, action_exchange_assoc]
  strip_tensor x y a b e := by
    change (x ⊗ y) ⊴ₗ e ≫ μₗ F (x ⊗ y) b =
      (αₗ x y a).hom ≫ (x ⊴ₗ (y ⊴ₗ e ≫ μₗ F y b) ≫ μₗ F x (y ⊙ₗ b)) ≫ F.map (αₗ x y b).inv
    simp
  strip_unit a b e := by
    change 𝟙_ C ⊴ₗ e ≫ μₗ F (𝟙_ C) b = (λₗ a).hom ≫ e ≫ F.map (λₗ b).inv
    simp

end Published2.BoundaryExcitation
