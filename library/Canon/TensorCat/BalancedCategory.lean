/-
The category of balanced functors and balanced transformations, its isomorphisms, and the
action functors as balanced functors.
-/
import Canon.TensorCat.Balanced

/-!
# The category of balanced functors

The `C`-balanced functors `M × N → L` are the objects of a category whose morphisms are the
`C`-balanced transformations: identities and composites of balanced transformations are
balanced.

* `TensorCat.BalancedFunctor.category`: the category structure.
* `TensorCat.BalancedFunctor.isoMk`, `TensorCat.BalancedFunctor.functorIso`: an isomorphism
  in this category is a natural isomorphism of the underlying functors of two variables
  that commutes with the balancings; the inverse transformation then commutes with them as
  well.
* `TensorCat.BalancedFunctor.ofLeftAction`, `TensorCat.BalancedFunctor.ofRightAction`: a
  monoidal category `C` that acts on `N` from the left also acts on itself from the right,
  by the tensor product, and the action `C × N → N` is then a `C`-balanced functor, with
  the associator of the action as balancing; likewise for a right action `M × C → M`.
  These are the balanced functors that exhibit the unit laws `C ⊠_C N ≃ N` and
  `M ⊠_C C ≃ M` of the relative Deligne tensor product.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction

universe w v u

namespace BalancedFunctor

section category

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
variable {M : Type u} [Category.{v} M] [Preadditive M] [Linear k M] [MonoidalRightAction C M]
variable {N : Type u} [Category.{v} N] [Preadditive N] [Linear k N] [MonoidalLeftAction C N]
variable {L : Type u} [Category.{v} L] [Preadditive L] [Linear k L]

/-- Balanced functors and balanced transformations form a category. -/
instance category : Category (BalancedFunctor k C M N L) where
  Hom := Hom
  id F := { natTrans := 𝟙 F.functor, comm := fun m c n => by simp }
  comp η θ :=
    { natTrans := η.natTrans ≫ θ.natTrans
      comm := fun m c n => by
        simp only [NatTrans.comp_app, ← Category.assoc, η.comm]
        simp only [Category.assoc, θ.comm] }

end category

section isoMk

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  {M : Type u} [Category.{v} M] [Preadditive M] [Linear k M] [MonoidalRightAction C M]
  {N : Type u} [Category.{v} N] [Preadditive N] [Linear k N] [MonoidalLeftAction C N]
  {L : Type u} [Category.{v} L] [Preadditive L] [Linear k L]

/-- An isomorphism of balanced functors from a natural isomorphism of the underlying
functors of two variables whose forward direction commutes with the balancings. -/
def isoMk {F G : BalancedFunctor k C M N L} (e : F.functor ≅ G.functor)
    (comm : ∀ (m : M) (c : C) (n : N),
      (F.balancing m c n).hom ≫ (e.hom.app m).app (c ⊙ₗ n) =
        (e.hom.app (m ⊙ᵣ c)).app n ≫ (G.balancing m c n).hom) : F ≅ G where
  hom := { natTrans := e.hom, comm := comm }
  inv :=
    { natTrans := e.inv
      comm := fun m c n => by
        have h := comm m c n
        have h1 : (e.inv.app (m ⊙ᵣ c)).app n ≫ (e.hom.app (m ⊙ᵣ c)).app n = 𝟙 _ := by
          rw [← NatTrans.comp_app, ← NatTrans.comp_app, e.inv_hom_id]; rfl
        have h2 : (e.hom.app m).app (c ⊙ₗ n) ≫ (e.inv.app m).app (c ⊙ₗ n) = 𝟙 _ := by
          rw [← NatTrans.comp_app, ← NatTrans.comp_app, e.hom_inv_id]; rfl
        calc (G.balancing m c n).hom ≫ (e.inv.app m).app (c ⊙ₗ n)
            = ((e.inv.app (m ⊙ᵣ c)).app n ≫ (e.hom.app (m ⊙ᵣ c)).app n) ≫
                (G.balancing m c n).hom ≫ (e.inv.app m).app (c ⊙ₗ n) := by
              rw [h1, Category.id_comp]
          _ = (e.inv.app (m ⊙ᵣ c)).app n ≫ (F.balancing m c n).hom ≫
                ((e.hom.app m).app (c ⊙ₗ n) ≫ (e.inv.app m).app (c ⊙ₗ n)) := by
              simp only [Category.assoc]
              rw [← reassoc_of% h]
          _ = (e.inv.app (m ⊙ᵣ c)).app n ≫ (F.balancing m c n).hom := by
              rw [h2, Category.comp_id] }
  hom_inv_id := by
    apply Hom.ext
    exact e.hom_inv_id
  inv_hom_id := by
    apply Hom.ext
    exact e.inv_hom_id

/-- The natural transformation underlying the forward direction of `isoMk e comm` is the
forward direction of `e`. -/
theorem isoMk_hom_natTrans {F G : BalancedFunctor k C M N L} (e : F.functor ≅ G.functor)
    (comm : ∀ (m : M) (c : C) (n : N),
      (F.balancing m c n).hom ≫ (e.hom.app m).app (c ⊙ₗ n) =
        (e.hom.app (m ⊙ᵣ c)).app n ≫ (G.balancing m c n).hom) :
    (isoMk e comm).hom.natTrans = e.hom := rfl

/-- The natural isomorphism of functors of two variables underlying an isomorphism of
balanced functors. -/
def functorIso {F G : BalancedFunctor k C M N L} (φ : F ≅ G) : F.functor ≅ G.functor where
  hom := φ.hom.natTrans
  inv := φ.inv.natTrans
  hom_inv_id := congrArg Hom.natTrans φ.hom_inv_id
  inv_hom_id := congrArg Hom.natTrans φ.inv_hom_id

end isoMk

end BalancedFunctor

section

variable (k : Type w) [Field k] (C : Type u) [Category.{v} C] [MonoidalCategory C]
variable [Preadditive C] [Linear k C]

namespace BalancedFunctor

/-- The left action of `C` on `N`, `(c, n) ↦ c ⊙ₗ n`, as a `C`-balanced functor from
`C × N` to `N`, where `C` acts on itself from the right by the tensor product: the
balancing `(c ⊗ c') ⊙ₗ n ≅ c ⊙ₗ (c' ⊙ₗ n)` is the associator of the action. The action is
assumed right exact and linear in each variable. -/
def ofLeftAction (N : Type u) [Category.{v} N] [Preadditive N] [Linear k N]
    [MonoidalLeftAction C N]
    (h : IsRightExactBilinear k (MonoidalLeftAction.curriedAction C N)) :
    BalancedFunctor k C C N N where
  functor := MonoidalLeftAction.curriedAction C N
  isRightExactBilinear := h
  balancing c c' n := αₗ c c' n
  balancing_naturality {c₁ c₂ c₃ c₄ n n'} f g h := by
    change (f ⊗ₘ g) ⊵ₗ n ≫ (c₂ ⊗ c₄) ⊴ₗ h ≫ (αₗ c₂ c₄ n').hom =
      (αₗ c₁ c₃ n).hom ≫ f ⊵ₗ (c₃ ⊙ₗ n) ≫ c₂ ⊴ₗ (g ⊙ₗₘ h)
    rw [← Category.assoc, ← MonoidalLeftAction.actionHom_def,
      MonoidalLeftAction.actionAssocIso_hom_naturality, MonoidalLeftAction.actionHom_def]
  pentagon c c' c'' n := by
    change (α_ c c' c'').inv ⊵ₗ n ≫ (αₗ (c ⊗ c') c'' n).hom ≫ (αₗ c c' (c'' ⊙ₗ n)).hom =
      (αₗ c (c' ⊗ c'') n).hom ≫ c ⊴ₗ (αₗ c' c'' n).hom
    rw [← MonoidalLeftAction.associator_actionHom,
      MonoidalLeftAction.inv_hom_actionHomLeft_assoc]
  triangle c n := by
    change (αₗ c (𝟙_ C) n).hom ≫ c ⊴ₗ (λₗ n).hom = (ρ_ c).hom ⊵ₗ n
    simp

/-- The right action of `C` on `M`, `(m, c) ↦ m ⊙ᵣ c`, as a `C`-balanced functor from
`M × C` to `M`, where `C` acts on itself from the left by the tensor product: the
balancing `(m ⊙ᵣ c) ⊙ᵣ c' ≅ m ⊙ᵣ (c ⊗ c')` is the inverse associator of the action. The
action is assumed right exact and linear in each variable. -/
def ofRightAction (M : Type u) [Category.{v} M] [Preadditive M] [Linear k M]
    [MonoidalRightAction C M]
    (h : IsRightExactBilinear k (MonoidalRightAction.curriedAction C M)) :
    BalancedFunctor k C M C M where
  functor := (MonoidalRightAction.curriedAction C M).flip
  isRightExactBilinear := ⟨h.2, h.1⟩
  balancing m c c' := (αᵣ m c c').symm
  balancing_naturality {m₁ m₂ c₁ c₂ c₃ c₄} f g h := by
    change (f ⊙ᵣₘ g) ⊵ᵣ c₃ ≫ (m₂ ⊙ᵣ c₂) ⊴ᵣ h ≫ (αᵣ m₂ c₂ c₄).inv =
      (αᵣ m₁ c₁ c₃).inv ≫ f ⊵ᵣ (c₁ ⊗ c₃) ≫ m₂ ⊴ᵣ (g ⊗ₘ h)
    rw [← Category.assoc, ← MonoidalRightAction.actionHom_def,
      ← MonoidalRightAction.actionHom_def, Iso.comp_inv_eq, Category.assoc,
      MonoidalRightAction.actionAssocIso_hom_naturality, Iso.inv_hom_id_assoc]
  pentagon m c c' c'' := by
    change (αᵣ m c c').hom ⊵ᵣ c'' ≫ (αᵣ (m ⊙ᵣ c) c' c'').inv ≫ (αᵣ m c (c' ⊗ c'')).inv =
      (αᵣ m (c ⊗ c') c'').inv ≫ m ⊴ᵣ (α_ c c' c'').hom
    rw [Iso.eq_inv_comp, ← Category.assoc, ← MonoidalRightAction.actionHom_associator]
    simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id]
  triangle m c := by
    change (αᵣ m (𝟙_ C) c).inv ≫ m ⊴ᵣ (λ_ c).hom = (ρᵣ m).hom ⊵ᵣ c
    simp

end BalancedFunctor

end

end TensorCat
