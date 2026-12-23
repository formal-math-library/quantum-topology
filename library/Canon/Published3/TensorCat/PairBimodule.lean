/-
A right module category over a product of two monoidal categories is a bimodule category.
-/
import Canon.Lemmas.Links3.TensorCat.ExchangeAction
import Canon.PrTensor.Central
import Canon.TensorCat.Bimodule
import Mathlib.CategoryTheory.Monoidal.Action.Opposites

/-!
# The bimodule category of a right module category over a product

Let a product `C × D` of monoidal categories act on `M` from the right. Each factor acts through
its inclusion, `C` by `m ⊙ᵣ (c, 𝟙)` and `D` by `m ⊙ᵣ (𝟙, d)`. A right action of `C` is a left
action of `C` with its tensor product reversed, and the two actions commute because `(c, 𝟙)` and
`(𝟙, d)` do in `C × D`. So `M` is a bimodule category.

* `Published3.TensorCat.pairBimodule`: this bimodule category.
-/

namespace Published3.TensorCat

open CategoryTheory MonoidalCategory MonoidalRightAction _root_.TensorCat

open scoped MonoidalLeftAction

universe v u

variable (C D M : Type u) [Category.{v} C] [MonoidalCategory C] [Category.{v} D]
  [MonoidalCategory D] [Category.{v} M] [MonoidalRightAction (C × D) M]

attribute [local instance] endofunctorMonoidalCategory PrTensor.sectLMonoidal
  PrTensor.sectRMonoidal

/-- The left action `mop c ⊙ₗ m = m ⊙ᵣ (c, 𝟙)` of the first factor with its tensor product
reversed. -/
@[instance_reducible]
def pairLeftAction : MonoidalLeftAction Cᴹᵒᵖ M :=
  letI : MonoidalRightAction C M :=
    actionOfMonoidalFunctorToEndofunctor (Prod.sectL C (𝟙_ D) ⋙ curriedAction (C × D) M)
  MonoidalLeftAction.monoidalOppositeLeftAction C M

/-- The right action `m ⊙ᵣ d = m ⊙ᵣ (𝟙, d)` of the second factor. -/
@[instance_reducible]
def pairRightAction : MonoidalRightAction D M :=
  actionOfMonoidalFunctorToEndofunctor (Prod.sectR (𝟙_ C) D ⋙ curriedAction (C × D) M)

variable {C D} in
/-- The isomorphism `(c, 𝟙) ⊗ (𝟙, d) ≅ (𝟙, d) ⊗ (c, 𝟙)`: both sides are `(c, d)` up to
unitors. -/
def factorExchange (c : C) (d : D) :
    ((c, 𝟙_ D) : C × D) ⊗ (𝟙_ C, d) ≅ (𝟙_ C, d) ⊗ (c, 𝟙_ D) :=
  Iso.prod (ρ_ c ≪≫ (λ_ c).symm) (λ_ d ≪≫ (ρ_ d).symm)

variable {C D} in
/-- The isomorphism `(c, 𝟙) ⊗ (𝟙, d) ≅ (𝟙, d) ⊗ (c, 𝟙)` is natural. -/
theorem factorExchange_natural {c c' : C} (f : c ⟶ c') {d d' : D} (h : d ⟶ d') :
    (Prod.mkHom f (𝟙 (𝟙_ D)) ⊗ₘ Prod.mkHom (𝟙 (𝟙_ C)) h) ≫ (factorExchange c' d').hom =
      (factorExchange c d).hom ≫ (Prod.mkHom (𝟙 (𝟙_ C)) h ⊗ₘ Prod.mkHom f (𝟙 (𝟙_ D))) := by
  ext <;> simp [factorExchange]

/-- The unit isomorphism of the first factor is that of the product. -/
private theorem pairLeftAction_unit (m : M) :
    letI := pairLeftAction C D M
    (λₗ[Cᴹᵒᵖ] m).hom = (ρᵣ[C × D] m).hom :=
  (congrArg (· ≫ _) (actionHomRight_id (𝟙_ (C × D)) m)).trans (Category.id_comp _)

/-- The unit isomorphism of the second factor is that of the product. -/
private theorem pairRightAction_unit (m : M) :
    letI := pairRightAction C D M
    (ρᵣ[D] m).hom = (ρᵣ[C × D] m).hom :=
  (congrArg (· ≫ _) (actionHomRight_id (𝟙_ (C × D)) m)).trans (Category.id_comp _)

/-- A right module category `M` over a product `C × D` of monoidal categories, as a **bimodule
category**: `C` with its tensor product reversed acts from the left by
`mop c ⊙ₗ m = m ⊙ᵣ (c, 𝟙)`, and `D` acts from the right by `m ⊙ᵣ d = m ⊙ᵣ (𝟙, d)`. The middle
associator `(m ⊙ᵣ (c, 𝟙)) ⊙ᵣ (𝟙, d) ≅ (m ⊙ᵣ (𝟙, d)) ⊙ᵣ (c, 𝟙)` is the isomorphism
`(c, 𝟙) ⊗ (𝟙, d) ≅ (𝟙, d) ⊗ (c, 𝟙)`, acting on `m`, between the associators of the given action.

Convention: a module category over the Deligne–Kelly product `C ⊠ D` is one over `C × D` by restriction to the objects `c ⊠ d`; nothing linear is used. The category that the sources call `A` is `Cᴹᵒᵖ`.

See more: bzbj-integrating-quantum-groups p.24
See more: egno-tensor-categories p.153 -/
@[instance_reducible]
def pairBimodule :
    letI := pairLeftAction C D M
    letI := pairRightAction C D M
    BimoduleCategory Cᴹᵒᵖ D M :=
  letI := pairLeftAction C D M
  letI := pairRightAction C D M
  { middleAssocIso := fun c m d => exchangeAct (factorExchange c.unmop d) m
    middleAssocIso_hom_naturality := fun f g h => by
      have e := exchangeAct_natural _ _ (factorExchange_natural f.unmop h) g
      simp only [MonoidalRightAction.actionHom_def] at e ⊢
      exact e
    pentagon_left := fun c c' m d => by
      refine exchangeAct_tensor_left (factorExchange c'.unmop d) (factorExchange c.unmop d)
        (factorExchange (c'.unmop ⊗ c.unmop) d) (δ := Prod.mkHom (𝟙 _) (λ_ (𝟙_ D)).inv) ?_ m
      ext <;> simp [factorExchange]; monoidal
    pentagon_right := fun c m d d' => by
      refine exchangeAct_tensor_right (factorExchange c.unmop d) (factorExchange c.unmop d')
        (factorExchange c.unmop (d ⊗ d')) (δ := Prod.mkHom (λ_ (𝟙_ C)).inv (𝟙 _)) ?_ m
      ext <;> simp [factorExchange]
    triangle_left := fun m d => by
      rw [pairLeftAction_unit, pairLeftAction_unit]
      exact exchangeAct_unit_left (factorExchange (𝟙_ C) d)
        (by ext <;> simp [factorExchange, unitors_equal, unitors_inv_equal]) m
    triangle_right := fun c m => by
      rw [pairRightAction_unit, pairRightAction_unit]
      exact exchangeAct_unit_right (factorExchange c.unmop (𝟙_ D))
        (by ext <;> simp [factorExchange, unitors_equal]) m }

end Published3.TensorCat
