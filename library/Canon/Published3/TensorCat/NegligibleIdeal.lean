import Canon.TensorCat.NegligibleIdeal

/-!
# The negligible morphisms of a trace

A trace on a linear monoidal category gives a linear form on the endomorphisms of every object, with
`tr (f ≫ g) = tr (g ≫ f)`. A morphism is negligible when it has trace zero with every morphism in
the opposite direction. The quotient by the negligible morphisms is the usual source of semisimple
tensor categories: the trace of the category of tangles gives the categories of orthogonal and
symplectic type.

## Main definition

* `Published3.negligibleIdeal tr h`: the tensor ideal of the negligible morphisms. The quotient by
  it is `CategoryTheory.TensorIdeal.Quotient`.
-/

universe w' w v u

namespace Published3

open CategoryTheory

/-- The **tensor ideal of the negligible morphisms** of a trace `tr` on a linear monoidal category.
A morphism `f : X ⟶ Y` is negligible when `tr (f ≫ g) = 0` for every `g : Y ⟶ X`. The ideal is the
largest one that consists of negligible morphisms: its members are the morphisms `f` for which every
multiple `W ◁ f ▷ Z` is negligible. When a trace can be computed by closing the strands one after
another, as the trace of tangles can, every negligible morphism is a member.

See more: tuba-wenzl-braided p.27
Convention: the category is any linear monoidal category and the trace any family of linear maps `tr X` from the endomorphisms of `X` to a vector space with `tr (f ≫ g) = tr (g ≫ f)`; negligible morphisms with a multiple that is not negligible, which the trace of the source does not have, are left out. -/
def negligibleIdeal {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C]
    [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
    {M : Type w'} [AddCommGroup M] [Module k M] (tr : ∀ X : C, (X ⟶ X) →ₗ[k] M)
    (h : ∀ {X Y : C} (f : X ⟶ Y) (g : Y ⟶ X), tr X (f ≫ g) = tr Y (g ≫ f)) :
    TensorIdeal k C :=
  TensorIdeal.ofTrace tr h

end Published3
