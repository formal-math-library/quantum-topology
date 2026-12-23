/-
E_n-monoidal infinity-categories as diagrams on the n-fold simplex category.
-/
import Canon.InfinityCat.DeltaMonoidal

/-!
# `E_n`-monoidal infinity-categories as diagrams

An infinity-category with `n` compatible tensor products can be given as a functor from the opposite
of the `n`-fold simplex category `Δⁿ` to infinity-categories that satisfies Segal's condition: its
value at `([i₁], …, [iₙ])` is the product of `i₁ ⋯ iₙ` copies of its value at `([1], …, [1])`.

The same structure given by a coCartesian fibration over the nerve of `(Δⁿ)ᵒᵖ` is
`InfinityCat.IsDeltaMonoidal`.

## Main definitions

* `Published3.EnMonoidalDiagram.segalMap`: the Segal maps of a diagram on `(Δⁿ)ᵒᵖ`.
* `Published3.IsEnMonoidalDiagram`: the diagram is an `E_n`-monoidal infinity-category.
-/

universe u

open CategoryTheory Simplicial Opposite Limits

namespace Published3

variable {n : ℕ} (X : (Fin n → SimplexCategory)ᵒᵖ ⥤ SSet.{u})

/-- The *Segal map* of the diagram `X` at `I = ([i₁], …, [iₙ])`.  It goes from `X I` to the product
of copies of `X ([1], …, [1])` that are indexed by the cells of `I`, the choices of an interval
`{j, j + 1}` in each `[iₖ]`, and its components are the restrictions of `X I` to the cells. -/
noncomputable def EnMonoidalDiagram.segalMap (I : Fin n → SimplexCategory) :
    X.obj (op I) ⟶ ∏ᶜ fun _ : InfinityCat.DeltaN.Cell I => X.obj (op fun _ => ⦋1⦌) :=
  Pi.lift fun c => X.map (Quiver.Hom.op fun k => SimplexCategory.mkOfSucc (c k))

/-- The diagram `X` on `(Δⁿ)ᵒᵖ` is an **`E_n`-monoidal infinity-category**: its Segal maps are
equivalences of infinity-categories.  Then its values are infinity-categories, its value at
`([1], …, [1])` is the underlying one, and each of the `n` directions gives a tensor product on it.

See more: gaitsgory-rozenblyum-vol1 p.72
Convention: infinity-categories are quasicategories, and the diagram commutes strictly. The source's monoidal infinity-categories are the case `n = 1`, where the condition at `[0]` is that the value there is contractible; for `n = 0` there is no structure besides the underlying infinity-category. -/
class IsEnMonoidalDiagram : Prop where
  /-- The Segal maps are equivalences. -/
  segal : ∀ I, InfinityCat.IsEquivalence (EnMonoidalDiagram.segalMap X I)

end Published3
