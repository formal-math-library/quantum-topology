import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
import Mathlib.CategoryTheory.SingleObj

/-!
# The double nerve of a preordered monoid

A monoid with a preorder that the multiplication respects is a double category with one object: the
horizontal arrows are the elements of the monoid, the vertical arrows are identities, and there is
one square with top `x` and bottom `y` if `x ≤ y`, and none otherwise.  Its double nerve is a
bisimplicial set.

## Main definitions

* `Published2.monoidDoubleNerve M`: the double nerve of a preordered monoid `M`.
-/

universe u

open CategoryTheory

namespace Published2

/-- The **double nerve** of a preordered monoid `M`, seen as a double category with one object,
whose horizontal arrows are the elements of `M` and whose squares are the inequalities between them.
It is a bisimplicial set.  A `(k, l)`-simplex is a chain `F₀ ≤ … ≤ F_l` of chains of `k` composable
elements of `M`, that is of functors `F_a` from the ordered set `{0 < … < k}` to the category of `M`
with one object; here `F ≤ G` means that `F(i → j) ≤ G(i → j)` for all `i ≤ j`.

See more: standard textbooks -/
def monoidDoubleNerve (M : Type u) [Monoid M] [Preorder M] :
    (SimplexCategory × SimplexCategory)ᵒᵖ ⥤ Type u where
  obj n := {F : Fin (n.unop.2.len + 1) → ComposableArrows (SingleObj M) n.unop.1.len //
    ∀ ⦃i j⦄ (f : i ⟶ j), Monotone fun a => ((F a).map f : M)}
  map θ := ↾fun F => ⟨fun a => (F.1 (θ.unop.2.toOrderHom a)).whiskerLeft
    (SimplexCategory.toCat.map θ.unop.1).toFunctor,
    fun _ _ f _ _ h => F.2 ((SimplexCategory.toCat.map θ.unop.1).toFunctor.map f)
      (θ.unop.2.toOrderHom.monotone h)⟩

end Published2
