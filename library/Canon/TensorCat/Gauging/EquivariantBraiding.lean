/-
The braiding of the equivariantization of a braided G-crossed category.
-/
import Canon.TensorCat.GCrossed
import Canon.TensorCat.Equivariantization.Monoidal

/-!
# The braiding of the equivariantization

Let `S` be a braided `G`-crossed structure on a linear monoidal category `C`. The functors of
its action are additive and linear, so the equivariantization `C^G` is a linear monoidal
category. A braiding of `C^G` is the one induced by `S` when on each homogeneous part `W` of an
object `X` it is the crossed braiding `c_{W,Y}` followed by the structure isomorphism of `Y`.

* `TensorCat.BraidedGCrossed.IsEquivariantBraiding S b`: the braiding `b` of `C^G` is induced
  by `S`.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory

universe w w' v u

namespace BraidedGCrossed

variable {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]

/-- The functors of the action of a braided `G`-crossed category are additive. -/
instance action_additive (S : BraidedGCrossed k G C) (g : G) : (S.action.F g).Additive :=
  ⟨fun {_ _ f f'} => S.map_add g f f'⟩

/-- The functors of the action of a braided `G`-crossed category are linear. -/
instance action_linear (S : BraidedGCrossed k G C) (g : G) : (S.action.F g).Linear k :=
  ⟨fun {_ _} f a => S.map_smul g a f⟩

/-- A braiding `b` of the equivariantization `C^G` of a braided `G`-crossed category is induced
by the crossed braiding when, for all equivariant objects `(X, u)` and `(Y, v)`, every degree
`g`, every object `W` of degree `g` and every morphism `j : W ⟶ X` of `C`, the braiding of
`(X, u)` with `(Y, v)` after `j ⊗ Y` is `c_{W,Y} : W ⊗ Y ⟶ T_g(Y) ⊗ W`, then `v_g ⊗ W`, then
`Y ⊗ j`.

For a decomposition `X = ⊕ X_g` into homogeneous parts this says that the braiding is the sum
of the composites `(v_g ⊗ id) ∘ c_{X_g,Y}`, as one sees by taking for `j` the inclusions of the
parts; in particular at most one braiding is induced.

See more: egno-tensor-categories p.272
See more: dgno-braided-fusion-i p.49
Convention: `C` is any linear monoidal category with a braided `G`-crossed structure, fusion categories being the source's case; the parts of `X` enter through all morphisms from homogeneous objects, which is the same condition by naturality of `c`. -/
def IsEquivariantBraiding (S : BraidedGCrossed k G C)
    (b : BraidedCategory (Equivariant S.action)) : Prop :=
  ∀ (X Y : Equivariant S.action) (g : G) (W : C) (hW : S.grading.component g W)
    (j : W ⟶ X.obj),
    j ▷ Y.obj ≫ (b.braiding X Y).hom.1 =
      (S.braiding g W hW Y.obj).hom ≫ (Y.u g).hom ▷ W ≫ Y.obj ◁ j

end BraidedGCrossed

end TensorCat
