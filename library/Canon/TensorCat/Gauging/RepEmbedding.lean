/-
The embedding of the representations of a group into an equivariantization.
-/
import Canon.RepresentationTheory.FiniteDimensional.RepSubcategory
import Canon.TensorCat.Equivariantization.Monoidal
import Mathlib.CategoryTheory.Linear.Basic

/-!
# Representations as equivariant multiples of the unit object

Let `T` be an action of a group `G` on a `k`-linear monoidal category `C`. A finite dimensional
representation `V` of `G` gives the object `V ⊗ 𝟙` of `C`, a multiple of the unit object that
represents the linear maps out of `V` into the morphisms out of `𝟙`, and the action of `G` on
`V` makes it an equivariant object.

* `TensorCat.Equivariant.IsRepEmbedding F`: the monoidal functor `F` from the finite dimensional
  representations to the equivariantization is this functor `V ↦ V ⊗ 𝟙`.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory
open Functor.LaxMonoidal

universe w v u

namespace Equivariant

/-- The linear maps `e_V : V → Hom(𝟙, F V)` exhibit the monoidal functor `F` as `V ↦ V ⊗ 𝟙`:
they are natural, universal, equivariant and compatible with the monoidal structure of `F`. -/
def IsRepEmbeddingVia {k : Type w} [Field k] {G : Type w} [Group G] {C : Type u} [Category.{v} C]
    [MonoidalCategory C] [Preadditive C] [Linear k C] {T : GroupAction G C}
    (F : Rep.FinDim k G ⥤ Equivariant T) [F.Monoidal]
    (e : ∀ V : Rep.FinDim k G, V.obj.V →ₗ[k] (𝟙_ C ⟶ (F.obj V).obj)) : Prop :=
  (∀ (V V' : Rep.FinDim k G) (f : V ⟶ V') (x : V.obj.V),
      e V' (f.hom.hom x) = e V x ≫ (F.map f).1) ∧
    (∀ (V : Rep.FinDim k G) (X : C), Function.Bijective
      fun h : (F.obj V).obj ⟶ X => (Linear.rightComp k (𝟙_ C) h).comp (e V)) ∧
    (∀ (V : Rep.FinDim k G) (g : G) (x : V.obj.V),
      ε (T.F g) ≫ (T.F g).map (e V x) ≫ ((F.obj V).u g).hom = e V (V.obj.ρ g x)) ∧
    (e (𝟙_ (Rep.FinDim k G)) (1 : k) = (ε F).1) ∧
    ∀ (V V' : Rep.FinDim k G) (x : V.obj.V) (x' : V'.obj.V),
      e (V ⊗ V') (x ⊗ₜ[k] x') = (λ_ (𝟙_ C)).inv ≫ (e V x ⊗ₘ e V' x') ≫ (μ F V V').1

/-- A monoidal functor `F` from the finite dimensional representations of `G` to the
equivariantization of `C` is the functor `V ↦ V ⊗ 𝟙`, with the equivariant structure given by
the action of `G` on `V`, when there are linear maps `e_V : V → Hom(𝟙, F V)`, natural in `V`,
such that

* composition with the `e_V v` identifies the morphisms from `F V` to any object `X` of `C` with
  the linear maps from `V` to `Hom(𝟙, X)`, so that `F V` is the object `V ⊗ 𝟙` of `C`;
* for every `g` the translate by `g` of `e_V v`, followed by the structure isomorphism of `F V`
  and preceded by `𝟙 ≅ T_g 𝟙`, is `e_V (g v)`;
* the unit map of `F` is `e 1` at the trivial representation and the product map of `F` sends
  `e_V v ⊗ e_W w` to `e_{V ⊗ W} (v ⊗ w)`.

See more: egno-tensor-categories p.272
See more: dgno-braided-fusion-i p.49
Convention: `G`, the field `k` and the linear monoidal category `C` are arbitrary; the source has `G` finite and `C` fusion. The copy `V ⊗ 𝟙` is given by its universal property, so the functor is fixed up to a monoidal isomorphism. -/
def IsRepEmbedding {k : Type w} [Field k] {G : Type w} [Group G] {C : Type u} [Category.{v} C]
    [MonoidalCategory C] [Preadditive C] [Linear k C] {T : GroupAction G C}
    (F : Rep.FinDim k G ⥤ Equivariant T) [F.Monoidal] : Prop :=
  ∃ e, IsRepEmbeddingVia F e

end Equivariant

end TensorCat
