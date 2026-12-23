/-
The comparison of braided G-crossed fusion categories and braided fusion categories containing
the representations of the group.
-/
import Canon.TensorCat.Gauging.EquivariantBraiding
import Canon.TensorCat.Gauging.RepEmbedding
import Canon.TensorCat.Gauging.DeEquivariantization
import Canon.TensorCat.Gauging.EquivariantFunctor
import Canon.TensorCat.Gauging.ContainingRep
import Mathlib.CategoryTheory.Bicategory.Functor.Pseudofunctor

/-!
# Equivariantization and de-equivariantization as operations on bicategories

* `TensorCat.BraidedFusionContainingRep.IsEquivariantizationOf Y X e`: the functor `e` identifies
  `Y` with the equivariantization of `X`.
* `TensorCat.IsEquivariantizationFunctor Φ`: a pseudofunctor `Φ` is the equivariantization on
  objects, 1-morphisms and 2-morphisms.
* `TensorCat.BraidedGCrossedFusion.IsDeEquivariantizationOf X Y`: `X` is equivalent to the
  de-equivariantization of `Y`.
-/

open CategoryTheory MonoidalCategory
open scoped CategoryTheory.Bicategory
open Functor.LaxMonoidal

universe w v u v' u'

namespace TensorCat

variable {k : Type w} [Field k] {G : Type w} [Group G]

namespace BraidedFusionContainingRep

/-- A monoidal functor `e` from a braided fusion category `Y` containing `Rep(G)` to the
equivariantization of a braided `G`-crossed fusion category `X` identifies `Y` with `X^G` when
it is an equivalence of tensor categories that carries the braiding of `Y` to the braiding
induced by the crossed braiding and the embedding of `Rep(G)` in `Y` to `V ↦ V ⊗ 𝟙`.

See more: dgno-braided-fusion-i p.49
See more: egno-tensor-categories p.272
Convention: `G` may be any group and `k` any field, the source having `G` finite and `k` algebraically closed of characteristic zero. -/
def IsEquivariantizationOf (Y : BraidedFusionContainingRep.{w, v', u'} k G)
    (X : BraidedGCrossedFusion.{w, w, v, u} k G) (e : Y.carrier ⥤ Equivariant X.crossed.action)
    [e.Monoidal] : Prop :=
  IsTensorFunctor k e ∧ e.IsEquivalence ∧ Equivariant.IsRepEmbedding (Y.embedding ⋙ e) ∧
    ∃ b : BraidedCategory (Equivariant X.crossed.action),
      X.crossed.IsEquivariantBraiding b ∧
        ∀ A B : Y.carrier, μ e A B ≫ e.map (β_ A B).hom =
          (b.braiding (e.obj A) (e.obj B)).hom ≫ μ e B A

end BraidedFusionContainingRep

/-- Isomorphisms `i_F` between `Φ F` followed by `e_X'` and `e_X` followed by the functor of
equivariantizations induced by `F` form a coherent comparison when each is monoidal, they are
natural in 2-morphisms, agree with the composition and unit isomorphisms of `Φ`, and carry
`εX_V x` to `εX'_V x` along the isomorphism of embeddings of `Φ F`. -/
def IsCoherentComparison
    (Φ : BraidedGCrossedFusion.{w, w, v, u} k G ⥤ᵖ BraidedFusionContainingRep.{w, v', u'} k G)
    (e : ∀ X, (Φ.obj X).carrier ⥤ Equivariant X.crossed.action) [∀ X, (e X).Monoidal]
    (εX : ∀ (X : BraidedGCrossedFusion.{w, w, v, u} k G) (V : Rep.FinDim k G),
      V.obj.V →ₗ[k] (𝟙_ X.carrier ⟶ ((e X).obj ((Φ.obj X).embedding.obj V)).obj))
    (i : ∀ (X X' : BraidedGCrossedFusion.{w, w, v, u} k G) (F : X ⟶ X'),
      (Φ.map F).functor ⋙ e X' ≅ e X ⋙ BraidedGCrossed.Hom.equivariantFunctor F) : Prop :=
  (∀ X X' F, NatTrans.IsMonoidal (i X X' F).hom) ∧
  (∀ X X' (F F' : X ⟶ X') (τ : F ⟶ F') (A : (Φ.obj X).carrier),
    ((e X').map ((Φ.map₂ τ).app.app A)).1 ≫ ((i X X' F').hom.app A).1 =
      ((i X X' F).hom.app A).1 ≫ τ.app.app ((e X).obj A).obj) ∧
  (∀ X X' X'' (F : X ⟶ X') (F' : X' ⟶ X'') (A : (Φ.obj X).carrier),
    ((i X X'' (F ≫ F')).hom.app A).1 =
      ((e X'').map ((Φ.mapComp F F').hom.app.app A)).1 ≫
        ((i X' X'' F').hom.app ((Φ.map F).functor.obj A)).1 ≫
          F'.functor.map ((i X X' F).hom.app A).1) ∧
  (∀ X (A : (Φ.obj X).carrier),
    ((i X X (𝟙 X)).hom.app A).1 = ((e X).map ((Φ.mapId X).hom.app.app A)).1) ∧
  ∀ (X X' : BraidedGCrossedFusion.{w, w, v, u} k G) (F : X ⟶ X') (V : Rep.FinDim k G)
      (x : V.obj.V),
    ε F.functor ≫ F.functor.map (εX X V x) ≫
        ((i X X' F).inv.app ((Φ.obj X).embedding.obj V)).1 ≫
          ((e X').map ((Φ.map F).compIso.hom.app V)).1 =
      εX X' V x

/-- A pseudofunctor `Φ` from braided `G`-crossed fusion categories to braided fusion categories
containing `Rep(G)` is the equivariantization when there are

* for each `X` a functor `e_X : Φ X ⥤ X^G` identifying `Φ X` with `X^G`, and linear maps
  `εX_V : V → Hom(𝟙, e_X (ι_X V))` exhibiting the embedded representations as `V ⊗ 𝟙`;
* for each `F : X ⟶ X'` a monoidal isomorphism `i_F` between `Φ F` followed by `e_X'` and `e_X`
  followed by the functor of equivariantizations induced by `F`,

such that `i` is natural in 2-morphisms, agrees with the composition and unit isomorphisms of
`Φ`, and carries the isomorphism of embeddings of `Φ F` to the canonical isomorphism
`F (V ⊗ 𝟙) ≅ V ⊗ 𝟙`, that is `εX_V x` to `εX'_V x`.

See more: dgno-braided-fusion-i p.49
See more: standard textbooks
Convention: a 2-functor is a pseudofunctor; `G` may be any group and `k` any field, the source having `G` finite and `k` algebraically closed of characteristic zero. -/
def IsEquivariantizationFunctor
    (Φ : BraidedGCrossedFusion.{w, w, v, u} k G ⥤ᵖ BraidedFusionContainingRep.{w, v', u'} k G) :
    Prop :=
  ∃ (e : ∀ X, (Φ.obj X).carrier ⥤ Equivariant X.crossed.action) (_ : ∀ X, (e X).Monoidal),
    (∀ X, (Φ.obj X).IsEquivariantizationOf X (e X)) ∧
    ∃ εX : ∀ (X : BraidedGCrossedFusion.{w, w, v, u} k G) (V : Rep.FinDim k G),
        V.obj.V →ₗ[k] (𝟙_ X.carrier ⟶ ((e X).obj ((Φ.obj X).embedding.obj V)).obj),
      (∀ X, Equivariant.IsRepEmbeddingVia ((Φ.obj X).embedding ⋙ e X) (εX X)) ∧
      ∃ i : ∀ (X X' : BraidedGCrossedFusion.{w, w, v, u} k G) (F : X ⟶ X'),
          (Φ.map F).functor ⋙ e X' ≅ e X ⋙ BraidedGCrossed.Hom.equivariantFunctor F,
        IsCoherentComparison Φ e εX i

/-- A braided `G`-crossed fusion category `X` is equivalent to the de-equivariantization of a
braided fusion category `Y` containing `Rep(G)`: the modules over the image of the functions on
`G` have a braided `G`-crossed structure which is the one of the de-equivariantization, and this
structure is equivalent to that of `X`.

See more: dgno-braided-fusion-i p.49
See more: dgno-braided-fusion-i p.53
Convention: `k` is any field, the source having it algebraically closed of characteristic zero. -/
def BraidedGCrossedFusion.IsDeEquivariantizationOf [Finite G]
    (X : BraidedGCrossedFusion.{w, w, v, u} k G)
    (Y : BraidedFusionContainingRep.{w, v', u'} k G) : Prop :=
  letI := deEquivTensorCategory Y.embedding Y.embedding_isTensorFunctor
  ∃ S : BraidedGCrossed k G
      (Mod Y.carrier (deEquivAlgebra Y.embedding Y.embedding_isTensorFunctor).X),
    IsDeEquivariantization Y.embedding S ∧ S.IsEquivalent X.crossed

end TensorCat
