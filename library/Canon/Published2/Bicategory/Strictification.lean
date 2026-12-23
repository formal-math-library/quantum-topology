import Mathlib.CategoryTheory.Bicategory.Functor.Cat
import Mathlib.CategoryTheory.Bicategory.LocallyDiscrete
import Mathlib.CategoryTheory.Bicategory.Strict.Pseudofunctor

/-!
# The strictification of a pseudofunctor

Let `F` be a pseudofunctor from the opposite of a category `C` to the 2-category of categories.  Its
strictification is the functor that sends an object `c` to the category of the pseudonatural
transformations from the representable functor `C(-, c)` to `F`, with their modifications.  Such a
transformation is a family of objects of the categories `F(d)`, one for each arrow `d ⟶ c`, with
isomorphisms between the restrictions of its members and its other members.

## Main definitions

* `Published2.Strictification F c`: the category of the pseudonatural transformations from
  `C(-, c)` to `F`.
-/

namespace Published2

universe v u v' u'

open CategoryTheory Opposite Bicategory

variable {C : Type u} [Category.{v} C] (F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', u'})

/-- The value at `c` of the strictification of a pseudofunctor `F`: the pseudonatural
transformations from `C(-, c)` to `F`.  Such a transformation sends every arrow `f : d ⟶ c` to an
object of `F(d)`, and has a coherent isomorphism from the restriction of this object along
`g : e ⟶ d` to the object of the composite `g ≫ f`.

See more: standard textbooks
Convention: the composite of `g` and `f` is named, as an arrow `gf` with `g ≫ f = gf`. -/
structure Strictification (c : C) where
  /-- The object of an arrow. -/
  obj ⦃d : C⦄ (f : d ⟶ c) : F.obj (.mk (op d))
  /-- The isomorphism from a restriction of the object of an arrow to the object of a composite. -/
  iso ⦃d e : C⦄ (f : d ⟶ c) (g : e ⟶ d) (gf : e ⟶ c) (w : g ≫ f = gf := by cat_disch) :
    (F.map g.op.toLoc).toFunctor.obj (obj f) ≅ obj gf
  /-- The isomorphism of an identity is that of the pseudofunctor. -/
  iso_id ⦃d : C⦄ (f : d ⟶ c) :
    (iso f (𝟙 d) f).hom = (F.mapId (.mk (op d))).hom.toNatTrans.app (obj f)
  /-- To restrict in two steps is to restrict along the composite. -/
  iso_comp ⦃d e k : C⦄ (f : d ⟶ c) (g : e ⟶ d) (h : k ⟶ e) (gf : e ⟶ c) (hg : k ⟶ d) (hgf : k ⟶ c)
    (w₁ : g ≫ f = gf) (w₂ : h ≫ g = hg) (w₃ : h ≫ gf = hgf) :
    (F.mapComp' g.op.toLoc h.op.toLoc hg.op.toLoc).hom.toNatTrans.app (obj f) ≫
      (F.map h.op.toLoc).toFunctor.map (iso f g gf).hom ≫ (iso gf h hgf).hom =
    (iso f hg hgf).hom

namespace Strictification

variable {F} {c : C}

/-- A modification between two pseudonatural transformations from `C(-, c)` to `F`: a morphism
between the two objects of every arrow, compatible with the restrictions.

See more: standard textbooks -/
@[ext]
structure Hom (X Y : Strictification F c) where
  /-- The morphism of an arrow. -/
  app ⦃d : C⦄ (f : d ⟶ c) : X.obj f ⟶ Y.obj f
  /-- The morphisms are compatible with the restrictions. -/
  naturality ⦃d e : C⦄ (f : d ⟶ c) (g : e ⟶ d) (gf : e ⟶ c) (w : g ≫ f = gf) :
    (F.map g.op.toLoc).toFunctor.map (app f) ≫ (Y.iso f g gf).hom = (X.iso f g gf).hom ≫ app gf

attribute [reassoc (attr := local simp)] Hom.naturality

instance : Category (Strictification F c) where
  Hom := Hom
  id X := { app _ _ := 𝟙 _, naturality := by simp }
  comp φ ψ := { app _ f := φ.app f ≫ ψ.app f, naturality := by simp +contextual }

end Strictification

end Published2
