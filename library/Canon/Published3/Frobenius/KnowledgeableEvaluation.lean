import Canon.CategoryTheory.Monoidal.Functor.Strong
import Canon.Published3.Frobenius.KnowledgeableImage

/-!
# Evaluation of symmetric monoidal functors at a knowledgeable Frobenius algebra

For a fixed knowledgeable Frobenius algebra `P` the image `F(P)` under a symmetric monoidal functor
`F` depends functorially on `F`.

## Main definition

* `Published3.KnowledgeableFrobenius.evaluation V P`: the functor `F ↦ F(P)`.
-/

open CategoryTheory

universe v v' u u'

namespace Published3.KnowledgeableFrobenius

/-- **Evaluation at a knowledgeable Frobenius algebra** `P = (A, C, ι, ι*)` of `X`: the functor from
the strong symmetric monoidal functors `X ⥤ V`, with the monoidal natural transformations as
morphisms, to the knowledgeable Frobenius algebras in `V`. It sends `F` to the image of `P` under
`F`, and a transformation to its two components at `A` and `C`.

See more: lauda-pfeiffer-open-closed-strings p.10, lauda-pfeiffer-open-closed-strings p.11 -/
def evaluation {X : Type u} [Category.{v} X] [MonoidalCategory X] [SymmetricCategory X]
    (V : Type u') [Category.{v'} V] [MonoidalCategory V] [SymmetricCategory V]
    (P : KnowledgeableFrobenius X) : BraidedFunctor X V ⥤ KnowledgeableFrobenius V where
  obj F := map F.toFunctor P
  map {F G} t :=
    { homA := t.hom.app P.A
      homC := t.hom.app P.C
      isFrobeniusHomA := IsFrobeniusHom.app F.toFunctor P.A t.hom
      isFrobeniusHomC := IsFrobeniusHom.app F.toFunctor P.C t.hom
      ι_comm := t.hom.naturality P.ι
      ιStar_comm := t.hom.naturality P.ιStar }

end Published3.KnowledgeableFrobenius
