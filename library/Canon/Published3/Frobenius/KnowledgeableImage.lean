import Canon.Lemmas.Frobenius.OpenClosed.FunctorImage

/-!
# Images of knowledgeable Frobenius algebras under symmetric monoidal functors

A strong symmetric monoidal functor carries a knowledgeable Frobenius algebra to another one.

## Main definition

* `Published3.KnowledgeableFrobenius.map F P`: the image of `P` under `F`.
-/

open CategoryTheory

universe v v' u u'

namespace Published3.KnowledgeableFrobenius

attribute [local instance] FrobeniusObj.map

/-- The **image of a knowledgeable Frobenius algebra** `P = (A, C, ι, ι*)` under a strong symmetric
monoidal functor `F`: the quadruple `(F(A), F(C), F(ι), F(ι*))`, where the Frobenius structures of
`F(A)` and `F(C)` are the images of those of `A` and `C`, read through the coherence isomorphisms
of `F`.

See more: lauda-pfeiffer-open-closed-strings p.10 -/
def map {X : Type u} [Category.{v} X] [MonoidalCategory X] [SymmetricCategory X]
    {V : Type u'} [Category.{v'} V] [MonoidalCategory V] [SymmetricCategory V] (F : X ⥤ V)
    [F.Braided] (P : KnowledgeableFrobenius X) : KnowledgeableFrobenius V where
  A := F.obj P.A
  C := F.obj P.C
  symmA := IsSymmetricFrobeniusObj.map F P.A
  commC := isCommMonObj_map F P.C
  ι := F.map P.ι
  ιStar := F.map P.ιStar
  isKnowledgeable := IsKnowledgeable.map F P.A P.C P.ι P.ιStar

end Published3.KnowledgeableFrobenius
