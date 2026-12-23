/-
The isomorphism that an isotopy induces between the values of two composites of embeddings.
-/
import Canon.FactorizationHomology.MarkedPointSurface
import Canon.PrTensor.OperadTriangles

/-!
# Isomorphisms induced by isotopies

A functor on the ∞-category of marked surfaces sends embeddings to functors, and isotopies between
embeddings to natural isomorphisms.

## Main definitions

* `Published5.IsInducedByIsotopy 𝔾 γ f g f' g' α`: the isotopy `γ` between two composites of
  embeddings induces the isomorphism `α` between the composites of their values.
-/

universe w

open CategoryTheory Simplicial
open FactorizationHomology FactorizationHomology.MarkedPointSurface
open InfinityCat PrTensor

namespace Published5

variable {k : Type w} [CommRing k]

/-- The isomorphism `α` *is induced by the isotopy* `γ` from the composite of the embeddings `F` and
`G` to that of `F'` and `G'`.  Here `𝔾` is a map from marked surfaces to locally presentable
`k`-linear categories, and `f`, `g`, `f'` and `g'` are its values at the four embeddings.

As `𝔾` preserves composites only up to isomorphism, `α` is read off the images of two triangles with
the same third side: the first compares the value `e` of the composite of `F` and `G` with `f ≫ g`,
and the second, which contains the isotopy, compares it with `f' ≫ g'`.

See more: bzbj-integrating-quantum-groups p.16 ; bzbj-integrating-quantum-groups p.40 ; brochier-jordan-snyder-dualizability p.36
Convention: embeddings of finite families of marked surfaces instead of diffeomorphisms of one surface; `𝔾` is any map of simplicial sets, in the source factorization homology; there is exactly one such `α` if `f`, `g`, `f'` and `g'` are the values of `𝔾`, and none otherwise; the distinguished object is the value at the embedding of the empty family, so its isomorphisms are a case of this. -/
def IsInducedByIsotopy (𝔾 : (Mkd2Op.{w + 1}).1 ⟶ PrOp.{w} k) {A B B' C : Families.{w + 1}}
    {F : A ⟶ B} {G : B ⟶ C} {F' : A ⟶ B'} {G' : B' ⟶ C} (γ : Path (F ≫ G) (F' ≫ G'))
    {X Y Y' Z : PrOp.Fam.{w} k} (f : X ⟶ Y) (g : Y ⟶ Z) (f' : X ⟶ Y') (g' : Y' ⟶ Z)
    (α : f ≫ g ⟶ f' ≫ g') : Prop :=
  ∃ (s s' : (Mkd2Op.{w + 1}).1 _⦋2⦌) (e : X ⟶ Z) (a : e ⟶ f ≫ g),
    s.1 = OperadicNerve.triangle F G (Path.refl _) ∧ s'.1 = OperadicNerve.triangle F' G' γ ∧
      𝔾.app _ s = PrOp.triangle f g a ∧ 𝔾.app _ s' = PrOp.triangle f' g' (a ≫ α)

end Published5
