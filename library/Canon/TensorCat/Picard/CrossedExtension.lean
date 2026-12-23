/-
Braided G-crossed extensions of a braided category.
-/
import Canon.TensorCat.Gauging.CrossedFunctor
import Canon.TensorCat.Gauging.TrivialComponent

/-!
# Braided G-crossed extensions

* `TensorCat.BraidedGCrossedExtension k G C`: a faithful braided `G`-crossed fusion category
  with a braided equivalence of `C` with its trivial component.
* `TensorCat.BraidedGCrossedExtension.IsEquivalent E E'`: equivalence of extensions, fixing `C`.
-/

noncomputable section

universe w w' v u

open CategoryTheory MonoidalCategory

namespace TensorCat

open Functor.LaxMonoidal

/-- A braided `G`-crossed extension of a braided category `C`: a braided `G`-crossed fusion
category with a faithful grading, and a braided tensor equivalence of `C` with its component of
degree `1`, that component being braided by the crossed braiding.

See more: egno-tensor-categories p.271
See more: bbcw-symmetry-fractionalization-defects p.165
Convention: no symmetry ρ is fixed: the extension induces one on C by restricting T to degree 1, and extensions for all ρ are taken together, as in ENO Theorem 7.12. C is any linear braided monoidal category, not only nondegenerate fusion; universes are those of C. -/
structure BraidedGCrossedExtension (k : Type w) [Field k] (G : Type w') [Group G] (C : Type u)
    [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C] [BraidedCategory C] where
  /-- The braided `G`-crossed fusion category. -/
  total : BraidedGCrossedFusion.{w, w', v, u} k G
  /-- Its grading is faithful. -/
  isFaithful : total.crossed.grading.IsFaithful
  /-- The identification of `C` with the trivial component. -/
  emb : C ⥤ (total.crossed.grading.component 1).FullSubcategory
  /-- The identification is monoidal. -/
  [monoidal : emb.Monoidal]
  /-- It is a tensor functor. -/
  isTensorFunctor : IsTensorFunctor k emb
  /-- It is an equivalence of categories. -/
  isEquivalence : emb.IsEquivalence
  /-- It carries the braiding of `C` to that of the trivial component. -/
  map_braiding (X Y : C) :
    letI := total.crossed.trivialComponentBraided
    μ emb X Y ≫ emb.map (β_ X Y).hom = (β_ (emb.obj X) (emb.obj Y)).hom ≫ μ emb Y X

namespace BraidedGCrossedExtension

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [BraidedCategory C]

instance instMonoidalEmb (E : BraidedGCrossedExtension k G C) : E.emb.Monoidal := E.monoidal

/-- Two extensions are equivalent when an equivalence of braided `G`-crossed categories carries
one identification of `C` to the other, up to a monoidal natural isomorphism.

See more: standard textbooks
Convention: C is held fixed and no symmetry ρ is fixed beforehand: equivalent extensions induce isomorphic symmetries of C, as ENO Theorem 7.12 has it for extensions of all ρ together. -/
def IsEquivalent (E E' : BraidedGCrossedExtension k G C) : Prop :=
  ∃ F : BraidedGCrossed.Hom E.total.crossed E'.total.crossed, F.functor.IsEquivalence ∧
    ∃ θ : (E.emb ⋙ (E.total.crossed.grading.component 1).ι) ⋙ F.functor ≅
        E'.emb ⋙ (E'.total.crossed.grading.component 1).ι,
      NatTrans.IsMonoidal θ.hom

end BraidedGCrossedExtension

end TensorCat

end
