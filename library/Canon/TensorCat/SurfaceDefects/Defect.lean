/-
Witt trivialisations as surface defects, their equivalence, and dual defects of bimodule
categories.
-/
import Canon.TensorCat.BimoduleEndCentre
import Canon.TensorCat.Deligne
import Canon.TensorCat.ProdBraided
import Mathlib.CategoryTheory.Monoidal.NaturalTransformation

/-!
# Surface defects as Witt trivialisations

For modular categories `C` and `D`, a surface defect between their Reshetikhin–Turaev theories is
a Witt trivialisation of `C ⊠ D^rev`: a fusion category `W` and a braided equivalence of
`C ⊠ D^rev` with the Drinfeld centre of `W`.  The product is presented by a functor of pairs.

* `TensorCat.SurfaceDefect k C D`: such a pair.
* `TensorCat.IsCarriedAlong`: a monoidal functor carries one functor to a Drinfeld centre to
  another.
* `TensorCat.SurfaceDefect.IsEquivalent`: a monoidal equivalence of the fusion categories carries
  one trivialisation to the other.
* `TensorCat.SurfaceDefect.IsDualOf S M`: for defects between two Drinfeld centres, `S` is the
  category of bimodule endofunctors of the bimodule category `M` with its canonical
  trivialisation.
-/

noncomputable section

namespace TensorCat

open CategoryTheory MonoidalCategory Functor.LaxMonoidal

universe w v v' u u₁ u₂ u₃

set_option linter.checkUnivs false in
/-- A **surface defect** between the theories of the braided fusion categories `C` and `D`, that
is, a Witt trivialisation of `C ⊠ D^rev`: a fusion category `wall` and a braided equivalence
`C ⊠ D^rev ≃ Z(wall)`, given by its restriction to pairs, a monoidal functor that exhibits
`Z(wall)` as the Deligne product and is braided for the reversed braiding of `D`.

See more: fsv-bicategories-boundary-conditions p.15; fsv-bicategories-boundary-conditions p.21
Convention: the equivalence is one of braided categories and is given on pairs in place of the Deligne product; the linear structure of the centre is the inherited one, which is unique. -/
structure SurfaceDefect (k : Type w) [Field k]
    (C : Type u₁) [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    [BraidedCategory C]
    (D : Type u₂) [Category.{v} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
    [BraidedCategory D] where
  /-- The fusion category of defect lines. -/
  wall : FinTensorCat.{w, v, u} k
  isFusion : IsFusion k wall.carrier
  /-- The trivialisation on pairs of objects. -/
  functor : C × D ⥤ DrinfeldCenter wall.carrier
  /-- The trivialisation is monoidal. -/
  [monoidal : functor.Monoidal]
  isDeligneProduct : ∃ (_ : Preadditive (DrinfeldCenter wall.carrier))
    (_ : Linear k (DrinfeldCenter wall.carrier)),
      DrinfeldCenter.IsInherited k wall.carrier ∧ IsDeligneProduct k functor
  isProdBraided : letI := reverseBraiding D; IsProdBraided functor

/-- The monoidal functor `E : W ⥤ W'` **carries** the monoidal functor `F : X ⥤ Z(W)` to
`G : X ⥤ Z(W')`: there is a monoidal isomorphism `e` of `E` after the underlying functor of `F`
with the underlying functor of `G` that takes the image under `E` of the half-braiding of `F x`
at `U` to the half-braiding of `G x` at `E U`.

For an equivalence `E` this says that the induced equivalence of centres takes `F` to `G`, up to
a monoidal isomorphism.

See more: fsv-bicategories-boundary-conditions p.15; fsv-bicategories-boundary-conditions p.21 -/
def IsCarriedAlong {X : Type u₁} [Category.{v} X] [MonoidalCategory X] {W : Type u₂}
    [Category.{v} W] [MonoidalCategory W] {W' : Type u₃} [Category.{v'} W'] [MonoidalCategory W']
    (F : X ⥤ DrinfeldCenter W) [F.Monoidal] (E : W ⥤ W') [E.Monoidal]
    (G : X ⥤ DrinfeldCenter W') [G.Monoidal] : Prop :=
  ∃ e : (F ⋙ DrinfeldCenter.forget W ⋙ E) ≅ (G ⋙ DrinfeldCenter.forget W'),
    NatTrans.IsMonoidal e.hom ∧
      ∀ (x : X) (U : W),
        e.hom.app x ▷ E.obj U ≫ (DrinfeldCenter.halfBraiding (G.obj x) (E.obj U)).hom =
          μ E ((DrinfeldCenter.forget W).obj (F.obj x)) U ≫
            E.map (DrinfeldCenter.halfBraiding (F.obj x) U).hom ≫
              Functor.OplaxMonoidal.δ E U ((DrinfeldCenter.forget W).obj (F.obj x)) ≫
                E.obj U ◁ e.hom.app x

namespace SurfaceDefect

section

variable {k : Type w} [Field k]
  {C : Type u₁} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [BraidedCategory C]
  {D : Type u₂} [Category.{v} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  [BraidedCategory D]

/-- The trivialisation of a surface defect is monoidal. -/
instance instMonoidal (S : SurfaceDefect.{w, v, u} k C D) : S.functor.Monoidal :=
  S.monoidal

/-- Two surface defects are **equivalent** when a linear monoidal equivalence of their fusion
categories carries one trivialisation to the other.

See more: fsv-bicategories-boundary-conditions p.15; fsv-bicategories-boundary-conditions p.21
Convention: the fusion category of lines is part of the defect, so the invertible bimodule categories allowed between two of them are those given by monoidal equivalences; by Etingof–Nikshych–Ostrik an arbitrary invertible one would identify all defects. -/
def IsEquivalent (S T : SurfaceDefect.{w, v, u} k C D) : Prop :=
  ∃ (E : S.wall.carrier ⥤ T.wall.carrier) (_ : E.Monoidal) (_ : E.Additive),
    E.IsEquivalence ∧ E.Linear k ∧ IsCarriedAlong S.functor E T.functor

end

variable {k : Type w} [Field k] {A B : FinTensorCat.{w, v, u} k}

/-- A surface defect between `Z(A)` and `Z(B)`, linear braided categories with the sums and
scalar multiples of `A` and `B`, is the **dual** of the `A`–`B`-bimodule category
`M`: its fusion category is equivalent to the bimodule endofunctors of `M`, by a linear monoidal
equivalence `E`, and a monoidal isomorphism compatible with the half-braidings identifies the
image of its trivialisation under `E` with the canonical functor
`(z, w) ↦ (z ⊙ₗ -) ⊙ᵣ w` to the centre of the endofunctors.

See more: dsps-dualizable-tensor-categories p.82; fsv-bicategories-boundary-conditions p.18
Convention: endofunctors compose as `F ⊗ G = G ∘ F`, for which `M` is an invertible bimodule category from `A ⊠ B^mp` to them and their centre is `Z(A) ⊠ Z(B)^rev`, not its reverse. -/
def IsDualOf (S : SurfaceDefect.{w, v, u} k (DrinfeldCenter A.carrier) (DrinfeldCenter B.carrier))
    (M : FinBimodCat k A B) : Prop :=
  ∃ (E : S.wall.carrier ⥤ M.oppositeEndCat) (_ : E.Monoidal) (_ : E.Additive),
    E.IsEquivalence ∧ E.Linear k ∧ IsCarriedAlong S.functor E M.oppositeEndCentreFunctor

end SurfaceDefect

end TensorCat

end
