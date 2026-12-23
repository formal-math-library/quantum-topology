/-
Two presentations of the same Morita category agree.
-/
import Canon.PrTensor.Presentation.Proofs.Unique.Cells
import Canon.PrTensor.Presentation.Proofs.Unique.Product
import Canon.PrTensor.Presentation.Proofs.Unique.TensCells
import Canon.PrTensor.Presentation.Proofs.Unique.TensComposition
import Canon.PrTensor.Presentation.Proofs.Unique.TensProduct

/-!
# Presentations of the same Morita category agree

Let `A` and `A'` both be presented as the same sub-4-category of `BrTens`, or both as `Tens`. Their
homotopy categories are equivalent in every dimension, by equivalences that take each labelled cell
to the cell with the same label and respect composition and the monoidal product. The coherence of
`A` and `A'` is not compared.

* `RefinedNotions.BrTensCells.Agreement`, `RefinedNotions.TensCells.Agreement`: what agrees.
* `RefinedNotions.BrTensCells.nonempty_agreement`, `RefinedNotions.TensCells.nonempty_agreement`: it does
  so for any two presentations.
-/

universe v v' u

open CategoryTheory HigherCat HigherCat.NUpleSimplicialSpace PrTensor
open BraidedDualizability.Reading (compFunctor)
open FusionFieldTheory (segalDiagram_hoDiagram)

namespace RefinedNotions

namespace BrTensCells

variable {k : Type u} [Field k] {S : SubBrTens k} {A : SegalGamma ⥤ NUpleSimplicialSpace.{v} 4}
  {A' : SegalGamma ⥤ NUpleSimplicialSpace.{v'} 4} (P : BrTensPresentation S A)
  (P' : BrTensPresentation S A')

/-- The agreement of two spaces `A` and `A'` presented as the same sub-4-category `S` of `BrTens`:
equivalences of the homotopy categories of `A⟨1⟩` and `A'⟨1⟩`, of their spaces of 1-morphisms, of
2-morphisms and of 3-morphisms, that take the cells labelled by a cell of `S` to each other and
respect composition along objects, 1-morphisms and 2-morphisms and the monoidal product. -/
structure Agreement where
  /-- Objects and 1-morphisms agree. -/
  zero : LabelEquivalence (A.obj (1 : ℕ)) (A'.obj (1 : ℕ)) P.obj P'.obj P.one P'.one
  /-- The 1- and 2-morphisms between two labelled objects agree. -/
  one (X Y : S.Obj) : LabelEquivalence ((A.obj (1 : ℕ)).homSpace (P.obj X) (P.obj Y))
    ((A'.obj (1 : ℕ)).homSpace (P'.obj X) (P'.obj Y)) P.one P'.one P.two P'.two
  /-- The 2- and 3-morphisms between two labelled 1-morphisms agree. -/
  two {X Y : S.Obj} (C D : S.One X Y) : LabelEquivalence
    (((A.obj (1 : ℕ)).homSpace (P.obj X) (P.obj Y)).homSpace (P.one C) (P.one D))
    (((A'.obj (1 : ℕ)).homSpace (P'.obj X) (P'.obj Y)).homSpace (P'.one C) (P'.one D))
    P.two P'.two P.three P'.three
  /-- The 3- and 4-morphisms between two labelled 2-morphisms agree. -/
  three {X Y : S.Obj} {C D : S.One X Y} (M N : S.Two C D) : LabelEquivalence
    ((((A.obj (1 : ℕ)).homSpace (P.obj X) (P.obj Y)).homSpace (P.one C) (P.one D)).homSpace
      (P.two M) (P.two N))
    ((((A'.obj (1 : ℕ)).homSpace (P'.obj X) (P'.obj Y)).homSpace (P'.one C) (P'.one D)).homSpace
      (P'.two M) (P'.two N)) (R := fun f g : S.Three M N => f.1 ⟶ g.1)
    P.three P'.three P.four P'.four
  /-- Composition of 1- and 2-morphisms along an object agrees. -/
  one_comp (X Y Z : S.Obj) : Nonempty
    (compFunctor P.complete (P.obj X) (P.obj Y) (P.obj Z) ⋙ (one X Z).equivalence.functor ≅
      (one X Y).equivalence.functor.prod (one Y Z).equivalence.functor ⋙
        compFunctor P'.complete (P'.obj X) (P'.obj Y) (P'.obj Z))
  /-- Composition of 2- and 3-morphisms along a 1-morphism agrees. -/
  two_comp {X Y : S.Obj} (C D E : S.One X Y) : Nonempty
    (compFunctor (isCompleteNFoldSegal_homSpace P.complete _ _) (P.one C) (P.one D) (P.one E) ⋙
        (two C E).equivalence.functor ≅
      (two C D).equivalence.functor.prod (two D E).equivalence.functor ⋙
        compFunctor (isCompleteNFoldSegal_homSpace P'.complete _ _) (P'.one C) (P'.one D)
          (P'.one E))
  /-- Composition of 3- and 4-morphisms along a 2-morphism agrees. -/
  three_comp {X Y : S.Obj} {C D : S.One X Y} (M N Q : S.Two C D) : Nonempty
    (compFunctor (isCompleteNFoldSegal_homSpace (isCompleteNFoldSegal_homSpace P.complete _ _) _ _)
        (P.two M) (P.two N) (P.two Q) ⋙ (three M Q).equivalence.functor ≅
      (three M N).equivalence.functor.prod (three N Q).equivalence.functor ⋙
        compFunctor (isCompleteNFoldSegal_homSpace
          (isCompleteNFoldSegal_homSpace P'.complete _ _) _ _) (P'.two M) (P'.two N) (P'.two Q))
  /-- The monoidal product of objects and 1-morphisms agrees. -/
  product : Nonempty
    ((segalDiagram_hoDiagram P.monoidal).tensorFunctor ⋙ zero.equivalence.functor ≅
      zero.equivalence.functor.prod zero.equivalence.functor ⋙
        (segalDiagram_hoDiagram P'.monoidal).tensorFunctor)

/-- **Two presentations of the same sub-4-category of `BrTens` agree.** -/
theorem nonempty_agreement : Nonempty (Agreement P P') :=
  let ⟨zero⟩ := nonempty_labelEquivalence_zero P P'
  let one X Y := (nonempty_labelEquivalence_one P P' X Y).some
  let two {X Y} (C D : S.One X Y) := (nonempty_labelEquivalence_two P P' C D).some
  let three {X Y} {C D : S.One X Y} (M N : S.Two C D) :=
    (nonempty_labelEquivalence_three P P' M N).some
  ⟨{ zero, one, two, three
     one_comp X Y Z := nonempty_one_comp_iso P P' (one X Y).iso (one Y Z).iso (one X Z).iso
      (one X Y).map_homMk (one Y Z).map_homMk (one X Z).map_homMk
     two_comp C D E := nonempty_two_comp_iso P P' C D E (two C D).iso (two D E).iso (two C E).iso
      (two C D).map_homMk (two D E).map_homMk (two C E).map_homMk
     three_comp M N Q := nonempty_three_comp_iso P P' M N Q (three M N).iso (three N Q).iso
      (three M Q).iso (three M N).map_homMk (three N Q).map_homMk (three M Q).map_homMk
     product := nonempty_tensorFunctor_comp_iso P P' zero.iso zero.map_homMk }⟩

end BrTensCells

namespace TensCells

variable {k : Type u} [Field k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{v} 3}
  {A' : SegalGamma ⥤ NUpleSimplicialSpace.{v'} 3} (P : TensPresentation k A)
  (P' : TensPresentation k A')

/-- The agreement of two spaces `A` and `A'` presented as `Tens`: equivalences of the homotopy
categories of `A⟨1⟩` and `A'⟨1⟩`, of their spaces of 1-morphisms and of 2-morphisms, that take the
cells labelled by a cell of `Tens` to each other and respect composition along objects and
1-morphisms and the monoidal product. -/
structure Agreement where
  /-- Objects and 1-morphisms agree. -/
  zero : LabelEquivalence (A.obj (1 : ℕ)) (A'.obj (1 : ℕ)) P.obj P'.obj P.one P'.one
  /-- The 1- and 2-morphisms between two labelled objects agree. -/
  one (C D : TensCat k) : LabelEquivalence ((A.obj (1 : ℕ)).homSpace (P.obj C) (P.obj D))
    ((A'.obj (1 : ℕ)).homSpace (P'.obj C) (P'.obj D)) P.one P'.one P.two P'.two
  /-- The 2- and 3-morphisms between two labelled 1-morphisms agree. -/
  two {C D : TensCat k} (M N : BimodCatB C D) : LabelEquivalence
    (((A.obj (1 : ℕ)).homSpace (P.obj C) (P.obj D)).homSpace (P.one M) (P.one N))
    (((A'.obj (1 : ℕ)).homSpace (P'.obj C) (P'.obj D)).homSpace (P'.one M) (P'.one N))
    P.two P'.two P.three P'.three
  /-- Composition of 1- and 2-morphisms along an object agrees. -/
  one_comp (C D E : TensCat k) : Nonempty
    (compFunctor P.complete (P.obj C) (P.obj D) (P.obj E) ⋙ (one C E).equivalence.functor ≅
      (one C D).equivalence.functor.prod (one D E).equivalence.functor ⋙
        compFunctor P'.complete (P'.obj C) (P'.obj D) (P'.obj E))
  /-- Composition of 2- and 3-morphisms along a 1-morphism agrees. -/
  two_comp {C D : TensCat k} (M N Q : BimodCatB C D) : Nonempty
    (compFunctor (isCompleteNFoldSegal_homSpace P.complete _ _) (P.one M) (P.one N) (P.one Q) ⋙
        (two M Q).equivalence.functor ≅
      (two M N).equivalence.functor.prod (two N Q).equivalence.functor ⋙
        compFunctor (isCompleteNFoldSegal_homSpace P'.complete _ _) (P'.one M) (P'.one N)
          (P'.one Q))
  /-- The monoidal product of objects and 1-morphisms agrees. -/
  product : Nonempty
    ((segalDiagram_hoDiagram P.monoidal).tensorFunctor ⋙ zero.equivalence.functor ≅
      zero.equivalence.functor.prod zero.equivalence.functor ⋙
        (segalDiagram_hoDiagram P'.monoidal).tensorFunctor)

/-- **Two presentations of `Tens` agree.** -/
theorem nonempty_agreement : Nonempty (Agreement P P') :=
  let ⟨zero⟩ := nonempty_labelEquivalence_zero P P'
  let one C D := (nonempty_labelEquivalence_one P P' C D).some
  let two {C D} (M N : BimodCatB C D) := (nonempty_labelEquivalence_two P P' M N).some
  ⟨{ zero, one, two
     one_comp C D E := nonempty_one_comp_iso P P' C D E (one C D).iso (one D E).iso (one C E).iso
      (one C D).map_homMk (one D E).map_homMk (one C E).map_homMk
     two_comp M N Q := nonempty_two_comp_iso P P' M N Q (two M N).iso (two N Q).iso (two M Q).iso
      (two M N).map_homMk (two N Q).map_homMk (two M Q).map_homMk
     product := nonempty_tensorFunctor_comp_iso P P' zero.iso zero.map_homMk }⟩

end TensCells

end RefinedNotions
