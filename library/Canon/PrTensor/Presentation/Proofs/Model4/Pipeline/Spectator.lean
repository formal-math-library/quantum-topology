import Canon.PrTensor.Presentation.Proofs.Model4.Pipeline.ClassifyPullback
import Canon.PrTensor.Presentation.Proofs.Model4.Pipeline.StringSpace

/-!
# Fixing one of the first two indices of a space of four directions

Fixing the first or the second of four indices commutes with classification along the third
direction, which becomes the second of three.

## Main results

* `BraidedDualizability.BrTensModel.classifyFirstIso`, `classifySecondIso`
-/

universe w

noncomputable section

open CategoryTheory Simplicial Opposite

namespace BraidedDualizability.BrTensModel

open Canon Canon.MultiSimplicialSpace

/-- Lines along the direction of strings with the first index fixed, at one multi-index. -/
def lineFirstApp (a : SimplexCategory) (k : MultiSimplex 3) :
    (directionFunctors 1 ⋙ (Functor.whiskeringRight _ _ _).obj (insertFirst a)).obj k ≅
      (insertFirst a ⋙ directionFunctors 2).obj k :=
  NatIso.ofComponents (fun b ↦ Pi.isoMk fun l ↦ eqToIso (by fin_cases l <;> rfl))
    fun f ↦ funext fun l ↦ by fin_cases l <;> rfl

/-- Lines along the direction of strings with the first index fixed. -/
def lineFirst (a : SimplexCategory) :
    directionFunctors 1 ⋙ (Functor.whiskeringRight _ _ _).obj (insertFirst a) ≅
      insertFirst a ⋙ directionFunctors 2 :=
  NatIso.ofComponents (lineFirstApp a)
    fun u ↦ NatTrans.ext (funext fun b ↦ funext fun l ↦ by fin_cases l <;> rfl)

/-- Lines along the direction of strings with the second index fixed, at one multi-index. -/
def lineSecondApp (q : SimplexCategory) (k : MultiSimplex 3) :
    (directionFunctors 1 ⋙ (Functor.whiskeringRight _ _ _).obj (insertSecond q)).obj k ≅
      (insertSecond q ⋙ directionFunctors 2).obj k :=
  NatIso.ofComponents (fun b ↦ Pi.isoMk fun l ↦ eqToIso (by fin_cases l <;> rfl))
    fun f ↦ funext fun l ↦ by fin_cases l <;> rfl

/-- Lines along the direction of strings with the second index fixed. -/
def lineSecond (q : SimplexCategory) :
    directionFunctors 1 ⋙ (Functor.whiskeringRight _ _ _).obj (insertSecond q) ≅
      insertSecond q ⋙ directionFunctors 2 :=
  NatIso.ofComponents (lineSecondApp q)
    fun u ↦ NatTrans.ext (funext fun b ↦ funext fun l ↦ by fin_cases l <;> rfl)

/-- With the first index fixed, the direction of strings is the third one. -/
def embeddingFirst (a : SimplexCategory) : DirectionEmbedding (insertFirst a) 1 2 where
  line := lineFirst a
  zero k := Pi.isoMk fun l ↦ eqToIso (by fin_cases l <;> rfl)
  map_toZeroAbove k := funext fun l ↦ by
    fin_cases l
    · rfl
    · rfl
    · rfl
    · exact Subsingleton.elim (α := _ ⟶ (⦋0⦌ : SimplexCategory)) _ _
  index := Iso.refl _

/-- With the second index fixed, the direction of strings is the third one. -/
def embeddingSecond (q : SimplexCategory) : DirectionEmbedding (insertSecond q) 1 2 where
  line := lineSecond q
  zero k := Pi.isoMk fun l ↦ eqToIso (by fin_cases l <;> rfl)
  map_toZeroAbove k := funext fun l ↦ by
    fin_cases l
    · rfl
    · rfl
    · rfl
    · exact Subsingleton.elim (α := _ ⟶ (⦋0⦌ : SimplexCategory)) _ _
  index := Iso.refl _

/-- Fixing the first index commutes with classification along strings. -/
def classifyFirstIso (a : SimplexCategory) (X : GammaSpace.{w} 4) :
    restrictIndices (insertFirst a) (GammaSpace.classify 2 X) ≅
      GammaSpace.classify 1 (restrictIndices (insertFirst a) X) :=
  (embeddingFirst a).classifyGammaIso X

/-- Fixing the second index commutes with classification along strings. -/
def classifySecondIso (q : SimplexCategory) (X : GammaSpace.{w} 4) :
    restrictIndices (insertSecond q) (GammaSpace.classify 2 X) ≅
      GammaSpace.classify 1 (restrictIndices (insertSecond q) X) :=
  (embeddingSecond q).classifyGammaIso X

end BraidedDualizability.BrTensModel
