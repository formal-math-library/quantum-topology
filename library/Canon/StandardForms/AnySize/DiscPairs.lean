import Canon.CobordismLurie.AnyUniverse
import Canon.CobordismProgram.CalabiYau
import Canon.Lemmas.HigherCat.Strictification
import Canon.StandardForms.AnySize.OnObjects

/-!
# Theories on surfaces at the round discs, in any universe

Let `C` be a symmetric monoidal complete 2-fold Segal space in any universe, to which the small
bordisms are lifted.  A theory on the noncompact part of the surfaces with values in `C` restricts
to 0- and 1-manifolds, and its values on the round discs are 2-morphisms of `C` from its values on
the boundary circles to its value on the empty 1-manifold.  The round discs in the planes of `ℝ^∞`
form a classifying space of the rotations, with their boundary circles as the universal family of
circles, so a family of 2-morphisms over the round discs is a 2-morphism that is equivariant for the
rotations.

## Main definitions

* `StandardForms.AnySize.liftedEvalDiscs E C`: the map that sends a theory on the lifted noncompact
  part to its restriction to 0- and 1-manifolds and its values on the round discs.
* `StandardForms.AnySize.liftedEvalOrientedPoint E C x b`: the value of a theory on 1-manifolds at
  an oriented point.
-/

universe w

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat
  HigherBord Bundle CobordismProgram
open CobordismLurie (liftGamma liftSSet)
open HigherCat.NUpleSimplicialSpace (truncation)

namespace StandardForms.AnySize

noncomputable section

section Families

variable (C : SegalGamma ⥤ NUpleSimplicialSpace.{w} (1 + 1)) (K : SSet.{w})

/-- The families over `K` of 2-morphisms of `C` with sides identified with the unit. -/
abbrev cellFamilies : SSet.{w} :=
  coherentNat ((Functor.const (Ends × UnitalArrowShape)).obj K)
    (unitalCellIndex ⋙ Functor.uncurry.obj C)

/-- The families over `K` of 1-morphisms of `C` with ends identified with the unit. -/
abbrev arrowFamilies : SSet.{w} :=
  coherentNat ((Functor.const UnitalArrowShape).obj K)
    (unitalArrowIndex ⋙ Functor.uncurry.obj (C ⋙ truncation 1 1))

/-- Source (`j = 0`) or target (`j = 1`) of a family of 2-morphisms. -/
def cellEnds (j : Fin 2) : cellFamilies C K ⟶ arrowFamilies C K :=
  coherentNat.reindex (Prod.sectR (C := Ends) (some j) UnitalArrowShape) _ _ ≫
    coherentNat.postcomp _ (Functor.whiskerRight (heightFace j) (Functor.uncurry.obj C))

end Families

variable {X : Type} [TopologicalSpace X] (E : X → Type) [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)] [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 2)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 2)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 2)) E]
  (C : SegalGamma ⥤ NUpleSimplicialSpace.{w} (1 + 1))

/-- The data of a Calabi–Yau object, with no condition on them: a theory on the lifted 0- and
1-manifolds and a family of 2-morphisms over the round discs. -/
abbrev calabiYauData : SSet.{w} :=
  (symmMonoidalFun (liftGamma.{w} (oneDimensional E)) (C ⋙ truncation 1 1)).core ⊗
    cellFamilies C (liftSSet.{w} (roundDiscs E : SSet.{0}))

section Theories

/-- The restriction of a theory to objects and 1-morphisms. -/
def theoryRestrict : (symmMonoidalFun (liftGamma.{w} (ncPart E)) C).core ⟶
    (symmMonoidalFun (liftGamma.{w} (oneDimensional E)) (C ⋙ truncation 1 1)).core :=
  coherentNat.precomp (symmMonoidalFun.pointCell (liftGamma.{w} (ncPart E))) _ ≫
    coherentNat.reindex lowIndex _ _ ≫
      coherentNat.precomp (fst _ _ : objectsDiagram (liftGamma.{w} (oneDimensional E)) ⟶
        Functor.uncurry.obj (liftGamma.{w} (oneDimensional E))) _

/-- The values of a theory on the round discs and their faces. -/
def discValues : (symmMonoidalFun (liftGamma.{w} (ncPart E)) C).core ⟶
    cellFamilies C (liftSSet.{w} (roundDiscs E : SSet.{0})) :=
  coherentNat.precomp (symmMonoidalFun.pointCell (liftGamma.{w} (ncPart E))) _ ≫
    coherentNat.reindex unitalCellIndex _ _ ≫
      coherentNat.precomp (Functor.whiskerRight (roundDiscFaces E) SSet.uliftFunctor.{w, 0} :
        (Functor.const (Ends × UnitalArrowShape)).obj (liftSSet.{w} (roundDiscs E : SSet.{0})) ⟶
          unitalCellIndex ⋙ Functor.uncurry.obj (liftGamma.{w} (ncPart E))) _

/-- The map that sends a theory `Z` on the lifted noncompact part of the surfaces to the pair
`(Z₀, η)` of its restriction to 0- and 1-manifolds and its values on the round discs, read as
2-morphisms from their boundary circles to the empty 1-manifold.

See more: lurie-classification-tft-cobordism-hypothesis p.94
See more: lurie-classification-tft-cobordism-hypothesis p.54
Convention: the assignment of Theorem 4.2.11, Z ↦ (Z(∗), η = Z(disc)), Z(∗) as the theory Z₀ on 1-manifolds that it determines; discs run circle → ∅, as η does in §4.2 (§3.1: ∅ → circle); theories on all bordisms restrict to the noncompact part; discs move, so η is equivariant; the equivalence is the theorem. -/
def liftedEvalDiscs (_hC : IsSymmetricMonoidalComplete C) :
    (symmMonoidalFun (liftGamma.{w} (ncPart E)) C).core ⟶ calabiYauData E C :=
  lift (theoryRestrict E C) (discValues E C)

/-- The value of a theory on the lifted 0- and 1-manifolds at the lift of the point with the
orientation of an orthonormal frame `b` of the fibre of `E` over `x`, an object of the
`(∞,1)`-category under `C`.

See more: lurie-classification-tft-cobordism-hypothesis p.92
Convention: Z ↦ Z(∗) of p.92 on spaces of objects; the point is thickened to a square with the frame b, so it is positive or negative as b is; the theories are those on the levels (k, 0) of the lifted noncompact part, oriented when E is an orientation bundle. -/
def liftedEvalOrientedPoint (x : X) (b : OrthonormalBasis (Fin 2) ℝ (E x)) :
    (symmMonoidalFun (liftGamma.{w} (oneDimensional E)) (C ⋙ truncation 1 1)).core ⟶
      ((C ⋙ truncation 1 1).obj (1 : ℕ)).core :=
  symmMonoidalFun.evalObj (A := liftGamma.{w} (oneDimensional E)) (C ⋙ truncation 1 1)
    (ULift.up (oneDimensional.point E x b))

end Theories

/-- The values of a theory on the boundary circles (`j = 0`) or the empty targets (`j = 1`) of the
round discs. -/
def boundaryValues (j : Fin 2) :
    (symmMonoidalFun (liftGamma.{w} (oneDimensional E)) (C ⋙ truncation 1 1)).core ⟶
      arrowFamilies C (liftSSet.{w} (roundDiscs E : SSet.{0})) :=
  coherentNat.precomp (symmMonoidalFun.pointCell (liftGamma.{w} (oneDimensional E))) _ ≫
    coherentNat.reindex unitalArrowIndex _ _ ≫
      coherentNat.precomp (Functor.whiskerRight (discFace E j) SSet.uliftFunctor.{w, 0} :
        (Functor.const UnitalArrowShape).obj (liftSSet.{w} (roundDiscs E : SSet.{0})) ⟶
          unitalArrowIndex ⋙ Functor.uncurry.obj (liftGamma.{w} (oneDimensional E))) _

end

end StandardForms.AnySize
