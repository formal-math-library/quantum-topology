import Canon.Bridge.Proofs.HigherCat.PointedMorita.Rows.Completion
import Canon.PrTensor.Presentation.Proofs.Model4.Pipeline.Universe.LevelOneComplete
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.Loops.Segal
import Canon.Other.Proofs.Lemmas.HigherCategory.SimplicialSpace.SliceSpread
import Canon.PrTensor.Presentation.Proofs.Model4.Pipeline.Space

/-!
# The replaced classified strings of grids and their completion

Where the classified strings of grids are, over one point, Segal spaces in all four directions
and their Segal maps are weak equivalences, the replacement is levelwise a 4-uple Segal space,
and the completions of the underlying 4-fold Segal spaces of its values form a symmetric
monoidal complete 4-fold Segal space.
-/

universe w

open CategoryTheory Simplicial Opposite Limits

namespace BraidedDualizability.BrTensModel.GridDiagram

open Canon Universe

/-- Completions of the fold Segal spaces underlying the values of a diagram over Segal's
category of uple Segal spaces with Segal maps weak equivalences exist, naturally, and form a
symmetric monoidal complete fold Segal space. -/
theorem exists_completion_of_isNUpleSegal {n : ℕ} [NeZero n]
    (Y : HigherCat.SegalGamma ⥤ HigherCat.NUpleSimplicialSpace.{w} n)
    (hY : ∀ j, HigherCat.IsNUpleSegal (Y.obj j))
    (kY : ∀ j K, SSet.KanComplex ((Y.obj j).obj K))
    (hs : ∀ (m : ℕ) (K : (Fin n → SimplexCategory)ᵒᵖ), HigherCat.IsWeakEquivalence
      (Pi.lift fun β : Fin m ↦ (Y.map (HigherCat.SegalGamma.segalMorphism m β)).app K)) :
    ∃ (B : HigherCat.SegalGamma ⥤ HigherCat.NUpleSimplicialSpace.{w} n)
      (i : Y ⋙ HigherCat.underlyingSegal n ⟶ B),
      (∀ j, HigherCat.IsCompletion (i.app j)) ∧ HigherCat.IsSymmetricMonoidalComplete B := by
  obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, (Nat.succ_pred (NeZero.ne n)).symm⟩
  obtain ⟨B, i, hi, -⟩ := HigherCat.Bridge.exists_completion_underlyingSegal Y hY
  exact ⟨B, i, hi,
    HigherCat.Bridge.isSymmetricMonoidalComplete_of_isCompletion_underlyingSegal i hi kY hs⟩

variable (G : GridDiagram.{w})

/-- What the classified strings of grids must satisfy for their replacement to be levelwise
4-uple Segal and symmetric monoidal. -/
structure IsSegalClassified : Prop where
  /-- The classified strings of grids have Kan values. -/
  isKan : ∀ p, SSet.KanComplex (G.gridSpace.obj p)
  /-- Over one point they are Segal spaces in every direction. -/
  isSegal : ∀ (i : Fin 4) (k : MultiSimplex 4),
    ((G.gridSpace.level 1).direction i k).IsSegalSpace
  /-- Their Segal maps are weak equivalences. -/
  segal : ∀ m k, IsWeakEquivalence (G.gridSpace.segalMap m k)

variable {G}

namespace IsSegalClassified

variable (hG : G.IsSegalClassified)

include hG

/-- The replaced grids are injectively fibrant. -/
theorem isInjectivelyFibrant_replacedGrids : IsInjectivelyFibrant G.replacedGrids :=
  InjectiveReplacement.isInjectivelyFibrant hG.isKan

/-- The Segal maps of the replaced grids are weak equivalences. -/
theorem isWeakEquivalence_segalMap_replacedGrids (m : ℕ) (k : (MultiSimplex 4)ᵒᵖ) :
    IsWeakEquivalence (G.replacedGrids.segalMap m k) :=
  GammaSpace.isWeakEquivalence_segalMap_of_levelwise
    (InjectiveReplacement.isLevelwiseWeakEquivalence_unit G.gridSpace) hG.isKan
    hG.isInjectivelyFibrant_replacedGrids.kanComplex_obj m k (hG.segal m k)

/-- The levels of the replaced grids are Segal spaces in every direction. -/
theorem isSegalSpace_direction_replacedGrids (m : ℕ) (i : Fin 4) (k : MultiSimplex 4) :
    ((G.replacedGrids.level m).direction i k).IsSegalSpace :=
  Universe.GammaSpace.isSegalSpace_direction_of_one hG.isInjectivelyFibrant_replacedGrids
    hG.isWeakEquivalence_segalMap_replacedGrids
    ((hG.isSegal i k).of_levelwise
      (MultiSimplicialSpace.isLevelwiseWeakEquivalence_direction
        (F := ((Functor.curry.map (InjectiveReplacement.unit G.gridSpace)).app (SegalGamma.mk 1) :
          G.gridSpace.level 1 ⟶ G.replacedGrids.level 1))
        (fun j ↦ InjectiveReplacement.isLevelwiseWeakEquivalence_unit G.gridSpace
          (SegalGamma.mk 1, j)) i k)
      fun _ ↦ (hG.isInjectivelyFibrant_replacedGrids.gammaLevel (SegalGamma.mk 1)).kanComplex_obj _)
    m

/-- The values of the diagram of grids are 4-uple Segal spaces. -/
theorem isNUpleSegal_upleSpace (j : HigherCat.SegalGamma) :
    HigherCat.IsNUpleSegal (G.upleSpace.obj j) :=
  HigherCat.Bridge.isNUpleSegal_of_canon
    ⟨fun _ ↦ hG.isInjectivelyFibrant_replacedGrids.kanComplex_obj _,
      hG.isSegalSpace_direction_replacedGrids _⟩

/-- The values of the diagram of grids have Kan levels. -/
theorem kanComplex_upleSpace (j : HigherCat.SegalGamma)
    (K : (Fin 4 → SimplexCategory)ᵒᵖ) : SSet.KanComplex ((G.upleSpace.obj j).obj K) :=
  hG.isInjectivelyFibrant_replacedGrids.kanComplex_obj _

/-- The Segal maps of the diagram of grids are weak equivalences. -/
theorem isWeakEquivalence_piLift_upleSpace (m : ℕ) (K : (Fin 4 → SimplexCategory)ᵒᵖ) :
    HigherCat.IsWeakEquivalence
      (Pi.lift fun β : Fin m ↦
        (G.upleSpace.map (HigherCat.SegalGamma.segalMorphism m β)).app K) := by
  have e : (fun β : Fin m ↦ (G.upleSpace.map (HigherCat.SegalGamma.segalMorphism m β)).app K) =
      fun β : Fin m ↦ (G.replacedGrids.levelMap (SegalGamma.proj m β)).app K := funext fun β ↦
    congrArg (fun t ↦ (G.replacedGrids.levels.map t).app K)
      (HigherCat.Bridge.toCanonGamma_map_segalMorphism m β)
  rw [e]
  exact (HigherCat.Bridge.isWeakEquivalence_iff _).1
    (hG.isWeakEquivalence_segalMap_replacedGrids m K)

/-- Completions of the 4-fold Segal spaces underlying the values of the diagram of grids exist,
naturally, and form a symmetric monoidal complete 4-fold Segal space. -/
theorem exists_completion :
    ∃ (B : HigherCat.SegalGamma ⥤ HigherCat.NUpleSimplicialSpace.{w} 4)
      (i : G.upleSpace ⋙ HigherCat.underlyingSegal 4 ⟶ B),
      (∀ j, HigherCat.IsCompletion (i.app j)) ∧
        HigherCat.IsSymmetricMonoidalComplete B := by
  exact exists_completion_of_isNUpleSegal (n := 4) G.upleSpace hG.isNUpleSegal_upleSpace
    hG.kanComplex_upleSpace hG.isWeakEquivalence_piLift_upleSpace

end IsSegalClassified

end BraidedDualizability.BrTensModel.GridDiagram
