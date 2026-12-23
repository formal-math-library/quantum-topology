/-
A part of the pointed space is injective on cells.
-/
import Canon.PrTensor.FramedFieldTheory.Proofs.BrFusPart.Part.Laws
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.DualsFull
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.PartChain

/-!
# Injectivity of a part of the pointed space

A union of components of the pointed space is injective on 1- and 2-cells over the presented
space, since the change of objects is and component inclusions are.

* `BraidedDualizability.FFT.injectiveOnCells_pointedPart`: the injectivity.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*,
Theorem 5.21.
-/

noncomputable section

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace PrTensor
open CobordismLow.DimensionTwo.DualPart CobordismLow.DualLink

namespace BraidedDualizability.FFT

open Reading LevelOne FramedPart RigidField

variable {k : Type u} [Field k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} 4}
  {P : BrTensPresentation (⊤ : SubBrTens k) A} {e : (A.obj (0 : ℕ)).Obj}
  {hP : BrTensPresentation.IsStrictAtUnitTwo P e} {R : SubBrTens k}

section

variable {m : ℕ} {J : Type*} [Category J] {B : J ⥤ NUpleSimplicialSpace.{u} (m + 1)}
  {Q : J ⥤ SSet.{u}} {g : Q ⟶ B ⋙ objectSpace m}

/-- A component inclusion into a change of objects is injective on 1- and 2-cells over the
original space. -/
theorem injectiveOnCells_repointed_componentInclusion {j : J} [SSet.KanComplex (Q.obj j)]
    (hm : 0 < m) (hB : IsNUpleSegal (B.obj j)) {D : J ⥤ NUpleSimplicialSpace.{u} (m + 1)}
    (ι : D ⟶ repointed B g) (hι : ∀ K, IsComponentInclusion ((ι.app j).app K)) :
    InjectiveOnCells (Bridge.cellsMap 1 ((ι ≫ repointedι B g).app j)) := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  rw [NatTrans.comp_app]
  refine injectiveOnCells_cellsMap_comp ?_ (injectiveOnCells_cellsMap_repointedι hB)
  exact injectiveOnCells_of_componentInclusion (fun _ _ => hι _)
    fun a => (isNUpleSegal_repointed hB).isSegalSpace_cells_row (by omega) a

end

/-- A part of the pointed space is injective on 1- and 2-cells over the presented space. -/
theorem injectiveOnCells_pointedPart (hA : IsSymmetricMonoidal A)
    {D : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} 4} {ι : D ⟶ pointed P hP R}
    (hι : ∀ K, IsComponentInclusion ((ι.app (1 : ℕ)).app K)) :
    InjectiveOnCells (Bridge.cellsMap 1
      ((ι ≫ repointedι A (pointSpaceTarget P hP R)).app (1 : ℕ))) := by
  have := kanComplex_pointSpace P hP R hA (1 : ℕ)
  exact injectiveOnCells_repointed_componentInclusion (m := 3) (by decide) (hA.1 (1 : ℕ)).1 ι hι

end BraidedDualizability.FFT

end
