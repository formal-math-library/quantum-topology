/-
Good marked cells read on 2-morphisms of a witness marking.
-/
import Canon.PrTensor.FramedFieldTheory.Proofs.Rigid.Part.GoodCells

/-!
# Marked cells of edges under a witness marking

An edge of the 1-morphisms of a witness marking that is read as a marked 2-cell with the marked
rows of its faces is good exactly when its 2-morphism is good for the pointings of its sides.

* `BraidedDualizability.RigidField.IsWitnessMarking.mem_goodMarked_iff`: the criterion.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*,
Theorem 5.16.
-/

noncomputable section

universe u

open CategoryTheory Bicategory Simplicial Opposite HigherCat HigherCat.Bridge
  HigherCat.NUpleSimplicialSpace PrTensor
open CobordismLow.DimensionTwo.DualPart

namespace BraidedDualizability.RigidField

open Reading LevelOne FramedPart

variable {k : Type u} [Field k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} 4}
  {P : BrTensPresentation (⊤ : SubBrTens k) A} {e : (A.obj (0 : ℕ)).Obj}
  {hP : BrTensPresentation.IsStrictAtUnitTwo P e} {R : SubBrTens k} {hA : IsSymmetricMonoidal A}
  {W : SimplicialObject (SimplicialObject SSet.{u + 1})}
  {σ : W _⦋0⦌ ⟶ discreteSpace (((pointSpace P hP R).obj (1 : ℕ)) _⦋0⦌)} {hW : IsMarked σ}
  {Φ : W ⟶ pinned ((A.obj (1 : ℕ)).cells 1)}
  {hΦ : ∀ x : levelPoint W 0, markOf (pinnedMark _) (mapPoint Φ x) =
    endMark P hP R (markOf σ x)}
  {mark : ∀ a : ℕ, levelPoint W a → markedRow P hP R hA a}
  (H : IsWitnessMarking hA σ Φ mark)

include H

/-- **A marked cell of an edge is good exactly when the 2-morphism of the edge is.** -/
theorem IsWitnessMarking.mem_goodMarked_iff {a b : MarkedBicat hW} {s t : a ⟶ b} (μ : s ⟶ t)
    {c : ((W _⦋1⦌) _⦋1⦌) _⦋0⦌} (hμ : HoPoint.arrow μ = HoArrow.ofEdge c)
    (w : (((markedSpace P hP R hA).obj (1 : ℕ)).obj (op squareShape)) _⦋0⦌)
    (h₀ : repointedObject (underCell P hP R hA (K := squareShape) w) (0 : Fin 2) = a.mark)
    (h₁ : repointedObject (underCell P hP R hA (K := squareShape) w) (1 : Fin 2) = b.mark)
    (hpin : repointedPin (underCell P hP R hA (K := squareShape) w) =
      ((Φ.app (op ⦋1⦌)).app (op ⦋1⦌)).app (op ⦋0⦌) c)
    (hs : markClassAt P hP R hA (K := squareShape) w (0 : Fin 2) (0 : Fin 2) 1 (Fin.zero_le _) =
      HoPoint.arrow ((witnessChainMarking mark s.edge).pointing 0 1 (Fin.zero_le _)))
    (ht : markClassAt P hP R hA (K := squareShape) w (1 : Fin 2) (0 : Fin 2) 1 (Fin.zero_le _) =
      HoPoint.arrow ((witnessChainMarking mark t.edge).pointing 0 1 (Fin.zero_le _))) :
    w ∈ goodMarked P hP R hA ↔
      IsGood P (markedComparison P.complete) R (H.pointing (hΦ := hΦ) s)
        (H.pointing (hΦ := hΦ) t)
        (markPoint a.mark ◁ (witnessMap hW Φ hΦ).pseudofunctor.map₂ μ) := by
  refine RigidField.mem_goodMarked_iff w h₀ h₁ _ _ _ ?_ ((H.arrow_pointing s).trans hs.symm)
    ((H.arrow_pointing t).trans ht.symm)
  change HoPoint.arrow ((witnessMap hW Φ hΦ).cell μ) = _
  refine (IsPinned.arrow_mapCell _ _ _ _).trans ?_
  refine (congrArg (HoArrow.map _) hμ).trans ((HoArrow.map_ofEdge _ c).trans ?_)
  exact congrArg HoArrow.ofEdge hpin.symm

end BraidedDualizability.RigidField

end
