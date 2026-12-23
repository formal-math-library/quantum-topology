import Canon.HigherCat.DwyerKan.Witnesses.LevelwiseEquivalence
import Canon.Lemmas.Tangle.Higher.EmptyLevel
import Canon.TangleGeneral.Values.Proofs.Forced.Slabs
import Canon.TangleGeneral.Values.Proofs.ForcedUnits.Zigzag

/-!
# Idle empty edges

Empty tangles over any two families of intervals are joined by paths, so an edge of empty tangles
is idle.  The cubic of a birth is between the lowest and the highest time over the box of one of
the two cuts, so there a member along it is empty below and above.

## Main results

* `TangleGeneral.Values.isIdleEdge_of_intN`: edges in the image of the intervals are idle.
* `TangleGeneral.Values.neg_eight_le_cubic`, `cubic_le_eight`: the cubic over the two boxes.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge HigherBord HigherTangle
open CobordismLow.DimensionTwo (DualPart.cellIndex)

noncomputable section

namespace TangleGeneral.Values

/-- The families of intervals of one level form one component. -/
theorem π₀_mk_intN_eq {n : ℕ} {K : (Fin n → SimplexCategory)ᵒᵖ}
    (I I' : ((IntN n).obj K) _⦋0⦌) : SSet.π₀.mk I = SSet.π₀.mk I' := by
  have h : ∀ I, SSet.π₀.mk I = SSet.π₀.mk (IntN.unit n K) := fun I => by
    have e := congrFun (mapπ₀_eq_of_homotopyClass_mk_eq
      (HomotopyClass.mk_eq_of_homotopy (IntN.homotopy n K))) (SSet.π₀.mk I)
    rwa [SSet.mapπ₀_id_apply, SSet.mapπ₀_mk] at e
  exact (h I).trans (h I').symm

/-- An edge in the image of the intervals is idle: it is joined to a degenerate one. -/
theorem isIdleEdge_of_intN {j : ℕ} {T : Local.Diagram (j + 2)} (E : IntN (j + 2) ⟶ T)
    {e : levelPoint (NUpleSimplicialSpace.cells 1 (plane j T)) 1}
    {I : ((IntN (j + 2)).obj ((planeIndex j).op.obj (op (DualPart.cellIndex 1 0)))) _⦋0⦌}
    (he : e = (E.app _).app (op ⦋0⦌) I) : IsIdleEdge e := by
  let F := Functor.whiskerLeft (planeIndex j).op E
  let x := (F.app (op (DualPart.cellIndex 0 0))).app (op ⦋0⦌) (IntN.unit _ _)
  refine ⟨x, ?_⟩
  let u := ((cellIndexFunctor 1 2).map ((SimplexCategory.σ (0 : Fin 1), 𝟙 ⦋0⦌) :
    ((⦋1⦌, ⦋0⦌) : SimplexCategory × SimplexCategory) ⟶ (⦋0⦌, ⦋0⦌))).op
  rw [he]
  refine Eq.trans ((SSet.mapπ₀_mk (F.app _) _).symm.trans
    ((congrArg (SSet.mapπ₀ _) (π₀_mk_intN_eq _
      ((((planeIndex j).op ⋙ IntN (j + 2)).map u).app (op ⦋0⦌) (IntN.unit _ _)))).trans
        (SSet.mapπ₀_mk (F.app _) _))) (congrArg SSet.π₀.mk ?_)
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (F.naturality u) (op ⦋0⦌)) (IntN.unit _ _)

variable {σ : ℝ}

/-- Above the left bound the cubic is above the bottom time. -/
theorem neg_eight_le_cubic {τ : ℝ} (h : -13 / 10 < τ) : -8 ≤ τ ^ 3 - 3 * τ := by
  nlinarith [mul_nonneg (sq_nonneg (τ - 1)) (by linarith : (0 : ℝ) ≤ τ + 2)]

/-- Below the right bound it is below the top time. -/
theorem cubic_le_eight {τ : ℝ} (h : τ < 13 / 10) : τ ^ 3 - 3 * τ ≤ 8 := by
  nlinarith [mul_nonneg (sq_nonneg (τ + 1)) (by linarith : (0 : ℝ) ≤ 2 - τ)]

end TangleGeneral.Values

end
