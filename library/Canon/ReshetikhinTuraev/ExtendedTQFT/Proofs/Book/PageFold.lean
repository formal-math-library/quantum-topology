/-
The closed 2-cell of an open book as a fold, the monodromy and a cofold.
-/
import Canon.ReshetikhinTuraev.ExtendedTQFT.Proofs.Book.FoldSplit

/-!
# The page of an open book as a fold

The closed 2-cell of an open book is a 2-cell from the identity to the page followed by its reverse,
the monodromy on the page, and a 2-cell back to the identity.  A reversal of 2-cells exchanges the
first and the third, and for the data of the circle built from a pair of pants and a disc the first
is a fold.

## Main definitions

* `PlanarBook.pageUnit`, `PlanarBook.pageCounit`: the first and the third 2-cell.

## Main results

* `PlanarBook.closed_eq`: the closed 2-cell in three steps.
* `PlanarBook.rev_pageCounit`: the third 2-cell is the reversal of the first.
* `PlanarBook.isFold_pageUnit`: the first 2-cell is a fold.
-/

open CategoryTheory CategoryTheory.Bicategory
open BordismB Oriented Oriented.CobBicat BordismPresentation.Model

noncomputable section

namespace FurtherProofs.PlanarBook

section Bicategory

universe w v u

variable {N : SymMonBicat.{w, v, u}} (D : ModularObjectData N)

/-- The 2-cell from the identity of the unit object to the page followed by its reverse. -/
def pageUnit (n : ℕ) : 𝟙 N.monoidal.tensorUnit.unit ⟶
    (D.unit ≫ coproduct D n) ≫ product D n ≫ D.counit :=
  D.nu ≫ D.unit ◁ (λ_ D.counit).inv ≫ D.unit ◁ split D n ▷ D.counit ≫
    D.unit ◁ (α_ _ _ _).hom ≫ (α_ _ _ _).inv

/-- The 2-cell from the page followed by its reverse to the identity of the unit object. -/
def pageCounit (n : ℕ) : (D.unit ≫ coproduct D n) ≫ product D n ≫ D.counit ⟶
    𝟙 N.monoidal.tensorUnit.unit :=
  (α_ _ _ _).hom ≫ D.unit ◁ (α_ _ _ _).inv ≫ D.unit ◁ join D n ▷ D.counit ≫
    D.unit ◁ (λ_ D.counit).hom ≫ D.nuDagger

/-- **The closed 2-cell of an open book in three steps.** -/
theorem closed_eq {n : ℕ} (b : product D n ⟶ product D n) :
    closed D b = pageUnit D n ≫ (D.unit ≫ coproduct D n) ◁ (b ▷ D.counit) ≫ pageCounit D n := by
  unfold closed close traceCell pageUnit pageCounit
  bicategory

variable {D} {R : CellReversal N} (hD : IsReversedData R D)
include hD

/-- The reversal exchanges `join` with `split`. -/
theorem rev_join : ∀ n, R.rev (join D n) = split D n
  | 0 => hD.rev_mu
  | n + 1 => by
    refine (congrArg R.rev (join_step _ _ (join D n))).trans
      (Eq.trans ?_ (split_step _ _ (split D n)).symm)
    rw [R.rev_comp, R.rev_comp, R.rev_comp, R.rev_comp, R.rev_whiskerLeft, R.rev_whiskerLeft,
      R.rev_whiskerLeft, R.rev_whiskerRight, R.rev_leftTensorCounit, R.rev_associator,
      R.rev_associator_inv, R.rev_leftUnitor, hD.rev_epsilon, rev_join n]
    simp only [Category.assoc]

/-- The reversal exchanges the third step of the closed 2-cell with the first. -/
theorem rev_pageCounit (hν : R.rev D.nuDagger = D.nu) (n : ℕ) :
    R.rev (pageCounit D n) = pageUnit D n := by
  unfold pageUnit pageCounit
  rw [R.rev_comp, R.rev_comp, R.rev_comp, R.rev_comp, R.rev_whiskerLeft, R.rev_whiskerLeft,
    R.rev_whiskerLeft, R.rev_whiskerRight, R.rev_associator, R.rev_associator_inv,
    R.rev_leftUnitor, rev_join hD n, hν]
  simp only [Category.assoc]

end Bicategory

/-- **The first step of the closed 2-cell is a fold** of the page and its reverse. -/
theorem isFold_pageUnit {I : BuildInput} (hI : I.IsCircleInput) (n : ℕ) :
    IsFold (S := glue I.data.unit (coproduct I.data (n + 1)))
      (S' := glue (product I.data (n + 1)) I.data.counit) (pageUnit I.data (n + 1)) := by
  obtain ⟨W, q, hW, hq⟩ := hI.nu
  let U : BordismB (.empty 1) circle := I.unit
  let r : U.carrier ≃ₜ (BordismB.reverse U).carrier := Homeomorph.refl U.carrier
  have : Nonempty ((ClosedOrientedManifold.empty 1).carrier ⊕
      (power I.data (n + 1)).as.carrier) := ⟨.inr (.inl (1 : Circle))⟩
  exact IsFold.comp (r := r) (fun _ _ => rfl) (fun _ => rfl) hW hq (isFold_split hI (n + 1))

end FurtherProofs.PlanarBook
