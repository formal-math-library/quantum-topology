/-
Tests of the duality of the category of coloured ribbon graphs.
-/
import Canon.Lemmas.Links3.Tangle.IsotopyWrithe
import Canon.Published3.Tangle.RibbonGraphDuality

/-!
# Tests for the duality of the category of coloured ribbon graphs

* The dual of the dual of a row is the row, the dual of a tensor product is the tensor product of
  the duals in the opposite order, and the empty row is its own dual. A strand that runs upwards is
  not its own dual.
* The duality morphisms of one strand are a cup and a cap, on both sides, and no crossing occurs in
  them.
-/

namespace Published3.RibbonGraphDualitySanity

open CategoryTheory MonoidalCategory Diagram.Layered Piece RibbonGraphCat

universe u v

variable {I : Type u} {K : Type v} {bot top : K → List (TangleEnd I)}

/-- The dual of the dual of a row is the row. -/
theorem dual_dual (X : RibbonGraphCat bot top) : dual (dual X) = X :=
  RibbonGraphCat.ext (dualEnds_dualEnds X.ends)

/-- The dual of a tensor product, and of the unit. -/
theorem dual_tensor (X Y : RibbonGraphCat bot top) :
    dual (X ⊗ Y) = dual Y ⊗ dual X ∧ dual (𝟙_ (RibbonGraphCat bot top)) = 𝟙_ _ :=
  ⟨RibbonGraphCat.ext (show dualEnds (X.ends ++ Y.ends) = dualEnds Y.ends ++ dualEnds X.ends by
    simp [dualEnds]), rfl⟩

/-- A strand that runs upwards is not its own dual. -/
theorem dual_ne (i : I) : dual (⟨[(i, true)]⟩ : RibbonGraphCat bot top) ≠ ⟨[(i, true)]⟩ := by
  intro h
  have h1 : [(i, false)] = [(i, true)] := congrArg ends h
  simp at h1

/-- The chosen right dual is the dual row. -/
theorem rightDual_eq (X : RibbonGraphCat bot top) : (Xᘁ : RibbonGraphCat bot top) = dual X :=
  rfl

/-- The coevaluation of one strand is a cup and the evaluation is a cap. -/
theorem exactPairing_one (a : TangleEnd I) :
    (exactPairing (⟨[a]⟩ : RibbonGraphCat bot top)).coevaluation' =
        homMk ⟨[([], cup a, [])], rfl, rfl⟩ ∧
      (exactPairing (⟨[a]⟩ : RibbonGraphCat bot top)).evaluation' =
        homMk ⟨[([], cap a, [])], rfl, rfl⟩ :=
  ⟨rfl, rfl⟩

/-- On the other side, the coevaluation of one strand is the cup in the other direction and the
evaluation is the cap in the other direction, without a crossing. -/
theorem exactPairingDual_one (i : I) (up : Bool) :
    (exactPairingDual (⟨[(i, up)]⟩ : RibbonGraphCat bot top)).coevaluation' =
        homMk ⟨[([], cup (i, !up), [])], rfl, by cases up <;> rfl⟩ ∧
      (exactPairingDual (⟨[(i, up)]⟩ : RibbonGraphCat bot top)).evaluation' =
        homMk ⟨[([], cap (i, !up), [])], by cases up <;> rfl, rfl⟩ :=
  ⟨rfl, rfl⟩

/-- The evaluation on the other side is not the evaluation behind a crossing: the two differ by a
curl. -/
theorem exactPairingDual_evaluation_ne [IsEmpty K] (a : TangleEnd I) :
    (exactPairingDual (⟨[a]⟩ : RibbonGraphCat bot top)).evaluation' ≠
      homMk ⟨[([], cross a a.flip true, []), ([], cap a, [])], rfl, rfl, rfl⟩ := by
  intro h
  have h1 := SlicedTangle.Isotopic.writhe_eq
    (Quotient.exact (s := isotopy bot top [a, a.flip] []) h)
  have h2 : wordSum (K := K) ElementaryTangle.sign [([], cap a.flip, [])] =
      wordSum (K := K) ElementaryTangle.sign
        [([], cross a a.flip true, []), ([], cap a, [])] := h1
  obtain ⟨i, up⟩ := a
  cases up <;> simp [wordSum, ElementaryTangle.sign, cross, cap, TangleEnd.flip] at h2

end Published3.RibbonGraphDualitySanity
