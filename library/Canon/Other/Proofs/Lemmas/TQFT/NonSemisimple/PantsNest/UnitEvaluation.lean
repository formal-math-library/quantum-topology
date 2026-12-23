import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.PantsNest.Evaluation
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.PantsShell.Evaluation

/-!
# The picture of round pants with a unit sphere

Round pants with a unit in one hole leave two vertical ends `V₀` round the line of a degree: a
coupon from the line to itself, a minimum beside the left end and a maximum that joins them. The
picture has the value of vertical strands.

## Main definitions

* `Canon.UnrolledWeightModule.unitEnds`, `unitDiagram`, `unitPlainDiagram`.

## Main results

* `Canon.UnrolledWeightModule.eval_unitDiagram`
-/

noncomputable section

open CategoryTheory MonoidalCategory

namespace Canon.UnrolledWeightModule

open SlicedTangle

variable (r : ℕ) [r.AtLeastTwo] (l : ℤ)

/-- The ends: `V₀` downward, the line of the degree, `V₀` upward. -/
abbrev unitEnds : List (TangleEnd (UnrolledWeightModule r)) :=
  [(highestWeightModule r 0, false)] ++ lineEnds r (degreeIndices r [l]) ++
    [(highestWeightModule r 0, true)]

/-- The slices of the picture of the pants with the unit. -/
def unitSlices : List (Slice (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))) :=
  [⟨[(highestWeightModule r 0, false)],
      fusionGenerator (degreeIndices r [l]) (degreeIndices r [l]) rfl,
      [(highestWeightModule r 0, true)]⟩,
    ⟨[(highestWeightModule r 0, false)], .cup (highestWeightModule r 0, true),
      lineEnds r (degreeIndices r [l]) ++ [(highestWeightModule r 0, true)]⟩,
    ⟨[], .cap (highestWeightModule r 0, false), unitEnds r l⟩]

/-- The picture of the pants with the unit. -/
def unitDiagram :
    SlicedTangle _ (CouponColour (UnrolledWeightModule r)) (unitEnds r l) (unitEnds r l) :=
  ⟨unitSlices r l, by
    simp [unitSlices, IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt, TangleEnd.flip]⟩

/-- Vertical strands. -/
def unitPlainDiagram :
    SlicedTangle _ (CouponColour (UnrolledWeightModule r)) (unitEnds r l) (unitEnds r l) :=
  ⟨[], rfl⟩

variable {r} in
/-- A coupon from a line to itself may be left out. -/
theorem evalEq_fusionGenerator_self (s : List ℤ) :
    EvalEq id (fun _ _ f => f)
      [(⟨[], fusionGenerator (r := r) s s rfl, []⟩ :
          Slice _ (CouponColour (UnrolledWeightModule r)))] [] := by
  have hp : IsPath (lineEnds r s)
      [(⟨[], fusionGenerator (r := r) s s rfl, []⟩ :
          Slice _ (CouponColour (UnrolledWeightModule r)))] (lineEnds r s) := by
    simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]
  refine ⟨lineEnds r s, lineEnds r s, hp, rfl, ?_⟩
  simp only [evalPath]
  refine eq_of_heq ((eqToHom_comp_heq ..).trans ((comp_eqToHom_heq ..).trans
    ((padEnds_nil_nil_heq id _).trans ?_)))
  exact (heq_of_eq (lineFusionLabel_box_self s)).trans (heq_of_eq (eqToHom_refl _ rfl).symm)

/-- The picture of the pants with the unit has the value of vertical strands. -/
theorem eval_unitDiagram :
    (unitDiagram r l).eval id (fun _ _ f => f) =
      (unitPlainDiagram r l).eval id (fun _ _ f => f) := by
  set G : ∀ ⦃u v : List (TangleEnd (UnrolledWeightModule r))⦄,
    CouponColour (UnrolledWeightModule r) u v → (endsObject id u ⟶ endsObject id v) :=
    fun _ _ f => f
  obtain ⟨d₁, hd₁, e₁⟩ := exists_eval_eq_of_evalEq id G (unitDiagram r l)
    (before := [])
    (after := [⟨[(highestWeightModule r 0, false)], .cup (highestWeightModule r 0, true),
        lineEnds r (degreeIndices r [l]) ++ [(highestWeightModule r 0, true)]⟩,
      ⟨[], .cap (highestWeightModule r 0, false), unitEnds r l⟩])
    [(highestWeightModule r 0, false)] [(highestWeightModule r 0, true)] (List.cons_ne_nil _ _)
    (by simp [unitDiagram, unitSlices, Slice.whisker])
    (evalEq_fusionGenerator_self (degreeIndices r [l]))
  obtain ⟨d₂, hd₂, e₂⟩ := exists_eval_eq_of_evalEq id G d₁ (before := []) (after := [])
    [] (lineEnds r (degreeIndices r [l]) ++ [(highestWeightModule r 0, true)])
    (List.cons_ne_nil _ _) (hd₁.trans (by simp [Slice.whisker, TangleEnd.flip]))
    (evalEq_zigzagLeft id G (highestWeightModule r 0, false))
  rw [← e₁, ← e₂, show d₂ = unitPlainDiagram r l from
    SlicedTangle.ext (hd₂.trans (by simp [unitPlainDiagram]))]

end Canon.UnrolledWeightModule

end
