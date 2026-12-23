import Canon.TangleGeneral.Higher.Proofs.Birth.ChainRestrict
import Canon.TangleGeneral.Higher.Proofs.Birth.NewLeg

/-!
# The old leg of a step of pairs

A part includes by a weak equivalence when a deformation of the data, as the straightening followed
by the tilt which removes a pair, keeps it and ends in it.

## Main results

* `TangleGeneral.Higher.SimplexData.Stage.isWeakEquivalence_ι`: **the old leg.**
-/

open CategoryTheory Simplicial Opposite HigherCat

noncomputable section

namespace TangleGeneral.Higher

variable {X : SSet.{0}}

/-- **The old leg.**  A part includes by a weak equivalence when a deformation of the data which
keeps it ends in it and its end is homotopic to the identity, of all simplices and of the part. -/
theorem SimplexData.Stage.isWeakEquivalence_ι {S : SimplexData X} (Φ : S.Stage) {V : X.Subcomplex}
    (hkeep : ∀ (L : SimplexCategoryᵒᵖ) (w : Fin (L.unop.len + 1) → ℝ) (D : S.Data L),
      S.toSimplex D ∈ V.obj L → S.toSimplex (Φ.deform w D) ∈ V.obj L) {a : ℝ}
    (hend : ∀ (L : SimplexCategoryᵒᵖ) (D : S.Data L),
      S.toSimplex (Φ.deform (fun _ ↦ a) D) ∈ V.obj L)
    (hX : HomotopyClass.mk (𝟙 X) = HomotopyClass.mk (Φ.map a))
    (hV : HomotopyClass.mk (𝟙 (V : SSet.{0})) = HomotopyClass.mk ((Φ.restrict hkeep).map a)) :
    Canon.IsWeakEquivalence V.ι := by
  have hmem : ∀ {L : SimplexCategoryᵒᵖ} (z : X.obj L), (Φ.map a).app L z ∈ V.obj L := fun z ↦
    hend _ (S.choose z)
  let g : X ⟶ (V : SSet.{0}) := SSet.Subcomplex.lift (Φ.map a) (by
    rintro L _ ⟨z, rfl⟩
    exact hmem z)
  refine (Bridge.isWeakEquivalence_iff _).2
    (isWeakEquivalence_of_homotopyInverse V.ι g (.trans ?_ hV.symm) (.trans ?_ hX.symm))
  · refine congrArg HomotopyClass.mk (SSet.hom_ext fun L ↦ ConcreteCategory.hom_ext _ _ fun z ↦
      Subtype.ext ?_)
    refine (Φ.deformed_eq (D := ((S.restrict V).choose z).1) ?_ fun _ ↦ a :)
    exact congrArg Subtype.val ((S.restrict V).toSimplex_choose z)
  · rfl

end TangleGeneral.Higher
