import Canon.PrTensor.Presentation.Proofs.Model4.Colour.MoritaGrid
import Canon.PrTensor.Presentation.Proofs.Model4.Colour.SingleColour
import Canon.PrTensor.Presentation.Proofs.Model4.Colour.UnitHom
import Canon.PrTensor.Presentation.Proofs.Model4.Cut.FusionString
import Canon.PrTensor.Presentation.Proofs.Model4.SegalFields.HomStrings

/-!
# Fusion strings of planes

The constant string at a grid is a fusion string exactly when the grid is fusion, and the string
of a morphism of grids exactly when source and target are fusion and the morphism preserves compact
objects.  On one colour both may be read on the planes.

## Main results

* `BraidedDualizability.BrTensModel.GridCondition.isFusionString_constString_iff`,
  `GridCondition.isFusionString_homString_iff`.
* `BraidedDualizability.BrTensModel.GridData.isFusion_ofPlane_iff`,
  `GridHom.isCompact_ofPlaneHom_iff`.
-/

universe u

open CategoryTheory

namespace BraidedDualizability.BrTensModel

open Canon TensModel

variable {k : Type u} [Field k] {P Q : Type} [Preorder P] [Preorder Q]

/-- The full colour of one point is its only single colour. -/
theorem isSingleColour_fullColour : IsSingleColour fun _ : Fin 1 ↦ fullColour 1 :=
  fun a x ↦ by simp [fullColour, Subsingleton.elim x a]

/-- The grid of a Morita plane is fusion exactly when the plane is. -/
theorem GridData.isFusion_ofPlane_iff [CharZero k] {A : Plane k P Q} (hA : A.IsMorita) :
    (GridData.ofPlane A).IsFusion ↔ A.IsFusion :=
  ⟨fun h ↦ h (fullColour 1),
    fun h ↦ .of_single (GridData.isMorita_ofPlane hA) isSingleColour_fullColour fun _ ↦ h⟩

/-- The morphism of grids of a morphism of fusion Morita planes preserves compact objects exactly
when the morphism of planes does. -/
theorem GridHom.isCompact_ofPlaneHom_iff [CharZero k] {A B : Plane k P Q} (hA : A.IsMorita)
    (hB : B.IsMorita) (hA' : A.IsFusion) (hB' : B.IsFusion) (F : PlaneHom A B) :
    (GridHom.ofPlaneHom F).IsCompact ↔ F.IsCompact :=
  ⟨fun h ↦ h (fullColour 1),
    fun h ↦ .of_single (GridData.isMorita_ofPlane hA) (GridData.isMorita_ofPlane hB)
      ((GridData.isFusion_ofPlane_iff hA).2 hA') ((GridData.isFusion_ofPlane_iff hB).2 hB')
      isSingleColour_fullColour fun _ ↦ h⟩

namespace GridCondition

variable {C : GridCondition k} {m : ℕ} {R : Type} [Preorder R]

/-- A constant string is fusion exactly when its grid is. -/
theorem isFusionString_constString_iff [Nonempty R] (L : C.Obj m P Q) :
    IsFusionString (constString (R := R) L) ↔ L.1.IsFusion :=
  ⟨fun h ↦ h.vertex (Classical.arbitrary R), fun h ↦ ⟨fun _ ↦ h, fun _ ↦ GridHom.isCompact_id⟩⟩

/-- The string of a morphism is fusion exactly when its ends are and it preserves compact
objects. -/
theorem isFusionString_homString_iff {L L' : C.Obj m P Q} (F : GridHom L.1 L'.1) :
    IsFusionString (homString L L' F) ↔ L.1.IsFusion ∧ L'.1.IsFusion ∧ F.IsCompact := by
  refine ⟨fun h ↦ ⟨h.vertex 0, h.vertex 1, h.edge (Fin.zero_le (1 : Fin 2))⟩,
    fun ⟨h₀, h₁, hF⟩ ↦ ⟨fun β ↦ ?_, fun {β δ} h ↦ ?_⟩⟩
  · fin_cases β
    exacts [h₀, h₁]
  · by_cases e : β = δ
    · exact (isBoxwiseEquivalence_map_self _ h e).isCompact
    obtain ⟨rfl, rfl⟩ : β = 0 ∧ δ = 1 := by omega
    exact hF

end GridCondition

end BraidedDualizability.BrTensModel
