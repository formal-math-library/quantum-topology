/-
The extended Reshetikhin–Turaev half of the comparison from the Turaev–Viro half.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.BordismTriangulation.Proofs.Existence
import Canon.TuraevViro.ExtendedTheory.Proofs.ClosedValues.ClosedValue
import Canon.TuraevViro.ExtendedTheory.Proofs.Comparison.CentreValues

/-!
# The closed clause from the state sums

A homomorphism with the Turaev–Viro values and the centre as the category of every circle is the
extended Reshetikhin–Turaev theory of the centre: without circles two triangulations agree and share
no chord, so the cobordisms between empty surfaces are triangulated.

## Main results

* `TuraevViro.IsExtendedTheory.reshetikhinTuraev_center`: the deduction.
-/

open CategoryTheory Bicategory MonoidalCategory TensorCat BordismB

universe v u

noncomputable section

namespace TuraevViro

variable {k : Type} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]

/-- A Turaev–Viro theory with the centre as the category of every circle is a Reshetikhin–Turaev
theory of the centre. -/
theorem IsExtendedTheory.reshetikhinTuraev_center
    {V : FinSemisimpleLinCat.DeligneSymMonBicat.{0, v, max u v} k}
    {Z : SymmetricMonoidalHomomorphism (BordismBicat 1) V.toSymMonBicat}
    {r : {r : TensorCat.SimpleClass C → k //
      (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
      (∀ i, r (TensorCat.SimpleClass.dual k i) = r i) ∧
        r (TensorCat.SimpleClass.unit k C) = 1}}
    {D : k} {hD : IsGlobalDimension k C D} (hT : IsExtendedTheory Z C r ⟨D, hD⟩)
    (hD₀ : D ≠ 0)
    (hZ : ∀ P : BalancedPseudomonoid (BordismBicat 1), FurtherNotions.IsCirclePseudomonoid P →
      V.IsBalancedCategoryOfImage Z P (DrinfeldCenter C)
        (pivotalTwist (C := DrinfeldCenter C) PivotalCategoryB.pivotalIso
          PivotalCategoryB.pivotalIso_naturality)) :
    ReshetikhinTuraev.IsExtendedTheory (DrinfeldCenter C)
      (pivotalTwist (C := DrinfeldCenter C) PivotalCategoryB.pivotalIso
        PivotalCategoryB.pivotalIso_naturality) (D ^ 2) Z := by
  refine BordismPresentation.Comparison.isExtendedTheory_center_of_closedValues C hD hD₀ hZ
    fun η W hη _ z hz => ?_
  obtain ⟨T⟩ :=
    ShortProofs.TVClosedValues.nonempty_surfaceTriangulation_cylinder_empty (markedPoint 0)
  have hc : T.IsChordFree := fun a ha hv => by
    obtain ⟨v, hva⟩ := T.triangulation.nonempty_of_mem a ha
    obtain ⟨-, y, -⟩ := hv v hva
    exact isEmptyElim y
  obtain ⟨K⟩ := ShortProofs.TuraevViroExtended.nonempty_cobordismTriangulation W
    (SurfaceTriangulation.AgreeOnCircles.refl T) hc.haveNoCommonChord
  exact ShortProofs.TVClosedValues.isClosedValue_of_isInvariant Z r hT hD₀ η W hη T K hz

end TuraevViro

end
